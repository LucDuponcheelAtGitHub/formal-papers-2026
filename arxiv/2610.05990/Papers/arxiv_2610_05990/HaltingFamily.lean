module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Goldbring, "Computable presentations
   of reduced group C*-algebras of groups with the rapid decay property", arXiv:2610.05990,
   https://arxiv.org/abs/2610.05990v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.Computability.Halting.Completeness
public import PaperLib.GroupTheory.Geometric.RapidDecay.HaagerupSphere
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Computability.PartrecCode
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Papers.arxiv_2610_05990.SanovQuotients

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.Primrec.Arithmetic
import TauCeti.Computability.RE

/-!
# Halting-Indexed Group Family, Direct Sum Presentation, and Random-Walk Norm Dichotomy

This module constructs the halting-indexed family of $2$-generated groups
$(H_n)_{n \in \mathbb{N}}$, their restricted direct sum $H = \bigoplus_{n \in \mathbb{N}} H_n$,
and the symmetric four-step walk elements $m_n \in \mathbb{C}[H_n]$ used in Goldbring's
construction (`RD.tex`, `arXiv:2610.05990v1`, lines 300–329):

1. **Halting-indexed $2$-generated groups $H_n$**: `HaltingFactor n` is presented on `Fin 2` by the
   kernel of `finiteQuotientHom (firstHaltStep n hn)` when $n \in \mathrm{diagonalHaltingSet}$ and
   empty relators otherwise, with finite vs. $\mathbb{F}_2$ dichotomy and uniform word problem
   `computablePred_haltingFactor_wordProblem`.
2. **Restricted direct sum $H = \bigoplus_{n \in \mathbb{N}} H_n$**: `HaltingDirectSum` is
   presented explicitly via `haltingSumPresentedEquiv : PresentedGroup haltingSumRelators ≃*
   HaltingDirectSum`, proved to have c.e. relators, solvable word problem, and decidable center.
3. **Symmetric walk elements and Kesten norm dichotomy**: `haltingFactorWalk n` has exact
   $C^*_r(H_n)$-norm $1$ for $n \in K$ and $\frac{\sqrt{3}}{2}$ for $n \notin K$.

## Main declarations

- `Papers.arxiv_2610_05990.firstHaltStep`, `haltingFactorRelators`, `HaltingFactor`,
  `haltingFactorEquivOfMem`, `finite_haltingFactor_of_mem`, `haltingFactorEquivOfNotMem`,
  `primrecPred_haltingFactor_wordProblem`, `computablePred_haltingFactor_wordProblem`,
  `hasSolvableWordProblem_haltingFactorRelators`, `rePred_haltingFactorRelators`.
- `Papers.arxiv_2610_05990.HaltingDirectSum`, `haltingSumCommRelators`, `haltingSumRelators`,
  `haltingSumPresentedEquiv`, `coordProjHom`, `rePred_haltingSumRelators`,
  `primrecPred_haltingSum_wordProblem`, `hasSolvableWordProblem_haltingSumRelators`,
  `primrecPred_mem_center_haltingSumRelators`, `computablePred_mem_center_haltingSumRelators`,
  `rePred_mem_center_haltingSumRelators`.
- `Papers.arxiv_2610_05990.norm_groupAlgebraToReducedGroupCStar_mapDomain`,
  `haltingFactorWalk`, `norm_haltingFactorWalk_of_mem`, `norm_haltingFactorWalk_of_notMem`.

## Source correspondence

- `RD.tex` (`arXiv:2610.05990v1`, lines 300–329).

## Formalization Notes

None.
-/

public section

open scoped RestrictedProduct ENNReal commutatorElement

namespace Papers.arxiv_2610_05990

open PaperLib

private lemma computablePred_preimage {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {p : β → Prop} (hf : Computable f) (hp : ComputablePred p) :
    ComputablePred fun a ↦ p (f a) :=
  ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun _ ↦ Iff.rfl⟩ hp

/-! ### 1. Halting-Indexed Group Family $H_n$ and Uniform Word Problem -/

section HaltingFactorFamily

/-- An index `n` belongs to `Nat.Partrec.diagonalHaltingSet` if and only if bounded evaluation
`(Denumerable.ofNat Nat.Partrec.Code n).evaln t n` halts at some step bound `t`. -/
theorem exists_evaln_isSome_iff_mem_diagonalHaltingSet {n : ℕ} :
    (∃ t : ℕ, ((Denumerable.ofNat Nat.Partrec.Code n).evaln t n).isSome = true) ↔
      n ∈ Nat.Partrec.diagonalHaltingSet := by
  rw [Nat.Partrec.mem_diagonalHaltingSet, Part.dom_iff_mem]
  simp_rw [Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists]
  exact ⟨fun ⟨t, x, hx⟩ ↦ ⟨x, t, hx⟩, fun ⟨x, t, hx⟩ ↦ ⟨t, x, hx⟩⟩

/-- For `n ∈ Nat.Partrec.diagonalHaltingSet`, the least step bound `t : ℕ` at which
`((Denumerable.ofNat Nat.Partrec.Code n).evaln t n).isSome = true`. -/
noncomputable def firstHaltStep (n : ℕ) (hn : n ∈ Nat.Partrec.diagonalHaltingSet) : ℕ :=
  Nat.find (exists_evaln_isSome_iff_mem_diagonalHaltingSet.mpr hn)

/-- Definitional unfolding of `firstHaltStep`. -/
theorem firstHaltStep_def (n : ℕ) (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    firstHaltStep n hn = Nat.find (exists_evaln_isSome_iff_mem_diagonalHaltingSet.mpr hn) := by
  rw [firstHaltStep]

/-- `firstHaltStep n hn` witnesses bounded halting of `ofNat Code n` on `n`. -/
theorem firstHaltStep_spec {n : ℕ} (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    ((Denumerable.ofNat Nat.Partrec.Code n).evaln (firstHaltStep n hn) n).isSome = true :=
  Nat.find_spec (exists_evaln_isSome_iff_mem_diagonalHaltingSet.mpr hn)

/-- No strictly smaller step bound `s < firstHaltStep n hn` witnesses halting of `ofNat Code n`
on `n`. -/
theorem not_evaln_isSome_of_lt_firstHaltStep {n s : ℕ}
    (hn : n ∈ Nat.Partrec.diagonalHaltingSet) (hs : s < firstHaltStep n hn) :
    ¬ ((Denumerable.ofNat Nat.Partrec.Code n).evaln s n).isSome = true :=
  Nat.find_min (exists_evaln_isSome_iff_mem_diagonalHaltingSet.mpr hn) hs

/-- Uniqueness characterization of `firstHaltStep n hn`. -/
theorem firstHaltStep_eq_iff {n t : ℕ} (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    firstHaltStep n hn = t ↔
      ((Denumerable.ofNat Nat.Partrec.Code n).evaln t n).isSome = true ∧
        ∀ s < t, ¬ ((Denumerable.ofNat Nat.Partrec.Code n).evaln s n).isSome = true :=
  Nat.find_eq_iff (exists_evaln_isSome_iff_mem_diagonalHaltingSet.mpr hn)

/-- Presentation relators for the $n$-th halting-indexed group $H_n$: the kernel of
`finiteQuotientHom (firstHaltStep n hn)` when `n ∈ Nat.Partrec.diagonalHaltingSet`, and empty
otherwise. -/
def haltingFactorRelators (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {w | ∃ hn : n ∈ Nat.Partrec.diagonalHaltingSet,
    finiteQuotientHom (firstHaltStep n hn) w = 1}

/-- Definitional unfolding of `haltingFactorRelators`. -/
theorem haltingFactorRelators_def (n : ℕ) :
    haltingFactorRelators n =
      {w | ∃ hn : n ∈ Nat.Partrec.diagonalHaltingSet,
        finiteQuotientHom (firstHaltStep n hn) w = 1} := by
  rw [haltingFactorRelators]

/-- The $n$-th $2$-generated group $H_n$ in Goldbring's halting-indexed family. -/
abbrev HaltingFactor (n : ℕ) : Type :=
  PresentedGroup (haltingFactorRelators n)

private lemma normalClosure_haltingFactorRelators_of_mem {n : ℕ}
    (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    Subgroup.normalClosure (haltingFactorRelators n) =
      (finiteQuotientHom (firstHaltStep n hn)).ker := by
  have hrel :
      haltingFactorRelators n = ((finiteQuotientHom (firstHaltStep n hn)).ker : Set _) := by
    ext w
    exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hn, hw⟩⟩
  rw [hrel]
  exact le_antisymm (Subgroup.normalClosure_le_normal subset_rfl) Subgroup.subset_normalClosure

private lemma normalClosure_haltingFactorRelators_of_notMem {n : ℕ}
    (hn : n ∉ Nat.Partrec.diagonalHaltingSet) :
    Subgroup.normalClosure (haltingFactorRelators n) = ⊥ := by
  have hempty : haltingFactorRelators n = ∅ := by
    ext w
    exact ⟨fun ⟨h, _⟩ ↦ (hn h).elim, False.elim⟩
  rw [hempty, Subgroup.normalClosure_empty]

/-- When `n ∈ Nat.Partrec.diagonalHaltingSet`, `HaltingFactor n` is canonically isomorphic to the
finite group `FiniteQuotientF2 (firstHaltStep n hn)`. -/
noncomputable def haltingFactorEquivOfMem {n : ℕ}
    (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    HaltingFactor n ≃* FiniteQuotientF2 (firstHaltStep n hn) :=
  (QuotientGroup.quotientMulEquivOfEq (normalClosure_haltingFactorRelators_of_mem hn)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (finiteQuotientHom (firstHaltStep n hn))
      (finiteQuotientHom_surjective (firstHaltStep n hn)))

@[simp, grind =]
theorem haltingFactorEquivOfMem_mk {n : ℕ} (hn : n ∈ Nat.Partrec.diagonalHaltingSet)
    (w : FreeGroup (Fin 2)) :
    haltingFactorEquivOfMem hn (PresentedGroup.mk (haltingFactorRelators n) w) =
      finiteQuotientHom (firstHaltStep n hn) w := by
  rw [haltingFactorEquivOfMem]; rfl

@[simp, grind =]
theorem haltingFactorEquivOfMem_of {n : ℕ} (hn : n ∈ Nat.Partrec.diagonalHaltingSet)
    (i : Fin 2) :
    haltingFactorEquivOfMem hn (PresentedGroup.of i) =
      finiteQuotientHom (firstHaltStep n hn) (FreeGroup.of i) := by
  rw [haltingFactorEquivOfMem]; rfl

/-- When `n ∈ Nat.Partrec.diagonalHaltingSet`, `HaltingFactor n` is a finite group. -/
theorem finite_haltingFactor_of_mem {n : ℕ} (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    Finite (HaltingFactor n) :=
  Finite.of_equiv (FiniteQuotientF2 (firstHaltStep n hn))
    (haltingFactorEquivOfMem hn).symm.toEquiv

/-- When `n ∉ Nat.Partrec.diagonalHaltingSet`, `HaltingFactor n` is canonically isomorphic to the
rank-$2$ free group `FreeGroup (Fin 2)` via `PresentedGroup.of i ↦ FreeGroup.of i`. -/
noncomputable def haltingFactorEquivOfNotMem {n : ℕ}
    (hn : n ∉ Nat.Partrec.diagonalHaltingSet) :
    HaltingFactor n ≃* FreeGroup (Fin 2) :=
  (QuotientGroup.quotientMulEquivOfEq (normalClosure_haltingFactorRelators_of_notMem hn)).trans
    QuotientGroup.quotientBot

@[simp, grind =]
theorem haltingFactorEquivOfNotMem_mk {n : ℕ} (hn : n ∉ Nat.Partrec.diagonalHaltingSet)
    (w : FreeGroup (Fin 2)) :
    haltingFactorEquivOfNotMem hn (PresentedGroup.mk (haltingFactorRelators n) w) = w := by
  rw [haltingFactorEquivOfNotMem]; rfl

@[simp, grind =]
theorem haltingFactorEquivOfNotMem_of {n : ℕ} (hn : n ∉ Nat.Partrec.diagonalHaltingSet)
    (i : Fin 2) :
    haltingFactorEquivOfNotMem hn (PresentedGroup.of i) = FreeGroup.of i := by
  rw [haltingFactorEquivOfNotMem]; rfl

private lemma mk_haltingFactorRelators_eq_one_iff_of_mem {n : ℕ}
    (hn : n ∈ Nat.Partrec.diagonalHaltingSet) (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk (haltingFactorRelators n) w = 1 ↔
      finiteQuotientHom (firstHaltStep n hn) w = 1 := by
  rw [← (haltingFactorEquivOfMem hn).injective.eq_iff, map_one, haltingFactorEquivOfMem_mk]

private lemma mk_haltingFactorRelators_eq_one_iff_of_notMem {n : ℕ}
    (hn : n ∉ Nat.Partrec.diagonalHaltingSet) (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk (haltingFactorRelators n) w = 1 ↔ w = 1 := by
  rw [← (haltingFactorEquivOfNotMem hn).injective.eq_iff, map_one, haltingFactorEquivOfNotMem_mk]

private def haltStepRel (p : ℕ × FreeGroup (Fin 2)) (t : ℕ) : Prop :=
  ((Denumerable.ofNat Nat.Partrec.Code p.1).evaln t p.1).isSome = true

private instance instDecidablePredHaltStepRel (p : ℕ × FreeGroup (Fin 2)) :
    DecidablePred (haltStepRel p) :=
  fun t ↦ inferInstanceAs (Decidable (((Denumerable.ofNat Nat.Partrec.Code p.1).evaln t p.1).isSome
    = true))

private lemma primrecRel_haltStepRel : PrimrecRel haltStepRel := by
  have heval : Primrec fun q : (ℕ × FreeGroup (Fin 2)) × ℕ ↦
      (Denumerable.ofNat Nat.Partrec.Code q.1.1).evaln q.2 q.1.1 :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair
        ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.fst.comp Primrec.fst))
  have hisSome : Primrec fun o : Option ℕ ↦ o.isSome :=
    (Primrec.option_casesOn Primrec.id (Primrec.const false)
      (Primrec.const true).to₂).of_eq fun o ↦ by cases o <;> rfl
  exact (Primrec.eq.comp (hisSome.comp heval) (Primrec.const true)).primrecRel

private def boundedHaltSearch (p : ℕ × FreeGroup (Fin 2)) : Option ℕ :=
  Nat.boundedMinOpt (fun q : ℕ × FreeGroup (Fin 2) ↦ q.2.primToWord.length + 1) haltStepRel p

private lemma primrec_boundedHaltSearch : Primrec boundedHaltSearch :=
  Primrec.nat_boundedMinOpt
    (Primrec.succ.comp (Primrec.list_length.comp
      (FreeGroup.primrec_primToWord.comp Primrec.snd)))
    primrecRel_haltStepRel

/-- **Uniform primitive-recursive word problem for $(H_n)_{n \in \mathbb{N}}$**: via bounded
simulation up to the reduced word length $|w|$ and ball injectivity of $q_t$ for halting times
$t > |w|$, the uniform word problem `(n, w) ↦ PresentedGroup.mk (haltingFactorRelators n) w = 1`
is primitive recursive on `ℕ × FreeGroup (Fin 2)`. -/
theorem primrecPred_haltingFactor_wordProblem :
    PrimrecPred fun p : ℕ × FreeGroup (Fin 2) ↦
      PresentedGroup.mk (haltingFactorRelators p.1) p.2 = 1 := by
  have hnil : Primrec fun p : ℕ × FreeGroup (Fin 2) ↦ decide (p.2.primToWord = []) :=
    (Primrec.eq.comp (FreeGroup.primrec_primToWord.comp Primrec.snd) (Primrec.const [])).decide
  have hquot : Primrec₂ fun (p : ℕ × FreeGroup (Fin 2)) (t : ℕ) ↦
      decide (finiteQuotientHom t p.2 = 1) := by
    let inst : DecidablePred (fun q : ℕ × FreeGroup (Fin 2) ↦ finiteQuotientHom q.1 q.2 = 1) :=
      fun _ ↦ inferInstance
    exact (primrecPred_finiteQuotientHom_eq_one.decide.comp
      (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to₂
  have halgo := Primrec.option_casesOn primrec_boundedHaltSearch hnil hquot
  refine (Primrec.eq.comp halgo (Primrec.const true)).of_eq fun ⟨n, w⟩ ↦ ?_
  have hw_len : FreeGroup.wordLength w = w.primToWord.length := by
    rw [FreeGroup.wordLength_def, FreeGroup.primToWord_eq_toWord]
  rcases hopt : boundedHaltSearch (n, w) with _ | t
  · simp only [decide_eq_true_eq, FreeGroup.primToWord_eq_nil_iff]
    have hnone := (Nat.boundedMinOpt_eq_none_iff
      (fun q : ℕ × FreeGroup (Fin 2) ↦ q.2.primToWord.length + 1) haltStepRel (n, w)).mp hopt
    by_cases hn : n ∈ Nat.Partrec.diagonalHaltingSet
    · rw [mk_haltingFactorRelators_eq_one_iff_of_mem hn]
      have ht_ge : w.primToWord.length + 1 ≤ firstHaltStep n hn := by
        by_contra! hlt
        exact hnone (firstHaltStep n hn) hlt (firstHaltStep_spec hn)
      exact ⟨fun hw ↦ by rw [hw, map_one], fun hq ↦
        eq_one_of_finiteQuotientHom_eq_one_of_wordLength_le (by omega) hq⟩
    · exact (mk_haltingFactorRelators_eq_one_iff_of_notMem hn w).symm
  · simp only [decide_eq_true_eq]
    obtain ⟨_, hRt, hmin⟩ := (Nat.boundedMinOpt_eq_some_iff
      (fun q : ℕ × FreeGroup (Fin 2) ↦ q.2.primToWord.length + 1) haltStepRel (n, w) t).mp hopt
    have hn : n ∈ Nat.Partrec.diagonalHaltingSet :=
      exists_evaln_isSome_iff_mem_diagonalHaltingSet.mp ⟨t, hRt⟩
    have ht_eq : firstHaltStep n hn = t :=
      (firstHaltStep_eq_iff hn).mpr ⟨hRt, hmin⟩
    rw [mk_haltingFactorRelators_eq_one_iff_of_mem hn, ht_eq]

/-- **Uniform computable word problem for $(H_n)_{n \in \mathbb{N}}$**: a single algorithm decides
`PresentedGroup.mk (haltingFactorRelators n) w = 1` uniformly in `(n, w)`. -/
theorem computablePred_haltingFactor_wordProblem :
    ComputablePred fun p : ℕ × FreeGroup (Fin 2) ↦
      PresentedGroup.mk (haltingFactorRelators p.1) p.2 = 1 :=
  primrecPred_haltingFactor_wordProblem.computablePred

/-- Every individual group `HaltingFactor n` has solvable word problem. -/
theorem hasSolvableWordProblem_haltingFactorRelators (n : ℕ) :
    PresentedGroup.HasSolvableWordProblem (haltingFactorRelators n) :=
  PresentedGroup.hasSolvableWordProblem_iff.mpr <|
    computablePred_preimage ((Computable.const n).pair Computable.id)
      computablePred_haltingFactor_wordProblem

/-- Uniform computable enumerability of `(n, w) ↦ w ∈ haltingFactorRelators n`. -/
theorem rePred_haltingFactorRelators :
    REPred fun p : ℕ × FreeGroup (Fin 2) ↦ p.2 ∈ haltingFactorRelators p.1 := by
  have h1 : ComputablePred fun q : (ℕ × FreeGroup (Fin 2)) × ℕ ↦ haltStepRel q.1 q.2 :=
    primrecRel_haltStepRel.computablePred
  have h2 : ComputablePred fun q : (ℕ × FreeGroup (Fin 2)) × ℕ ↦
      ¬ ∃ s < q.2, haltStepRel q.1 s :=
    (ComputablePred.exists_lt h1).not
  have h3 : ComputablePred fun q : (ℕ × FreeGroup (Fin 2)) × ℕ ↦
      finiteQuotientHom q.2 q.1.2 = 1 :=
    computablePred_preimage
      (Computable.snd.pair (Computable.snd.comp Computable.fst))
      computablePred_finiteQuotientHom_eq_one
  refine (ComputablePred.rePred_exists (p := fun p t ↦
      (haltStepRel p t ∧ ¬ ∃ s < t, haltStepRel p s) ∧ finiteQuotientHom t p.2 = 1)
    ((h1.and h2).and h3)).of_eq fun ⟨n, w⟩ ↦ ?_
  constructor
  · rintro ⟨t, ⟨hRt, hno⟩, hq⟩
    have hn : n ∈ Nat.Partrec.diagonalHaltingSet :=
      exists_evaln_isSome_iff_mem_diagonalHaltingSet.mp ⟨t, hRt⟩
    have hmin : ∀ s < t, ¬ haltStepRel (n, w) s := fun s hs hRs ↦ hno ⟨s, hs, hRs⟩
    exact ⟨hn, by rwa [(firstHaltStep_eq_iff hn).mpr ⟨hRt, hmin⟩]⟩
  · rintro ⟨hn, hq⟩
    refine ⟨firstHaltStep n hn, ⟨firstHaltStep_spec hn, ?_⟩, hq⟩
    rintro ⟨s, hs, hRs⟩
    exact not_evaln_isSome_of_lt_firstHaltStep hn hs hRs

end HaltingFactorFamily

/-! ### 2. Direct Sum $H = \bigoplus_{n \in \mathbb{N}} H_n$, Word Problem, and Decidable Center -/

section HaltingDirectSumPresentation

/-- The restricted direct sum $H = \bigoplus_{n \in \mathbb{N}} H_n$ of the halting-indexed
group family `(HaltingFactor n)`. -/
abbrev HaltingDirectSum : Type :=
  Πʳ n : ℕ, [HaltingFactor n, (⊥ : Subgroup (HaltingFactor n))]

/-- Inter-factor commutator relators `[of (n, i), of (m, j)]` (`n ≠ m`) in
`FreeGroup (ℕ × Fin 2)`. -/
def haltingSumCommRelators : Set (FreeGroup (ℕ × Fin 2)) :=
  {w | ∃ (n m : ℕ) (i j : Fin 2), n ≠ m ∧
    w = ⁅FreeGroup.of (n, i), FreeGroup.of (m, j)⁆}

/-- Definitional unfolding of `haltingSumCommRelators`. -/
theorem haltingSumCommRelators_def :
    haltingSumCommRelators =
      {w | ∃ (n m : ℕ) (i j : Fin 2), n ≠ m ∧
        w = ⁅FreeGroup.of (n, i), FreeGroup.of (m, j)⁆} := by
  rw [haltingSumCommRelators]

/-- Explicit presentation relators on `ℕ × Fin 2` for $H = \bigoplus_{n \in \mathbb{N}} H_n$,
combining the intra-factor relators `(FreeGroup.map (Prod.mk n)) '' haltingFactorRelators n` with
inter-factor commutators `haltingSumCommRelators`. -/
def haltingSumRelators : Set (FreeGroup (ℕ × Fin 2)) :=
  (⋃ n : ℕ, (FreeGroup.map (Prod.mk n)) '' haltingFactorRelators n) ∪ haltingSumCommRelators

/-- Definitional unfolding of `haltingSumRelators`. -/
theorem haltingSumRelators_def :
    haltingSumRelators =
      (⋃ n : ℕ, (FreeGroup.map (Prod.mk n)) '' haltingFactorRelators n) ∪
        haltingSumCommRelators := by
  rw [haltingSumRelators]

private def sumGenToDirectSum (p : ℕ × Fin 2) : HaltingDirectSum :=
  RestrictedProduct.mulSingleMonoidHom (fun k ↦ (⊥ : Subgroup (HaltingFactor k))) p.1
    (PresentedGroup.of p.2)

private lemma freeLift_sumGenToDirectSum_eq_one (w : FreeGroup (ℕ × Fin 2))
    (hw : w ∈ haltingSumRelators) :
    FreeGroup.lift sumGenToDirectSum w = 1 := by
  rcases hw with hfac | ⟨n, m, i, j, hnm, rfl⟩
  · rcases Set.mem_iUnion.mp hfac with ⟨n, u, hu, rfl⟩
    have hcomp :
        (FreeGroup.lift sumGenToDirectSum).comp (FreeGroup.map (Prod.mk n)) =
          (RestrictedProduct.mulSingleMonoidHom
              (fun k ↦ (⊥ : Subgroup (HaltingFactor k))) n).comp
            (PresentedGroup.mk (haltingFactorRelators n)) := by
      ext i
      simp [sumGenToDirectSum, PresentedGroup.of]
    have hval := DFunLike.congr_fun hcomp u
    simp only [MonoidHom.comp_apply] at hval
    rw [hval, PresentedGroup.one_of_mem hu, map_one]
  · simp only [commutatorElement_def, map_mul, map_inv, FreeGroup.lift_apply_of]
    have hcomm :
        Commute (sumGenToDirectSum (n, i)) (sumGenToDirectSum (m, j)) := by
      ext k
      simp only [RestrictedProduct.mul_apply, sumGenToDirectSum,
        RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply]
      exact congrFun (Pi.mulSingle_commute (f := HaltingFactor) hnm
        (PresentedGroup.of i) (PresentedGroup.of j)).eq k
    rw [hcomm.eq, mul_inv_cancel_right, mul_inv_cancel]

private def toHaltingDirectSumHom : PresentedGroup haltingSumRelators →* HaltingDirectSum :=
  PresentedGroup.toGroup freeLift_sumGenToDirectSum_eq_one

private lemma toHaltingDirectSumHom_of (n : ℕ) (i : Fin 2) :
    toHaltingDirectSumHom (PresentedGroup.of (n, i)) =
      RestrictedProduct.mulSingleMonoidHom
        (fun k ↦ (⊥ : Subgroup (HaltingFactor k))) n (PresentedGroup.of i) := by
  rw [toHaltingDirectSumHom, PresentedGroup.toGroup.of]
  rfl

private def factorToSumHom (n : ℕ) : HaltingFactor n →* PresentedGroup haltingSumRelators :=
  PresentedGroup.toGroup (f := fun i ↦ PresentedGroup.of (n, i)) <| by
    intro u hu
    have hcomp :
        FreeGroup.lift (fun i : Fin 2 ↦ (PresentedGroup.of (n, i) :
            PresentedGroup haltingSumRelators)) =
          (PresentedGroup.mk haltingSumRelators).comp (FreeGroup.map (Prod.mk n)) := by
      ext i
      simp [PresentedGroup.of]
    rw [DFunLike.congr_fun hcomp u, MonoidHom.comp_apply]
    exact PresentedGroup.one_of_mem (Set.mem_union_left _
      (Set.mem_iUnion.mpr ⟨n, u, hu, rfl⟩))

private lemma factorToSumHom_of (n : ℕ) (i : Fin 2) :
    factorToSumHom n (PresentedGroup.of i) = PresentedGroup.of (n, i) := by
  rw [factorToSumHom, PresentedGroup.toGroup.of]

private lemma commute_factorToSumHom :
    Pairwise fun n m : ℕ ↦
      ∀ (x : HaltingFactor n) (y : HaltingFactor m),
        Commute (factorToSumHom n x) (factorToSumHom m y) := by
  intro n m hnm
  have hgen : ∀ (i j : Fin 2),
      Commute (PresentedGroup.of (rels := haltingSumRelators) (n, i))
        (PresentedGroup.of (rels := haltingSumRelators) (m, j)) := by
    intro i j
    have hmem : ⁅FreeGroup.of (n, i), FreeGroup.of (m, j)⁆ ∈ haltingSumRelators :=
      Set.mem_union_right _ ⟨n, m, i, j, hnm, rfl⟩
    have hone := PresentedGroup.one_of_mem hmem
    change PresentedGroup.mk haltingSumRelators ⁅FreeGroup.of (n, i), FreeGroup.of (m, j)⁆ = 1
      at hone
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at hone
    rw [commute_iff_eq]
    change PresentedGroup.mk _ (FreeGroup.of (n, i)) * PresentedGroup.mk _ (FreeGroup.of (m, j)) =
      PresentedGroup.mk _ (FreeGroup.of (m, j)) * PresentedGroup.mk _ (FreeGroup.of (n, i))
    calc
      PresentedGroup.mk _ (FreeGroup.of (n, i)) * PresentedGroup.mk _ (FreeGroup.of (m, j))
        = PresentedGroup.mk haltingSumRelators (FreeGroup.of (n, i)) *
            PresentedGroup.mk haltingSumRelators (FreeGroup.of (m, j)) *
            (PresentedGroup.mk haltingSumRelators (FreeGroup.of (n, i)))⁻¹ *
            (PresentedGroup.mk haltingSumRelators (FreeGroup.of (m, j)))⁻¹ *
            PresentedGroup.mk haltingSumRelators (FreeGroup.of (m, j)) *
            PresentedGroup.mk haltingSumRelators (FreeGroup.of (n, i)) := by group
      _ = PresentedGroup.mk _ (FreeGroup.of (m, j)) *
            PresentedGroup.mk _ (FreeGroup.of (n, i)) := by rw [hone, one_mul]
  intro x y
  refine QuotientGroup.induction_on x fun u ↦ QuotientGroup.induction_on y fun v ↦ ?_
  change Commute (factorToSumHom n (PresentedGroup.mk _ u))
    (factorToSumHom m (PresentedGroup.mk _ v))
  refine FreeGroup.induction_on u
    (by rw [map_one, map_one]; exact Commute.one_left _)
    (fun i ↦ ?_)
    (fun i ih ↦ by rw [map_inv, map_inv]; exact ih.inv_left)
    (fun u₁ u₂ ih₁ ih₂ ↦ by rw [map_mul, map_mul]; exact ih₁.mul_left ih₂)
  refine FreeGroup.induction_on v
    (by rw [map_one, map_one]; exact Commute.one_right _)
    (fun j ↦ hgen i j)
    (fun j ih ↦ by rw [map_inv, map_inv]; exact ih.inv_right)
    (fun v₁ v₂ ih₁ ih₂ ↦ by rw [map_mul, map_mul]; exact ih₁.mul_right ih₂)

private def prodRangeToSum (x : HaltingDirectSum) (K : ℕ) : PresentedGroup haltingSumRelators :=
  ((List.range K).map fun n ↦ factorToSumHom n (x n)).prod

private lemma prodRangeToSum_zero (x : HaltingDirectSum) : prodRangeToSum x 0 = 1 :=
  rfl

private lemma prodRangeToSum_succ (x : HaltingDirectSum) (K : ℕ) :
    prodRangeToSum x (K + 1) = prodRangeToSum x K * factorToSumHom K (x K) := by
  simp [prodRangeToSum, List.range_succ]

private lemma prodRangeToSum_eq_of_forall_ge {x : HaltingDirectSum} {K M : ℕ}
    (hKM : K ≤ M) (hx : ∀ k, K ≤ k → x k = 1) :
    prodRangeToSum x M = prodRangeToSum x K := by
  induction M, hKM using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [prodRangeToSum_succ, hx m hm, map_one, mul_one, ih]

private lemma commute_prodRangeToSum (y : HaltingDirectSum) (K : ℕ) (z : HaltingFactor K) :
    Commute (prodRangeToSum y K) (factorToSumHom K z) := by
  have hlist : ∀ L : List ℕ,
      (∀ n ∈ L, Commute (factorToSumHom n (y n)) (factorToSumHom K z)) →
      Commute ((L.map fun n ↦ factorToSumHom n (y n)).prod) (factorToSumHom K z) := by
    intro L hL
    induction L with
    | nil => exact Commute.one_left _
    | cons hd tl ihtl =>
      rw [List.map_cons, List.prod_cons]
      exact (hL hd List.mem_cons_self).mul_left
        (ihtl fun n hn ↦ hL n (List.mem_cons_of_mem hd hn))
  exact hlist (List.range K) fun n hn ↦
    commute_factorToSumHom (Nat.ne_of_lt (List.mem_range.mp hn)) (y n) z

private lemma prodRangeToSum_mul (x y : HaltingDirectSum) (K : ℕ) :
    prodRangeToSum (x * y) K = prodRangeToSum x K * prodRangeToSum y K := by
  induction K with
  | zero => simp [prodRangeToSum_zero]
  | succ k ih =>
    rw [prodRangeToSum_succ, prodRangeToSum_succ, prodRangeToSum_succ, ih,
      RestrictedProduct.mul_apply, map_mul]
    have hcomm := (commute_prodRangeToSum y k (x k)).eq
    calc
      prodRangeToSum x k * prodRangeToSum y k *
          (factorToSumHom k (x k) * factorToSumHom k (y k))
        = prodRangeToSum x k * (prodRangeToSum y k * factorToSumHom k (x k)) *
            factorToSumHom k (y k) := by group
      _ = prodRangeToSum x k * (factorToSumHom k (x k) * prodRangeToSum y k) *
            factorToSumHom k (y k) := by rw [hcomm]
      _ = (prodRangeToSum x k * factorToSumHom k (x k)) *
            (prodRangeToSum y k * factorToSumHom k (y k)) := by group

private noncomputable def supportBound (x : HaltingDirectSum) : ℕ :=
  (Filter.eventually_cofinite.mp x.eventually).toFinset.sup id + 1

private lemma apply_eq_one_of_supportBound_le (x : HaltingDirectSum) {k : ℕ}
    (hk : supportBound x ≤ k) : x k = 1 := by
  by_contra hne
  have hnot_bot : x k ∉ (⊥ : Subgroup (HaltingFactor k)) := by
    rwa [Subgroup.mem_bot]
  have hmem : k ∈ (Filter.eventually_cofinite.mp x.eventually).toFinset :=
    (Filter.eventually_cofinite.mp x.eventually).mem_toFinset.mpr hnot_bot
  have hle : k ≤ (Filter.eventually_cofinite.mp x.eventually).toFinset.sup id :=
    Finset.le_sup (f := id) hmem
  dsimp only [supportBound] at hk
  omega

private noncomputable def fromHaltingDirectSumHom :
    HaltingDirectSum →* PresentedGroup haltingSumRelators where
  toFun x := prodRangeToSum x (supportBound x)
  map_one' := by
    rw [prodRangeToSum_eq_of_forall_ge (Nat.zero_le _) (fun _ _ ↦ rfl), prodRangeToSum_zero]
  map_mul' x y := by
    let M := max (supportBound (x * y)) (max (supportBound x) (supportBound y))
    have hxy : prodRangeToSum (x * y) M = prodRangeToSum (x * y) (supportBound (x * y)) :=
      prodRangeToSum_eq_of_forall_ge (le_max_left _ _) fun _ hk ↦
        apply_eq_one_of_supportBound_le (x * y) hk
    have hx : prodRangeToSum x M = prodRangeToSum x (supportBound x) :=
      prodRangeToSum_eq_of_forall_ge ((le_max_left _ _).trans (le_max_right _ _)) fun _ hk ↦
        apply_eq_one_of_supportBound_le x hk
    have hy : prodRangeToSum y M = prodRangeToSum y (supportBound y) :=
      prodRangeToSum_eq_of_forall_ge ((le_max_right _ _).trans (le_max_right _ _)) fun _ hk ↦
        apply_eq_one_of_supportBound_le y hk
    rw [← hxy, ← hx, ← hy, prodRangeToSum_mul]

private lemma fromHaltingDirectSumHom_mulSingle (n : ℕ) (y : HaltingFactor n) :
    fromHaltingDirectSumHom
        (RestrictedProduct.mulSingle (fun k ↦ (⊥ : Subgroup (HaltingFactor k))) n y) =
      factorToSumHom n y := by
  set x := RestrictedProduct.mulSingle (fun k ↦ (⊥ : Subgroup (HaltingFactor k))) n y
  change prodRangeToSum x (supportBound x) = factorToSumHom n y
  let M := max (supportBound x) (n + 1)
  have h1 : prodRangeToSum x M = prodRangeToSum x (supportBound x) :=
    prodRangeToSum_eq_of_forall_ge (le_max_left _ _) fun _ hk ↦
      apply_eq_one_of_supportBound_le x hk
  have h2 : prodRangeToSum x M = prodRangeToSum x (n + 1) :=
    prodRangeToSum_eq_of_forall_ge (le_max_right _ _) fun k hk ↦
      RestrictedProduct.mulSingle_eq_of_ne _ y (by omega)
  have hprev : ∀ K ≤ n, prodRangeToSum x K = 1 := by
    intro K hKn
    induction K with
    | zero => rfl
    | succ k ih =>
      rw [prodRangeToSum_succ, ih (by omega), one_mul]
      have hxk : x k = 1 := RestrictedProduct.mulSingle_eq_of_ne _ y (by omega)
      rw [hxk, map_one]
  rw [← h1, h2, prodRangeToSum_succ, hprev n le_rfl, one_mul,
    RestrictedProduct.mulSingle_eq_same]

private lemma toHaltingDirectSumHom_factorToSumHom (n : ℕ) (y : HaltingFactor n) :
    toHaltingDirectSumHom (factorToSumHom n y) =
      RestrictedProduct.mulSingle (fun j ↦ (⊥ : Subgroup (HaltingFactor j))) n y := by
  have hhom :
      toHaltingDirectSumHom.comp (factorToSumHom n) =
        RestrictedProduct.mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (HaltingFactor j))) n :=
    PresentedGroup.ext fun i ↦ by
      simp only [MonoidHom.comp_apply, factorToSumHom_of, toHaltingDirectSumHom_of]
  exact DFunLike.congr_fun hhom y

private lemma toHaltingDirectSumHom_prodRangeToSum_apply (x : HaltingDirectSum) (K m : ℕ) :
    toHaltingDirectSumHom (prodRangeToSum x K) m = if m < K then x m else 1 := by
  induction K with
  | zero => simp [prodRangeToSum_zero]
  | succ k ih =>
    rw [prodRangeToSum_succ, map_mul, RestrictedProduct.mul_apply, ih,
      toHaltingDirectSumHom_factorToSumHom]
    by_cases hmk : m = k
    · subst hmk
      rw [RestrictedProduct.mulSingle_eq_same]
      simp
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hmk, mul_one]
      have hiff : m < k ↔ m < k + 1 := ⟨Nat.lt_succ_of_lt, fun h ↦ Nat.lt_of_le_of_ne
        (Nat.le_of_lt_succ h) hmk⟩
      by_cases hlt : m < k
      · simp [hlt, hiff.mp hlt]
      · simp [hlt, mt hiff.mpr hlt]

/-- Explicit group isomorphism `PresentedGroup haltingSumRelators ≃* HaltingDirectSum` sending
each generator `PresentedGroup.of (n, i)` to the `n`-th coordinate generator
`RestrictedProduct.mulSingleMonoidHom _ n (PresentedGroup.of i)`. -/
noncomputable def haltingSumPresentedEquiv :
    PresentedGroup haltingSumRelators ≃* HaltingDirectSum :=
  MonoidHom.toMulEquiv toHaltingDirectSumHom fromHaltingDirectSumHom
    (PresentedGroup.ext fun ⟨n, i⟩ ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toHaltingDirectSumHom_of,
        RestrictedProduct.mulSingleMonoidHom_apply, fromHaltingDirectSumHom_mulSingle,
        factorToSumHom_of])
    (by
      ext x m
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      change toHaltingDirectSumHom (prodRangeToSum x (supportBound x)) m = x m
      rw [toHaltingDirectSumHom_prodRangeToSum_apply]
      by_cases hm : m < supportBound x
      · simp [hm]
      · simp [hm, apply_eq_one_of_supportBound_le x (not_lt.mp hm)])

@[simp, grind =]
theorem haltingSumPresentedEquiv_of (n : ℕ) (i : Fin 2) :
    haltingSumPresentedEquiv (PresentedGroup.of (n, i)) =
      RestrictedProduct.mulSingleMonoidHom
        (fun k ↦ (⊥ : Subgroup (HaltingFactor k))) n (PresentedGroup.of i) :=
  toHaltingDirectSumHom_of n i

/-- Coordinate projection `FreeGroup (ℕ × Fin 2) →* FreeGroup (Fin 2)` sending `(n, i)` to
`FreeGroup.of i` and killing `(m, j)` for `m ≠ n`. -/
def coordProjHom (n : ℕ) : FreeGroup (ℕ × Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun p : ℕ × Fin 2 ↦ if p.1 = n then FreeGroup.of p.2 else 1

/-- Definitional unfolding of `coordProjHom`. -/
theorem coordProjHom_def (n : ℕ) :
    coordProjHom n =
      FreeGroup.lift fun p : ℕ × Fin 2 ↦ if p.1 = n then FreeGroup.of p.2 else 1 := by
  rw [coordProjHom]

@[simp, grind =]
theorem haltingSumPresentedEquiv_mk_apply (w : FreeGroup (ℕ × Fin 2)) (n : ℕ) :
    haltingSumPresentedEquiv (PresentedGroup.mk haltingSumRelators w) n =
      PresentedGroup.mk (haltingFactorRelators n) (coordProjHom n w) := by
  let lhs : FreeGroup (ℕ × Fin 2) →* HaltingFactor n :=
    (RestrictedProduct.evalMonoidHom HaltingFactor n).comp
      (haltingSumPresentedEquiv.toMonoidHom.comp (PresentedGroup.mk haltingSumRelators))
  let rhs : FreeGroup (ℕ × Fin 2) →* HaltingFactor n :=
    (PresentedGroup.mk (haltingFactorRelators n)).comp (coordProjHom n)
  suffices h : lhs = rhs from DFunLike.congr_fun h w
  ext ⟨m, i⟩
  simp only [lhs, rhs, MonoidHom.comp_apply, RestrictedProduct.evalMonoidHom_apply,
    MulEquiv.coe_toMonoidHom, coordProjHom_def, FreeGroup.lift_apply_of]
  change haltingSumPresentedEquiv (PresentedGroup.of (m, i)) n = _
  rw [haltingSumPresentedEquiv_of, RestrictedProduct.mulSingleMonoidHom_apply]
  by_cases hmn : m = n
  · subst hmn
    rw [RestrictedProduct.mulSingle_eq_same]
    simp [PresentedGroup.of]
  · rw [RestrictedProduct.mulSingle_eq_of_ne' _ _ hmn]
    simp [hmn]

private def wordIndices (w : FreeGroup (ℕ × Fin 2)) : List ℕ :=
  w.primToWord.map fun s ↦ s.1.1

private lemma primrec_wordIndices : Primrec wordIndices :=
  Primrec.list_map FreeGroup.primrec_primToWord
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to₂

private lemma coordProjHom_eq_one_of_notMem_wordIndices {w : FreeGroup (ℕ × Fin 2)} {n : ℕ}
    (hn : n ∉ wordIndices w) : coordProjHom n w = 1 := by
  rw [← FreeGroup.mk_primToWord w, coordProjHom_def, FreeGroup.lift_mk]
  refine List.prod_eq_one fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
  have hne : s.1.1 ≠ n := fun hsn ↦ hn (List.mem_map.mpr ⟨s, hs, hsn⟩)
  cases s.2 <;> simp [hne]

private def coordFilterWords (n : ℕ) (L : List ((ℕ × Fin 2) × Bool)) : List (Fin 2 × Bool) :=
  L.foldr (fun s acc ↦ if s.1.1 = n then (s.1.2, s.2) :: acc else acc) []

private lemma mk_coordFilterWords (n : ℕ) (L : List ((ℕ × Fin 2) × Bool)) :
    FreeGroup.mk (coordFilterWords n L) = coordProjHom n (FreeGroup.mk L) := by
  rw [coordProjHom_def, FreeGroup.lift_mk]
  induction L with
  | nil => rfl
  | cons s tl ih =>
    rw [coordFilterWords, List.foldr_cons, ← coordFilterWords, List.map_cons, List.prod_cons, ← ih]
    rcases s with ⟨⟨m, i⟩, b⟩
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hcons : FreeGroup.mk ((i, b) :: coordFilterWords m tl) =
          FreeGroup.mk [(i, b)] * FreeGroup.mk (coordFilterWords m tl) := by
        rw [← List.singleton_append, ← FreeGroup.mul_mk]
      rw [hcons]
      congr 1
      cases b <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    · cases b <;> simp [hmn]

private lemma primrec_coordProjHom_uncurry :
    Primrec fun q : ℕ × FreeGroup (ℕ × Fin 2) ↦ coordProjHom q.1 q.2 := by
  let P := ℕ × FreeGroup (ℕ × Fin 2)
  let S := (ℕ × Fin 2) × Bool
  have hcond : PrimrecPred fun r : P × (S × List (Fin 2 × Bool)) ↦ r.2.1.1.1 = r.1.1 :=
    Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.fst)
  have hcons : Primrec fun r : P × (S × List (Fin 2 × Bool)) ↦ (r.2.1.1.2, r.2.1.2) :: r.2.2 :=
    Primrec.list_cons.comp
      ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ fun (q : P) (sa : S × List (Fin 2 × Bool)) ↦
      if sa.1.1.1 = q.1 then (sa.1.1.2, sa.1.2) :: sa.2 else sa.2 :=
    (Primrec.ite hcond hcons (Primrec.snd.comp Primrec.snd)).to₂
  have hfold : Primrec fun q : P ↦ coordFilterWords q.1 q.2.primToWord :=
    Primrec.list_foldr (FreeGroup.primrec_primToWord.comp Primrec.snd) (Primrec.const []) hstep
  refine (FreeGroup.primrec_mk.comp hfold).of_eq fun q ↦ ?_
  simpa only [FreeGroup.mk_primToWord] using mk_coordFilterWords q.1 q.2.primToWord

/-- The relator set `haltingSumRelators` is computably enumerable in `FreeGroup (ℕ × Fin 2)`. -/
theorem rePred_haltingSumRelators : REPred (· ∈ haltingSumRelators) := by
  have hfac : REPred fun w : FreeGroup (ℕ × Fin 2) ↦
      w ∈ ⋃ n : ℕ, (FreeGroup.map (Prod.mk n)) '' haltingFactorRelators n := by
    have hmap : Computable fun p : ℕ × FreeGroup (Fin 2) ↦ FreeGroup.map (Prod.mk p.1) p.2 := by
      have hstep : Computable₂ fun (p : ℕ × FreeGroup (Fin 2)) (s : Fin 2 × Bool) ↦
          ((p.1, s.1), s.2) :=
        (((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.snd.comp Primrec.snd)).to_comp.to₂
      refine (FreeGroup.computable_mk.comp (Computable.list_map
          (FreeGroup.computable_primToWord.comp Computable.snd) hstep)).of_eq fun p ↦ ?_
      rw [← FreeGroup.map.mk (f := Prod.mk p.1), FreeGroup.mk_primToWord]
    have hbody : REPred fun p : FreeGroup (ℕ × Fin 2) × (ℕ × FreeGroup (Fin 2)) ↦
        p.2.2 ∈ haltingFactorRelators p.2.1 ∧ FreeGroup.map (Prod.mk p.2.1) p.2.2 = p.1 :=
      (REPred.preimage Computable.snd rePred_haltingFactorRelators).and
        ((hmap.comp Computable.snd).computablePred_eq Computable.fst).to_re
    refine (REPred.exists_primcodable hbody).of_eq fun w ↦ ?_
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨⟨n, u⟩, hu, hwu⟩ ↦ ⟨n, u, hu, hwu⟩, fun ⟨n, u, hu, hwu⟩ ↦ ⟨⟨n, u⟩, hu, hwu⟩⟩
  have hcomm : REPred (· ∈ haltingSumCommRelators) := by
    let idxType := (ℕ × ℕ) × (Fin 2 × Fin 2)
    have hcomm_elem : Computable fun q : idxType ↦
        ⁅FreeGroup.of (q.1.1, q.2.1), FreeGroup.of (q.1.2, q.2.2)⁆ := by
      have ha : Computable fun q : idxType ↦ FreeGroup.of (q.1.1, q.2.1) :=
        FreeGroup.computable_of.comp
          ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)).to_comp
      have hb : Computable fun q : idxType ↦ FreeGroup.of (q.1.2, q.2.2) :=
        FreeGroup.computable_of.comp
          ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)).to_comp
      exact (((ha.mul hb).mul ha.inv).mul hb.inv).of_eq fun _ ↦ (commutatorElement_def _ _).symm
    have hneq : ComputablePred fun q : idxType ↦ q.1.1 ≠ q.1.2 :=
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)).not).computablePred
    have hbody : REPred fun p : FreeGroup (ℕ × Fin 2) × idxType ↦
        p.2.1.1 ≠ p.2.1.2 ∧
          p.1 = ⁅FreeGroup.of (p.2.1.1, p.2.2.1), FreeGroup.of (p.2.1.2, p.2.2.2)⁆ :=
      (ComputablePred.and (computablePred_preimage Computable.snd hneq)
        (Computable.fst.computablePred_eq (hcomm_elem.comp Computable.snd))).to_re
    refine (REPred.exists_primcodable hbody).of_eq fun w ↦ ?_
    rw [haltingSumCommRelators_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨⟨n, m⟩, ⟨i, j⟩⟩, hnm, hw⟩ ↦ ⟨n, m, i, j, hnm, hw⟩,
      fun ⟨n, m, i, j, hnm, hw⟩ ↦ ⟨⟨⟨n, m⟩, ⟨i, j⟩⟩, hnm, hw⟩⟩
  exact hfac.or hcomm

private lemma mk_haltingSumRelators_eq_one_iff_wordIndices (w : FreeGroup (ℕ × Fin 2)) :
    PresentedGroup.mk haltingSumRelators w = 1 ↔
      ∀ n ∈ wordIndices w,
        PresentedGroup.mk (haltingFactorRelators n) (coordProjHom n w) = 1 := by
  rw [← haltingSumPresentedEquiv.injective.eq_iff, map_one, RestrictedProduct.ext_iff]
  constructor
  · intro hall n _
    have hn := hall n
    rwa [haltingSumPresentedEquiv_mk_apply, RestrictedProduct.one_apply] at hn
  · intro hall n
    rw [haltingSumPresentedEquiv_mk_apply, RestrictedProduct.one_apply]
    by_cases hn : n ∈ wordIndices w
    · exact hall n hn
    · rw [coordProjHom_eq_one_of_notMem_wordIndices hn, map_one]

/-- Primitive recursiveness of the word problem of `PresentedGroup haltingSumRelators`. -/
theorem primrecPred_haltingSum_wordProblem :
    PrimrecPred fun w : FreeGroup (ℕ × Fin 2) ↦
      PresentedGroup.mk haltingSumRelators w = 1 := by
  have hproj : Primrec fun p : ℕ × FreeGroup (ℕ × Fin 2) ↦ coordProjHom p.1 p.2 :=
    primrec_coordProjHom_uncurry
  have hrel : PrimrecRel fun (n : ℕ) (w : FreeGroup (ℕ × Fin 2)) ↦
      PresentedGroup.mk (haltingFactorRelators n) (coordProjHom n w) = 1 :=
    (primrecPred_haltingFactor_wordProblem.comp (Primrec.fst.pair hproj)).primrecRel
  have hall : PrimrecRel fun (L : List ℕ) (w : FreeGroup (ℕ × Fin 2)) ↦
      ∀ n ∈ L, PresentedGroup.mk (haltingFactorRelators n) (coordProjHom n w) = 1 :=
    PrimrecRel.forall_mem_list hrel
  exact (hall.comp primrec_wordIndices Primrec.id).of_eq fun w ↦
    (mk_haltingSumRelators_eq_one_iff_wordIndices w).symm

/-- **Solvable word problem for $H = \bigoplus_{n \in \mathbb{N}} H_n$**: the presentation
`haltingSumRelators` of `HaltingDirectSum` has solvable word problem. -/
theorem hasSolvableWordProblem_haltingSumRelators :
    PresentedGroup.HasSolvableWordProblem haltingSumRelators :=
  PresentedGroup.hasSolvableWordProblem_iff.mpr primrecPred_haltingSum_wordProblem.computablePred

private lemma mem_center_haltingDirectSum_iff (x : HaltingDirectSum) :
    x ∈ Subgroup.center HaltingDirectSum ↔
      ∀ n : ℕ, x n ∈ Subgroup.center (HaltingFactor n) := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro hx n g
    have hcomm := hx (RestrictedProduct.mulSingle
      (fun k ↦ (⊥ : Subgroup (HaltingFactor k))) n g)
    have hcoord := DFunLike.congr_fun hcomm n
    simpa only [RestrictedProduct.mul_apply, RestrictedProduct.mulSingle_eq_same] using hcoord
  · intro hall y
    ext n
    simpa only [RestrictedProduct.mul_apply] using hall n (y n)

private lemma mem_center_haltingFactor_iff (n : ℕ) (z : HaltingFactor n) :
    z ∈ Subgroup.center (HaltingFactor n) ↔
      Commute z (PresentedGroup.of 0) ∧ Commute z (PresentedGroup.of 1) := by
  refine ⟨fun hz ↦ ⟨(Subgroup.mem_center_iff.mp hz _).symm,
    (Subgroup.mem_center_iff.mp hz _).symm⟩, ?_⟩
  rintro ⟨h0, h1⟩
  rw [Subgroup.mem_center_iff]
  refine fun y ↦ QuotientGroup.induction_on y fun u ↦ ?_
  change PresentedGroup.mk (haltingFactorRelators n) u * z =
    z * PresentedGroup.mk (haltingFactorRelators n) u
  have hu : Commute z (PresentedGroup.mk (haltingFactorRelators n) u) :=
    FreeGroup.induction_on u (by rw [map_one]; exact Commute.one_right z)
      (fun i ↦ by fin_cases i; exacts [h0, h1])
      (fun _ ih ↦ by rw [map_inv]; exact ih.inv_right)
      (fun _ _ ih₁ ih₂ ↦ by rw [map_mul]; exact ih₁.mul_right ih₂)
  exact hu.symm.eq

private lemma mk_commute_of_iff_commutator_eq_one (n : ℕ) (u : FreeGroup (Fin 2)) (i : Fin 2) :
    Commute (PresentedGroup.mk (haltingFactorRelators n) u) (PresentedGroup.of i) ↔
      PresentedGroup.mk (haltingFactorRelators n) ⁅u, FreeGroup.of i⁆ = 1 := by
  change Commute (PresentedGroup.mk (haltingFactorRelators n) u)
      (PresentedGroup.mk (haltingFactorRelators n) (FreeGroup.of i)) ↔ _
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, commute_iff_eq]
  constructor
  · intro h
    rw [h, mul_inv_cancel_right, mul_inv_cancel]
  · intro h
    calc
      PresentedGroup.mk (haltingFactorRelators n) u *
          PresentedGroup.mk (haltingFactorRelators n) (FreeGroup.of i)
        = PresentedGroup.mk (haltingFactorRelators n) u *
            PresentedGroup.mk (haltingFactorRelators n) (FreeGroup.of i) *
            (PresentedGroup.mk (haltingFactorRelators n) u)⁻¹ *
            (PresentedGroup.mk (haltingFactorRelators n) (FreeGroup.of i))⁻¹ *
            PresentedGroup.mk (haltingFactorRelators n) (FreeGroup.of i) *
            PresentedGroup.mk (haltingFactorRelators n) u := by group
      _ = PresentedGroup.mk (haltingFactorRelators n) (FreeGroup.of i) *
            PresentedGroup.mk (haltingFactorRelators n) u := by rw [h, one_mul]

private lemma mk_mem_center_haltingSumRelators_iff_wordIndices (w : FreeGroup (ℕ × Fin 2)) :
    PresentedGroup.mk haltingSumRelators w ∈
        Subgroup.center (PresentedGroup haltingSumRelators) ↔
      ∀ n ∈ wordIndices w,
        PresentedGroup.mk (haltingFactorRelators n) ⁅coordProjHom n w, FreeGroup.of 0⁆ = 1 ∧
          PresentedGroup.mk (haltingFactorRelators n) ⁅coordProjHom n w, FreeGroup.of 1⁆ = 1 := by
  have hequiv_center :
      PresentedGroup.mk haltingSumRelators w ∈
          Subgroup.center (PresentedGroup haltingSumRelators) ↔
        haltingSumPresentedEquiv (PresentedGroup.mk haltingSumRelators w) ∈
          Subgroup.center HaltingDirectSum := by
    simp only [Subgroup.mem_center_iff]
    exact ⟨fun hw y ↦ by
        simpa using congrArg haltingSumPresentedEquiv (hw (haltingSumPresentedEquiv.symm y)),
      fun hw z ↦ haltingSumPresentedEquiv.injective
        (by simpa using hw (haltingSumPresentedEquiv z))⟩
  rw [hequiv_center, mem_center_haltingDirectSum_iff]
  constructor
  · intro hall n _
    have hn := hall n
    rw [haltingSumPresentedEquiv_mk_apply, mem_center_haltingFactor_iff,
      mk_commute_of_iff_commutator_eq_one, mk_commute_of_iff_commutator_eq_one] at hn
    exact hn
  · intro hall n
    rw [haltingSumPresentedEquiv_mk_apply, mem_center_haltingFactor_iff,
      mk_commute_of_iff_commutator_eq_one, mk_commute_of_iff_commutator_eq_one]
    by_cases hn : n ∈ wordIndices w
    · exact hall n hn
    · rw [coordProjHom_eq_one_of_notMem_wordIndices hn]
      simp [commutatorElement_def]

/-- Primitive recursiveness of center membership for `PresentedGroup haltingSumRelators`. -/
theorem primrecPred_mem_center_haltingSumRelators :
    PrimrecPred fun w : FreeGroup (ℕ × Fin 2) ↦
      PresentedGroup.mk haltingSumRelators w ∈
        Subgroup.center (PresentedGroup haltingSumRelators) := by
  have hproj : Primrec fun p : ℕ × FreeGroup (ℕ × Fin 2) ↦ coordProjHom p.1 p.2 :=
    primrec_coordProjHom_uncurry
  have hcomm_op : ∀ i : Fin 2, Primrec fun p : ℕ × FreeGroup (ℕ × Fin 2) ↦
      ⁅coordProjHom p.1 p.2, FreeGroup.of i⁆ := fun i ↦
    (FreeGroup.primrec₂_mul.comp
      (FreeGroup.primrec₂_mul.comp
        (FreeGroup.primrec₂_mul.comp hproj (Primrec.const (FreeGroup.of i)))
        (FreeGroup.primrec_inv.comp hproj))
      (Primrec.const (FreeGroup.of i)⁻¹)).of_eq fun _ ↦ (commutatorElement_def _ _).symm
  have hrel : PrimrecRel fun (n : ℕ) (w : FreeGroup (ℕ × Fin 2)) ↦
      PresentedGroup.mk (haltingFactorRelators n) ⁅coordProjHom n w, FreeGroup.of 0⁆ = 1 ∧
        PresentedGroup.mk (haltingFactorRelators n) ⁅coordProjHom n w, FreeGroup.of 1⁆ = 1 :=
    ((primrecPred_haltingFactor_wordProblem.comp (Primrec.fst.pair (hcomm_op 0))).and
      (primrecPred_haltingFactor_wordProblem.comp (Primrec.fst.pair (hcomm_op 1)))).primrecRel
  have hall : PrimrecRel fun (L : List ℕ) (w : FreeGroup (ℕ × Fin 2)) ↦
      ∀ n ∈ L,
        PresentedGroup.mk (haltingFactorRelators n) ⁅coordProjHom n w, FreeGroup.of 0⁆ = 1 ∧
          PresentedGroup.mk (haltingFactorRelators n) ⁅coordProjHom n w, FreeGroup.of 1⁆ = 1 :=
    PrimrecRel.forall_mem_list hrel
  exact (hall.comp primrec_wordIndices Primrec.id).of_eq fun w ↦
    (mk_mem_center_haltingSumRelators_iff_wordIndices w).symm

/-- **Decidable center membership for $H = \bigoplus_{n \in \mathbb{N}} H_n$**: the set of words
in `FreeGroup (ℕ × Fin 2)` representing central elements of `PresentedGroup haltingSumRelators`
is computable. -/
theorem computablePred_mem_center_haltingSumRelators :
    ComputablePred fun w : FreeGroup (ℕ × Fin 2) ↦
      PresentedGroup.mk haltingSumRelators w ∈
        Subgroup.center (PresentedGroup haltingSumRelators) :=
  primrecPred_mem_center_haltingSumRelators.computablePred

/-- **Computably enumerable center for $H = \bigoplus_{n \in \mathbb{N}} H_n$**: the preimage of
`Subgroup.center (PresentedGroup haltingSumRelators)` in `FreeGroup (ℕ × Fin 2)` is computably
enumerable. -/
theorem rePred_mem_center_haltingSumRelators :
    REPred fun w : FreeGroup (ℕ × Fin 2) ↦
      PresentedGroup.mk haltingSumRelators w ∈
        Subgroup.center (PresentedGroup haltingSumRelators) :=
  computablePred_mem_center_haltingSumRelators.to_re

end HaltingDirectSumPresentation

/-! ### 3. Walk Elements $m_n$ and Exact Norm Dichotomy on $H_n$ -/

section WalkNormDichotomy

private noncomputable def ell2ReindexCLM {α β : Type*} (σ : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : β ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun y ↦ ξ (σ.symm y),
        (memℓp_gen_iff (by norm_num)).mpr
          (σ.symm.summable_iff.mpr ((lp.memℓp ξ).summable (by norm_num)))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun ξ ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      exact le_of_eq (congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal))
        (σ.symm.tsum_eq fun x ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal))

private lemma ell2ReindexCLM_apply {α β : Type*} (σ : α ≃ β) (ξ : lp (fun _ : α ↦ ℂ) 2) (y : β) :
    ell2ReindexCLM σ ξ y = ξ (σ.symm y) :=
  rfl

private lemma norm_ell2ReindexCLM_apply {α β : Type*} (σ : α ≃ β) (ξ : lp (fun _ : α ↦ ℂ) 2) :
    ‖ell2ReindexCLM σ ξ‖ = ‖ξ‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal))
    (σ.symm.tsum_eq fun x ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)

private lemma ell2ReindexCLM_groupAlgebraToLeftRegular {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (f : MonoidAlgebra ℂ G₁) (ξ : lp (fun _ : G₁ ↦ ℂ) 2) :
    ell2ReindexCLM e.toEquiv (PaperLib.groupAlgebraToLeftRegular G₁ f ξ) =
      PaperLib.groupAlgebraToLeftRegular G₂ (MonoidAlgebra.mapDomain e f)
        (ell2ReindexCLM e.toEquiv ξ) := by
  refine MonoidAlgebra.induction_linear f (by simp)
    (fun f₁ f₂ ih₁ ih₂ ↦ ?_) fun g c ↦ ?_
  · rw [MonoidAlgebra.mapDomain_add, map_add, map_add, add_apply, add_apply, map_add, ih₁, ih₂]
  · ext y
    have harg : g⁻¹ * e.symm y = e.symm ((e g)⁻¹ * y) := by
      rw [map_mul, map_inv, e.symm_apply_apply]
    simp only [MonoidAlgebra.mapDomain_single, PaperLib.groupAlgebraToLeftRegular_single,
      smul_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ell2ReindexCLM_apply, PaperLib.leftRegularCLM_apply]
    exact congrArg (c * ·) (congrArg (⇑ξ) harg)

private lemma norm_groupAlgebraToLeftRegular_le_mapDomain {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (f : MonoidAlgebra ℂ G₁) :
    ‖PaperLib.groupAlgebraToLeftRegular G₁ f‖ ≤
      ‖PaperLib.groupAlgebraToLeftRegular G₂ (MonoidAlgebra.mapDomain e f)‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ by
    rw [← norm_ell2ReindexCLM_apply e.toEquiv (PaperLib.groupAlgebraToLeftRegular G₁ f ξ),
      ell2ReindexCLM_groupAlgebraToLeftRegular e f ξ,
      ← norm_ell2ReindexCLM_apply e.toEquiv ξ]
    exact (PaperLib.groupAlgebraToLeftRegular G₂ (MonoidAlgebra.mapDomain e f)).le_opNorm _

/-- Group isomorphisms `e : G₁ ≃* G₂` preserve the reduced group $C^*$-norm on $\mathbb{C}[G_1]$
via `MonoidAlgebra.mapDomain e`. -/
theorem norm_groupAlgebraToReducedGroupCStar_mapDomain {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (f : MonoidAlgebra ℂ G₁) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar G₂ (MonoidAlgebra.mapDomain e f)‖ =
      ‖PaperLib.groupAlgebraToReducedGroupCStar G₁ f‖ := by
  rw [MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar,
    MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar]
  refine le_antisymm ?_ (norm_groupAlgebraToLeftRegular_le_mapDomain e f)
  have hrev := norm_groupAlgebraToLeftRegular_le_mapDomain e.symm (MonoidAlgebra.mapDomain e f)
  have hcomp : MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.mapDomain e f) = f :=
    MonoidAlgebra.induction_linear f (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, h₁, h₂])
      fun g c ↦ by simp
  rwa [hcomp] at hrev

/-- The symmetric four-step walk element
$m_n = \frac{1}{4}(a_n + a_n^{-1} + b_n + b_n^{-1}) \in \mathbb{C}[H_n]$ on `HaltingFactor n`. -/
noncomputable def haltingFactorWalk (n : ℕ) : MonoidAlgebra ℂ (HaltingFactor n) :=
  (1 / 4 : ℂ) •
    (MonoidAlgebra.single (PresentedGroup.of 0) 1 +
      MonoidAlgebra.single (PresentedGroup.of 0)⁻¹ 1 +
      MonoidAlgebra.single (PresentedGroup.of 1) 1 +
      MonoidAlgebra.single (PresentedGroup.of 1)⁻¹ 1)

/-- Definitional unfolding of `haltingFactorWalk`. -/
theorem haltingFactorWalk_def (n : ℕ) :
    haltingFactorWalk n =
      (1 / 4 : ℂ) •
        (MonoidAlgebra.single (PresentedGroup.of 0) 1 +
          MonoidAlgebra.single (PresentedGroup.of 0)⁻¹ 1 +
          MonoidAlgebra.single (PresentedGroup.of 1) 1 +
          MonoidAlgebra.single (PresentedGroup.of 1)⁻¹ 1) := by
  rw [haltingFactorWalk]

/-- **Finite-case norm evaluation ($n \in K$)**: when `n ∈ Nat.Partrec.diagonalHaltingSet`,
`HaltingFactor n` is finite and `haltingFactorWalk n` has exact reduced $C^*$-norm $1$. -/
theorem norm_haltingFactorWalk_of_mem {n : ℕ} (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (HaltingFactor n) (haltingFactorWalk n)‖ = 1 := by
  have : Finite (HaltingFactor n) := finite_haltingFactor_of_mem hn
  rw [haltingFactorWalk_def]
  exact Group.norm_reducedGroupCStar_fourStepWalk_eq_one_of_finite
    (PresentedGroup.of 0) (PresentedGroup.of 1)

private lemma mapDomain_smul_eq {G₁ G₂ : Type*} (f : G₁ → G₂) (c : ℂ) (x : MonoidAlgebra ℂ G₁) :
    MonoidAlgebra.mapDomain f (c • x) = c • MonoidAlgebra.mapDomain f x := by
  ext g
  simp [MonoidAlgebra.coeff_mapDomain]

/-- **Free-case norm evaluation ($n \notin K$)**: when `n ∉ Nat.Partrec.diagonalHaltingSet`,
`HaltingFactor n` is isomorphic to $\mathbb{F}_2$ and `haltingFactorWalk n` has exact reduced
$C^*$-norm $\frac{\sqrt{3}}{2}$. -/
theorem norm_haltingFactorWalk_of_notMem {n : ℕ} (hn : n ∉ Nat.Partrec.diagonalHaltingSet) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (HaltingFactor n) (haltingFactorWalk n)‖ =
      Real.sqrt 3 / 2 := by
  rw [← norm_groupAlgebraToReducedGroupCStar_mapDomain (haltingFactorEquivOfNotMem hn)]
  have hmap :
      MonoidAlgebra.mapDomain (haltingFactorEquivOfNotMem hn) (haltingFactorWalk n) =
        FreeGroup.simpleWalkFinTwo := by
    rw [haltingFactorWalk_def, FreeGroup.simpleWalkFinTwo_def]
    simp only [mapDomain_smul_eq, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_single,
      map_inv, haltingFactorEquivOfNotMem_of]
  rw [hmap, FreeGroup.norm_reducedGroupCStar_simpleWalkFinTwo]

end WalkNormDichotomy

end Papers.arxiv_2610_05990

end
