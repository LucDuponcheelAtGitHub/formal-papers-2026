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

public import PaperLib.GroupTheory.Presentation.WordProblemEmbedding
public import PaperLib.GroupTheory.Geometric.RapidDecay.SubgroupEmbedding
public import Papers.arxiv_2610_05990.Defs
public import Papers.arxiv_2610_05990.HaltingFamily

/-!
# A Finitely Presented Group with Solvable Word Problem and Noncomputable C*_r(G)-Norm

This module formalizes Section 3 of Isaac Goldbring, *Computable presentations of reduced group
$C^*$-algebras of groups with the rapid decay property* (`arXiv:2610.05990v1`, `RD.tex`
lines 292–331), establishing the existence of a finitely presented group $G$ with solvable word
problem whose reduced group $C^*$-algebra $C^*_r(G)$ does not have computable norm:

1. **Signed generator valuations and effective subgroup descent of computable norms**:
   `presentedGenVal`, equivalence of word problem and computable norm predicates on
   `PresentedGroup rels`, and effective descent
   `hasComputableReducedNormOn_of_computable_embedding`.
2. **Solvable word problem and noncomputable $C^*_r(H)$-norm on $H = \bigoplus_{n \in \mathbb{N}}
   H_n$**: exact norm preservation for `haltingWalkComb n` (`1` vs. `√3 / 2`) deciding the diagonal
   halting set, yielding `not_hasComputableReducedNormOn_haltingSumRelators` and
   `not_hasComputableReducedNormOn_haltingDirectSum`.
3. **Finitely presented group witness via Ould Houcine's embedding theorem**:
   `exists_finitelyPresented_presentedGroup_not_hasComputableReducedNorm` and
   `exists_finitelyPresented_hasSolvableWordProblem_not_hasComputableReducedNorm`.

## Main declarations

- `Papers.arxiv_2610_05990.presentedGenVal`, `presentedGenVal_def`, `presentedGenVal_true`,
  `presentedGenVal_false`, `presentedGenVal_not`, `evalWord_presentedGenVal`,
  `isSymmetricGeneratingSet_range_presentedGenVal`, `hasSolvableWordProblemOn_presentedGenVal_iff`,
  `hasComputableReducedNorm_presentedGroup_iff`,
  `hasComputableReducedNormOn_of_computable_embedding`,
  `hasSolvableWordProblemOn_comp_mulEquiv_iff`, `hasComputableReducedNormOn_comp_mulEquiv_iff`.
- `Papers.arxiv_2610_05990.haltingWalkComb`, `haltingWalkComb_def`, `computable_haltingWalkComb`,
  `norm_evalFormalComb_haltingWalkComb_eq`, `norm_evalFormalComb_haltingWalkComb_of_mem`,
  `norm_evalFormalComb_haltingWalkComb_of_notMem`, `hasSolvableWordProblemOn_haltingSumRelators`,
  `not_hasComputableReducedNormOn_haltingSumRelators`,
  `isSymmetricGeneratingSet_haltingDirectSum`, `hasSolvableWordProblemOn_haltingDirectSum`,
  `not_hasComputableReducedNormOn_haltingDirectSum`.
- `Papers.arxiv_2610_05990.exists_finitelyPresented_presentedGroup_not_hasComputableReducedNorm`,
  `exists_finitelyPresented_hasSolvableWordProblem_not_hasComputableReducedNorm`.

## Source correspondence

- `RD.tex` (`arXiv:2610.05990v1`, Section 3, lines 292–331).

## Formalization Notes

None.
-/

public section

open scoped ENNReal GroupStarAlgebra Pointwise RestrictedProduct

namespace Papers.arxiv_2610_05990

open Computability PaperLib
open scoped Papers.arxiv_2610_05990

/-! ### 1. Signed Generator Valuation and Descent Along Effective Embeddings -/

section SignedGeneratorValuation

/-- Canonical signed-generator valuation `α × Bool → PresentedGroup rels` mapping `(a, true)` to
`PresentedGroup.of a` and `(a, false)` to `(PresentedGroup.of a)⁻¹` via
`PresentedGroup.mk rels (FreeGroup.mk [p])`. -/
def presentedGenVal {α : Type*} (rels : Set (FreeGroup α)) (p : α × Bool) :
    PresentedGroup rels :=
  PresentedGroup.mk rels (FreeGroup.mk [p])

/-- Definitional unfolding of `presentedGenVal`. -/
theorem presentedGenVal_def {α : Type*} (rels : Set (FreeGroup α)) (p : α × Bool) :
    presentedGenVal rels p = PresentedGroup.mk rels (FreeGroup.mk [p]) := by
  rw [presentedGenVal]

@[simp, grind =]
theorem presentedGenVal_true {α : Type*} (rels : Set (FreeGroup α)) (a : α) :
    presentedGenVal rels (a, true) = PresentedGroup.of a := by
  rw [presentedGenVal_def]; rfl

@[simp, grind =]
theorem presentedGenVal_false {α : Type*} (rels : Set (FreeGroup α)) (a : α) :
    presentedGenVal rels (a, false) = (PresentedGroup.of a)⁻¹ := by
  have hmk : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  rw [presentedGenVal_def, hmk, map_inv]
  rfl

@[simp, grind =]
theorem presentedGenVal_not {α : Type*} (rels : Set (FreeGroup α)) (a : α) (b : Bool) :
    presentedGenVal rels (a, !b) = (presentedGenVal rels (a, b))⁻¹ := by
  cases b <;> simp

/-- Evaluating a signed word `L : List (α × Bool)` along `presentedGenVal rels` yields
`PresentedGroup.mk rels (FreeGroup.mk L)`. -/
@[grind =]
theorem evalWord_presentedGenVal {α : Type*} (rels : Set (FreeGroup α)) (L : List (α × Bool)) :
    evalWord (presentedGenVal rels) L = PresentedGroup.mk rels (FreeGroup.mk L) := by
  induction L with
  | nil =>
    rw [evalWord_nil]
    rfl
  | cons p L ih =>
    rw [evalWord_cons, ih, presentedGenVal_def, ← map_mul, FreeGroup.mul_mk, List.singleton_append]

/-- For every presentation `rels : Set (FreeGroup α)`, the range of `presentedGenVal rels` is a
symmetric generating set of `PresentedGroup rels`. -/
theorem isSymmetricGeneratingSet_range_presentedGenVal {α : Type*} (rels : Set (FreeGroup α)) :
    Group.IsSymmetricGeneratingSet (Set.range (presentedGenVal rels)) := by
  classical
  rw [Group.isSymmetricGeneratingSet_iff]
  refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · ext g
    simp only [Set.mem_inv, Set.mem_range]
    exact ⟨fun ⟨⟨a, b⟩, hp⟩ ↦ ⟨(a, !b), by rw [presentedGenVal_not, hp, inv_inv]⟩,
      fun ⟨⟨a, b⟩, hp⟩ ↦ ⟨(a, !b), by rw [presentedGenVal_not, hp]⟩⟩
  · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    change PresentedGroup.mk rels w ∈ _
    rw [← FreeGroup.mk_toWord (x := w), ← evalWord_presentedGenVal]
    induction w.toWord with
    | nil => simp
    | cons p L ih =>
      rw [evalWord_cons]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, rfl⟩) ih

/-- Over any `Primcodable` alphabet `α`, solvability of the word problem relative to
`presentedGenVal rels` is equivalent to `PresentedGroup.HasSolvableWordProblem rels`. -/
theorem hasSolvableWordProblemOn_presentedGenVal_iff {α : Type*} [Primcodable α]
    (rels : Set (FreeGroup α)) :
    HasSolvableWordProblemOn (presentedGenVal rels) ↔
      PresentedGroup.HasSolvableWordProblem rels := by
  rw [hasSolvableWordProblemOn_iff, PresentedGroup.hasSolvableWordProblem_iff]
  exact ⟨fun hL ↦ ComputablePred.computable_of_manyOneReducible
      ⟨FreeGroup.primToWord, FreeGroup.computable_primToWord, fun w ↦ by
        dsimp only; rw [evalWord_presentedGenVal, FreeGroup.mk_primToWord]⟩ hL,
    fun hw ↦ ComputablePred.computable_of_manyOneReducible
      ⟨FreeGroup.mk, FreeGroup.computable_mk, fun L ↦ by
        dsimp only; rw [evalWord_presentedGenVal]⟩ hw⟩

/-- Over any finite `Primcodable` alphabet `α`, intrinsic computability of the reduced $C^*$-norm
on `PresentedGroup rels` is equivalent to `HasComputableReducedNormOn (presentedGenVal rels)`. -/
theorem hasComputableReducedNorm_presentedGroup_iff {α : Type*} [Finite α] [Primcodable α]
    (rels : Set (FreeGroup α)) :
    HasComputableReducedNorm (PresentedGroup rels) ↔
      HasComputableReducedNormOn (presentedGenVal rels) :=
  hasComputableReducedNorm_iff_of_isSymmetricGeneratingSet
    (isSymmetricGeneratingSet_range_presentedGenVal rels)

/-- **Descent of computable reduced $C^*$-norm along effective embeddings**: if
`ι : PresentedGroup rels →* PresentedGroup R` is an injective group homomorphism intertwined with a
computable free-group homomorphism `φ : FreeGroup α →* FreeGroup β` (`∀ w, ι (mk rels w) =
mk R (φ w)`), then computability of the reduced $C^*$-norm on `presentedGenVal R` implies
computability of the reduced $C^*$-norm on `presentedGenVal rels`. -/
theorem hasComputableReducedNormOn_of_computable_embedding {α β : Type*}
    [Primcodable α] [Primcodable β] {rels : Set (FreeGroup α)} {R : Set (FreeGroup β)}
    {φ : FreeGroup α →* FreeGroup β} {ι : PresentedGroup rels →* PresentedGroup R}
    (hφ : Computable φ) (hι : Function.Injective ι)
    (hcomm : ∀ w : FreeGroup α, ι (PresentedGroup.mk rels w) = PresentedGroup.mk R (φ w))
    (hnorm : HasComputableReducedNormOn (presentedGenVal R)) :
    HasComputableReducedNormOn (presentedGenVal rels) := by
  obtain ⟨approx, hcomp, hspec⟩ := hasComputableReducedNormOn_iff.mp hnorm
  let f : α × Bool → List (β × Bool) := fun p ↦ (φ (FreeGroup.mk [p])).primToWord
  have hf_comp : Computable f :=
    FreeGroup.computable_primToWord.comp
      (hφ.comp (FreeGroup.computable_mk.comp
        (Computable.list_cons.comp Computable.id (Computable.const ([] : List (α × Bool))))))
  have hf_eval : ∀ p : α × Bool,
      evalWord (presentedGenVal R) (f p) = (ι ∘ presentedGenVal rels) p := fun p ↦ by
    dsimp only [f, Function.comp_apply]
    rw [evalWord_presentedGenVal, FreeGroup.mk_primToWord, presentedGenVal_def, hcomm]
  have hnorm_eq : ∀ x : FormalComb (α × Bool),
      ‖PaperLib.groupAlgebraToReducedGroupCStar (PresentedGroup R)
          (evalFormalComb (presentedGenVal R) (substFormalComb f x))‖ =
        ‖PaperLib.groupAlgebraToReducedGroupCStar (PresentedGroup rels)
          (evalFormalComb (presentedGenVal rels) x)‖ := fun x ↦ by
    rw [evalFormalComb_substFormalComb hf_eval x, ← mapDomain_evalFormalComb,
      MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_of_injective ι hι]
  refine hasComputableReducedNormOn_iff.mpr
    ⟨fun q ↦ approx (substFormalComb f q.1, q.2),
      hcomp.comp (((computable_substFormalComb hf_comp).comp Computable.fst).pair Computable.snd),
      fun x ε hε ↦ ?_⟩
  have h := hspec (substFormalComb f x) ε hε
  rwa [hnorm_eq x] at h

private lemma isSymmetricGeneratingSet_range_comp_mulEquiv {S G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {val : S → G₁}
    (h : Group.IsSymmetricGeneratingSet (Set.range val)) :
    Group.IsSymmetricGeneratingSet (Set.range (e ∘ val)) := by
  obtain ⟨hinv, hcl⟩ := Group.isSymmetricGeneratingSet_iff.mp h
  rw [Group.isSymmetricGeneratingSet_iff]
  refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · ext x
    simp only [Set.mem_inv, Set.mem_range, Function.comp_apply]
    have hsymm : ∀ s : S, ∃ t : S, val t = (val s)⁻¹ := fun s ↦ by
      have hm : (val s)⁻¹ ∈ (Set.range val)⁻¹ := Set.inv_mem_inv.mpr ⟨s, rfl⟩
      rw [hinv] at hm
      exact hm
    exact ⟨fun ⟨s, hs⟩ ↦ let ⟨t, ht⟩ := hsymm s; ⟨t, by rw [ht, map_inv, hs, inv_inv]⟩,
      fun ⟨s, hs⟩ ↦ let ⟨t, ht⟩ := hsymm s; ⟨t, by rw [ht, map_inv, hs]⟩⟩
  · have hx : e.symm x ∈ Subgroup.closure (Set.range val) := by
      rw [hcl]
      trivial
    have himg : ∀ g ∈ Subgroup.closure (Set.range val),
        e g ∈ Subgroup.closure (Set.range (e ∘ val)) := fun g hg ↦
      Subgroup.closure_induction
        (fun _ ⟨s, hs⟩ ↦ hs ▸ Subgroup.subset_closure ⟨s, rfl⟩)
        (by rw [map_one]; exact Subgroup.one_mem _)
        (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂)
        (fun _ _ ih ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ih) hg
    simpa only [e.apply_symm_apply] using himg (e.symm x) hx

/-- Group isomorphisms preserve symmetric generating valuations. -/
theorem isSymmetricGeneratingSet_range_comp_mulEquiv_iff {S G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (val : S → G₁) :
    Group.IsSymmetricGeneratingSet (Set.range (e ∘ val)) ↔
      Group.IsSymmetricGeneratingSet (Set.range val) := by
  refine ⟨fun h ↦ ?_, isSymmetricGeneratingSet_range_comp_mulEquiv e⟩
  have h' := isSymmetricGeneratingSet_range_comp_mulEquiv e.symm h
  have hcomp : e.symm ∘ (e ∘ val) = val := funext fun s ↦ e.symm_apply_apply (val s)
  rwa [hcomp] at h'

/-- Group isomorphisms preserve `HasSolvableWordProblemOn` along postcomposition. -/
theorem hasSolvableWordProblemOn_comp_mulEquiv_iff {S G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Primcodable S] (e : G₁ ≃* G₂) (val : S → G₁) :
    HasSolvableWordProblemOn (e ∘ val) ↔ HasSolvableWordProblemOn val := by
  rw [hasSolvableWordProblemOn_iff, hasSolvableWordProblemOn_iff]
  have heq : ∀ w : List S, (evalWord (e ∘ val) w = 1) ↔ (evalWord val w = 1) := fun w ↦ by
    change evalWord (e.toMonoidHom ∘ val) w = 1 ↔ _
    rw [← map_evalWord, map_eq_one_iff e.toMonoidHom e.injective]
  exact ⟨fun h ↦ h.of_eq heq, fun h ↦ h.of_eq fun w ↦ (heq w).symm⟩

/-- Group isomorphisms preserve `HasComputableReducedNormOn` along postcomposition. -/
theorem hasComputableReducedNormOn_comp_mulEquiv_iff {S G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Primcodable S] (e : G₁ ≃* G₂) (val : S → G₁) :
    HasComputableReducedNormOn (e ∘ val) ↔ HasComputableReducedNormOn val := by
  rw [hasComputableReducedNormOn_iff, hasComputableReducedNormOn_iff]
  have hnorm : ∀ x : FormalComb S,
      ‖PaperLib.groupAlgebraToReducedGroupCStar G₂ (evalFormalComb (e ∘ val) x)‖ =
        ‖PaperLib.groupAlgebraToReducedGroupCStar G₁ (evalFormalComb val x)‖ := fun x ↦ by
    change ‖PaperLib.groupAlgebraToReducedGroupCStar G₂
        (evalFormalComb (e.toMonoidHom ∘ val) x)‖ = _
    rw [← mapDomain_evalFormalComb, MulEquiv.coe_toMonoidHom,
      norm_groupAlgebraToReducedGroupCStar_mapDomain e]
  exact ⟨fun ⟨approx, hcomp, hspec⟩ ↦ ⟨approx, hcomp, fun x ε hε ↦ by
      have h := hspec x ε hε; rwa [hnorm x] at h⟩,
    fun ⟨approx, hcomp, hspec⟩ ↦ ⟨approx, hcomp, fun x ε hε ↦ by
      have h := hspec x ε hε; rwa [← hnorm x] at h⟩⟩

end SignedGeneratorValuation

/-! ### 2. Countable Direct Sum $H = \bigoplus_{n \in \mathbb{N}} H_n$: Solvable Word Problem and
Noncomputable $C^*_r(H)$-Norm -/

section CountableDirectSumNoncomputableNorm

/-- Formal $\mathbb{Q}(i)$-combination representing the symmetric four-step walk element
$m_n = \frac{1}{4}(a_n + a_n^{-1} + b_n + b_n^{-1})$ in the $n$-th summand of
`PresentedGroup haltingSumRelators`. -/
def haltingWalkComb (n : ℕ) : FormalComb ((ℕ × Fin 2) × Bool) :=
  let q : GaussianRat := algebraMap ℚ GaussianRat (1 / 4)
  [(q, [((n, 0), true)]),
   (q, [((n, 0), false)]),
   (q, [((n, 1), true)]),
   (q, [((n, 1), false)])]

/-- Definitional unfolding of `haltingWalkComb`. -/
theorem haltingWalkComb_def (n : ℕ) :
    haltingWalkComb n =
      [(algebraMap ℚ GaussianRat (1 / 4), [((n, 0), true)]),
       (algebraMap ℚ GaussianRat (1 / 4), [((n, 0), false)]),
       (algebraMap ℚ GaussianRat (1 / 4), [((n, 1), true)]),
       (algebraMap ℚ GaussianRat (1 / 4), [((n, 1), false)])] := by
  rw [haltingWalkComb]

/-- The formal walk sequence `n ↦ haltingWalkComb n` is computable. -/
theorem computable_haltingWalkComb : Computable haltingWalkComb := by
  let q : GaussianRat := algebraMap ℚ GaussianRat (1 / 4)
  have hterm : ∀ (i : Fin 2) (b : Bool),
      Computable fun n : ℕ ↦ (q, [((n, i), b)]) := fun i b ↦
    (Computable.const q).pair
      (Computable.list_cons.comp
        ((Computable.id.pair (Computable.const i)).pair (Computable.const b))
        (Computable.const ([] : List ((ℕ × Fin 2) × Bool))))
  exact Computable.list_cons.comp (hterm 0 true)
    (Computable.list_cons.comp (hterm 0 false)
      (Computable.list_cons.comp (hterm 1 true)
        (Computable.list_cons.comp (hterm 1 false)
          (Computable.const ([] : FormalComb ((ℕ × Fin 2) × Bool))))))

private lemma mapDomain_haltingSumPresentedEquiv_haltingWalkComb (n : ℕ) :
    MonoidAlgebra.mapDomain haltingSumPresentedEquiv
        (evalFormalComb (presentedGenVal haltingSumRelators) (haltingWalkComb n)) =
      MonoidAlgebra.mapDomain
        (RestrictedProduct.mulSingleMonoidHom (fun k ↦ (⊥ : Subgroup (HaltingFactor k))) n)
        (haltingFactorWalk n) := by
  change MonoidAlgebra.mapDomain haltingSumPresentedEquiv.toMonoidHom
      (evalFormalComb (presentedGenVal haltingSumRelators) (haltingWalkComb n)) = _
  rw [mapDomain_evalFormalComb, haltingWalkComb_def, evalFormalComb_cons, evalFormalComb_cons,
    evalFormalComb_cons, evalFormalComb_cons, evalFormalComb_nil, add_zero,
    evalWord_singleton, evalWord_singleton, evalWord_singleton, evalWord_singleton]
  have hq : gaussianRatToComplex (algebraMap ℚ GaussianRat (1 / 4)) = (1 / 4 : ℂ) := by
    rw [AlgHom.commutes]
    norm_num
  simp only [Function.comp_apply, MulEquiv.coe_toMonoidHom, presentedGenVal_true,
    presentedGenVal_false, map_inv, haltingSumPresentedEquiv_of, hq]
  rw [haltingFactorWalk_def, smul_add, smul_add, smul_add, MonoidAlgebra.smul_single',
    MonoidAlgebra.smul_single', MonoidAlgebra.smul_single', MonoidAlgebra.smul_single', mul_one,
    MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_inv, map_inv]
  abel

/-- **Norm preservation from $H_n$ to $H = \bigoplus_{k \in \mathbb{N}} H_k$**: the reduced
$C^*$-norm of `haltingWalkComb n` in `PresentedGroup haltingSumRelators` equals the reduced
$C^*$-norm of `haltingFactorWalk n` in `HaltingFactor n`. -/
theorem norm_evalFormalComb_haltingWalkComb_eq (n : ℕ) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (PresentedGroup haltingSumRelators)
        (evalFormalComb (presentedGenVal haltingSumRelators) (haltingWalkComb n))‖ =
      ‖PaperLib.groupAlgebraToReducedGroupCStar (HaltingFactor n) (haltingFactorWalk n)‖ := by
  rw [← norm_groupAlgebraToReducedGroupCStar_mapDomain haltingSumPresentedEquiv,
    mapDomain_haltingSumPresentedEquiv_haltingWalkComb,
    MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_restrictedProduct_mulSingle
      HaltingFactor n (haltingFactorWalk n)]

/-- When `n ∈ Nat.Partrec.diagonalHaltingSet`, `haltingWalkComb n` has reduced $C^*$-norm $1$ in
`PresentedGroup haltingSumRelators`. -/
theorem norm_evalFormalComb_haltingWalkComb_of_mem {n : ℕ}
    (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (PresentedGroup haltingSumRelators)
        (evalFormalComb (presentedGenVal haltingSumRelators) (haltingWalkComb n))‖ = 1 := by
  rw [norm_evalFormalComb_haltingWalkComb_eq, norm_haltingFactorWalk_of_mem hn]

/-- When `n ∉ Nat.Partrec.diagonalHaltingSet`, `haltingWalkComb n` has reduced $C^*$-norm
$\frac{\sqrt{3}}{2}$ in `PresentedGroup haltingSumRelators`. -/
theorem norm_evalFormalComb_haltingWalkComb_of_notMem {n : ℕ}
    (hn : n ∉ Nat.Partrec.diagonalHaltingSet) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (PresentedGroup haltingSumRelators)
        (evalFormalComb (presentedGenVal haltingSumRelators) (haltingWalkComb n))‖ =
      Real.sqrt 3 / 2 := by
  rw [norm_evalFormalComb_haltingWalkComb_eq, norm_haltingFactorWalk_of_notMem hn]

/-- The countable direct-sum presentation `haltingSumRelators` has solvable word problem on its
signed-generator valuation `presentedGenVal haltingSumRelators`. -/
theorem hasSolvableWordProblemOn_haltingSumRelators :
    HasSolvableWordProblemOn (presentedGenVal haltingSumRelators) :=
  (hasSolvableWordProblemOn_presentedGenVal_iff haltingSumRelators).mpr
    hasSolvableWordProblem_haltingSumRelators

private lemma sqrt_three_div_two_lt_nine_tenths : Real.sqrt 3 / 2 < 9 / 10 := by
  have hlt : Real.sqrt 3 < 9 / 5 :=
    calc Real.sqrt 3 < Real.sqrt ((9 / 5 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 9 / 5 := Real.sqrt_sq (by positivity)
  linarith

/-- **Noncomputability of the $C^*_r(H)$-norm on `PresentedGroup haltingSumRelators`**: the reduced
group $C^*$-norm on `PresentedGroup haltingSumRelators` is not computable relative to
`presentedGenVal haltingSumRelators`. -/
theorem not_hasComputableReducedNormOn_haltingSumRelators :
    ¬ HasComputableReducedNormOn (presentedGenVal haltingSumRelators) := by
  intro hnorm
  obtain ⟨approx, hcomp, hspec⟩ := hasComputableReducedNormOn_iff.mp hnorm
  have hupper : Computable fun n : ℕ ↦ (approx (haltingWalkComb n, (1 / 20 : ℚ))).2 :=
    Computable.snd.comp
      (hcomp.comp (computable_haltingWalkComb.pair (Computable.const (1 / 20 : ℚ))))
  have hpred : ComputablePred fun n : ℕ ↦
      (19 / 20 : ℚ) ≤ (approx (haltingWalkComb n, (1 / 20 : ℚ))).2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (19 / 20 : ℚ)).pair hupper, fun _ ↦ Iff.rfl⟩ computablePred_rat_le
  have hK : ComputablePred (· ∈ Nat.Partrec.diagonalHaltingSet) := by
    refine hpred.of_eq fun n ↦ ?_
    obtain ⟨_, hlen, hlo, hhi⟩ := hspec (haltingWalkComb n) (1 / 20) (by norm_num)
    refine ⟨fun hge ↦ by_contra fun hn ↦ ?_, fun hn ↦ ?_⟩
    · rw [norm_evalFormalComb_haltingWalkComb_of_notMem hn] at hlo
      have ha_gt : (9 / 10 : ℚ) < (approx (haltingWalkComb n, 1 / 20)).1 := by linarith
      have ha_real : ((9 / 10 : ℚ) : ℝ) < ((approx (haltingWalkComb n, 1 / 20)).1 : ℝ) :=
        Rat.cast_lt.mpr ha_gt
      push_cast at ha_real
      linarith [sqrt_three_div_two_lt_nine_tenths]
    · rw [norm_evalFormalComb_haltingWalkComb_of_mem hn] at hhi
      have hb_ge : (1 : ℚ) ≤ (approx (haltingWalkComb n, 1 / 20)).2 :=
        Rat.cast_le.mp (by simpa only [Rat.cast_one] using hhi)
      linarith
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hK

/-- The image of `presentedGenVal haltingSumRelators` under `haltingSumPresentedEquiv` is a
symmetric generating set of `HaltingDirectSum`. -/
theorem isSymmetricGeneratingSet_haltingDirectSum :
    Group.IsSymmetricGeneratingSet
      (Set.range (haltingSumPresentedEquiv ∘ presentedGenVal haltingSumRelators)) :=
  (isSymmetricGeneratingSet_range_comp_mulEquiv_iff haltingSumPresentedEquiv
    (presentedGenVal haltingSumRelators)).mpr
    (isSymmetricGeneratingSet_range_presentedGenVal haltingSumRelators)

/-- `HaltingDirectSum` has solvable word problem on its canonical signed-generator valuation
`haltingSumPresentedEquiv ∘ presentedGenVal haltingSumRelators`. -/
theorem hasSolvableWordProblemOn_haltingDirectSum :
    HasSolvableWordProblemOn (haltingSumPresentedEquiv ∘ presentedGenVal haltingSumRelators) :=
  (hasSolvableWordProblemOn_comp_mulEquiv_iff haltingSumPresentedEquiv
    (presentedGenVal haltingSumRelators)).mpr hasSolvableWordProblemOn_haltingSumRelators

/-- `HaltingDirectSum` does not have computable reduced $C^*$-norm on its canonical
signed-generator valuation `haltingSumPresentedEquiv ∘ presentedGenVal haltingSumRelators`. -/
theorem not_hasComputableReducedNormOn_haltingDirectSum :
    ¬ HasComputableReducedNormOn
        (haltingSumPresentedEquiv ∘ presentedGenVal haltingSumRelators) :=
  mt (hasComputableReducedNormOn_comp_mulEquiv_iff haltingSumPresentedEquiv
    (presentedGenVal haltingSumRelators)).mp not_hasComputableReducedNormOn_haltingSumRelators

end CountableDirectSumNoncomputableNorm

/-! ### 3. Finitely Presented Group with Solvable Word Problem and Noncomputable $C^*_r(G)$-Norm -/

section FinitelyPresentedNoncomputableNorm

/-- Explicit `Finset`-presented witness: there exist $m \in \mathbb{N}$ and a finite relator set
$S \subseteq \mathbb{F}_m$ such that $G = \langle \mathrm{Fin}\,m \mid S \rangle$ is finitely
presented and has solvable word problem, yet its reduced group $C^*$-algebra norm is not
computable. -/
theorem exists_finitelyPresented_presentedGroup_not_hasComputableReducedNorm :
    ∃ (m : ℕ) (S : Finset (FreeGroup (Fin m))),
      Group.IsFinitelyPresented (PresentedGroup (S : Set (FreeGroup (Fin m)))) ∧
      HasSolvableWordProblem (PresentedGroup (S : Set (FreeGroup (Fin m)))) ∧
      ¬ HasComputableReducedNorm (PresentedGroup (S : Set (FreeGroup (Fin m)))) := by
  obtain ⟨m, S, φ, ι, hφ, hι, hcomm, -, hWPS⟩ :=
    PresentedGroup.ouldHoucine_exists_finitelyPresented_embedding_preserving_center
      haltingSumRelators hasSolvableWordProblem_haltingSumRelators
      computablePred_mem_center_haltingSumRelators
  refine ⟨m, S, PresentedGroup.isFinitelyPresented_of_finset S,
    (hasSolvableWordProblem_presentedGroup_iff (S : Set (FreeGroup (Fin m)))).mpr hWPS,
    fun hnorm ↦ not_hasComputableReducedNormOn_haltingSumRelators
      (hasComputableReducedNormOn_of_computable_embedding hφ hι hcomm
        ((hasComputableReducedNorm_presentedGroup_iff _).mp hnorm))⟩

/-- There exists a finitely presented group $G$ with solvable word problem for which the norm on
$C^*_r(G)$ is not computable (`RD.tex` lines 296–298). -/
theorem exists_finitelyPresented_hasSolvableWordProblem_not_hasComputableReducedNorm :
    ∃ (G : Type) (_ : Group G),
      Group.IsFinitelyPresented G ∧
      HasSolvableWordProblem G ∧
      ¬ HasComputableReducedNorm G := by
  obtain ⟨m, S, hFP, hWP, hNotNorm⟩ :=
    exists_finitelyPresented_presentedGroup_not_hasComputableReducedNorm
  exact ⟨PresentedGroup (S : Set (FreeGroup (Fin m))), inferInstance, hFP, hWP, hNotNorm⟩

end FinitelyPresentedNoncomputableNorm

end Papers.arxiv_2610_05990

end
