module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Butbaia, Paul Orland, Coco Huang,
   Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper,
   Sergei Gukov, "Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative
   Algebra", arXiv:2606.22922 (v1), https://arxiv.org/abs/2606.22922v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22922.LinearPresentation

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Category.GradedModuleCat.DegreeQuotient
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Low-Degree Bounds, Syzygy-Degree Tests, Single-Variable Lifting, and Polarization

This module formalizes four structural results on linearly presented monomial ideals and
non-Hirsch generator graphs from *Hierarchical Reinforcement Learning for Sparse-Reward Search
in Commutative Algebra* (`arXiv:2606.22922v1`):

1. **Low-degree Hirsch bound (`d ≤ 2`)**:
   `diam_generatorGraph_le_of_le_two`, `not_isNonHirsch_of_le_two`, and `not_isNonHirsch_two`,
   showing that linearly presented squarefree monomial ideals of degree `d ≤ 2` satisfy
   `diam ≤ d` and therefore cannot be non-Hirsch.
2. **Minimal first-syzygy degrees and Macaulay2 linearity test**:
   `syzOneDegrees`, `syzOneDegrees_subset_Ioi`,
   `isLinearlyPresented_iff_syzOneDegrees_subset_singleton`,
   `syzOneDegrees_eq_empty_of_card_le_one`, `syzOneDegrees_nonempty_of_two_le_card`,
   `m2_isLinear_iff`, `m2_isLinear_iff_isGreatest`, and `m2_isLinear_counterexample`
   showing that checking `max degrees source syz gens I = d + 1` is exact whenever at least two
   generators are present, while failing on zero or principal ideals (`S.card ≤ 1`).
3. **Single-variable lifting (`I ↦ x_{n+1} I`)**:
   `liftOptionSubset`, `liftOptionFamily`, `liftOptionGraphIso`, `diam_liftOptionFamily`,
   `squarefreeMonomialIdeal_liftOptionFamily`, `isReducibleEdge_liftOptionFamily_iff`,
   `irredHeuristic_liftOptionFamily`, `isLinearlyPresented_liftOptionFamily_iff`, and
   `isNonHirsch_of_irredHeuristic_eq_zero`.
4. **Polarization reduction to squarefree ideals**:
   `minimalMonomialExponents_polarizeIdeal_of_isGeneratedInSingleDegree`,
   `isGeneratedInSingleDegree_polarizeIdeal`,
   `exists_finset_eq_squarefreeMonomialIdeal_polarizeIdeal`,
   `card_sdiff_support_polarizeExponent`, and `isLinearlyPresented_polarizeIdeal_squarefree_iff`.

## Main declarations

* `Papers.arxiv_2606_22922.diam_generatorGraph_le_of_le_two`,
  `Papers.arxiv_2606_22922.not_isNonHirsch_of_le_two`,
  `Papers.arxiv_2606_22922.not_isNonHirsch_two`.
* `Papers.arxiv_2606_22922.syzOneDegrees`,
  `Papers.arxiv_2606_22922.syzOneDegrees_subset_Ioi`,
  `Papers.arxiv_2606_22922.isLinearlyPresented_iff_syzOneDegrees_subset_singleton`,
  `Papers.arxiv_2606_22922.syzOneDegrees_eq_empty_of_card_le_one`,
  `Papers.arxiv_2606_22922.syzOneDegrees_nonempty_of_two_le_card`,
  `Papers.arxiv_2606_22922.m2_isLinear_iff`,
  `Papers.arxiv_2606_22922.m2_isLinear_iff_isGreatest`,
  `Papers.arxiv_2606_22922.m2_isLinear_counterexample`.
* `Papers.arxiv_2606_22922.liftOptionSubset`, `Papers.arxiv_2606_22922.liftOptionFamily`,
  `Papers.arxiv_2606_22922.liftOptionGraphIso`,
  `Papers.arxiv_2606_22922.diam_liftOptionFamily`,
  `Papers.arxiv_2606_22922.squarefreeMonomialIdeal_liftOptionFamily`,
  `Papers.arxiv_2606_22922.isReducibleEdge_liftOptionFamily_iff`,
  `Papers.arxiv_2606_22922.irredHeuristic_liftOptionFamily`,
  `Papers.arxiv_2606_22922.isLinearlyPresented_liftOptionFamily_iff`,
  `Papers.arxiv_2606_22922.isNonHirsch_of_irredHeuristic_eq_zero`.
* `Papers.arxiv_2606_22922.isGeneratedInSingleDegree_polarizeIdeal`,
  `Papers.arxiv_2606_22922.exists_finset_eq_squarefreeMonomialIdeal_polarizeIdeal`,
  `Papers.arxiv_2606_22922.card_sdiff_support_polarizeExponent`,
  `Papers.arxiv_2606_22922.isLinearlyPresented_polarizeIdeal_squarefree_iff`.

## Source correspondence

Corresponds to `arXiv:2606.22922v1`:
- `src/appendices/linear_ideals.tex` (lines 42–43): `diam_generatorGraph_le_of_le_two`,
  `not_isNonHirsch_of_le_two`, `not_isNonHirsch_two`.
- `src/appendices/rl_generated.tex` (`\label{lst:m2}`, lines 20–30): `syzOneDegrees`,
  `m2_isLinear_iff`, `m2_isLinear_iff_isGreatest`, `m2_isLinear_counterexample`.
- `src/appendices/new_ideals_from_old.tex` (lines 4–9): `liftOptionSubset`, `liftOptionFamily`,
  `liftOptionGraphIso`, `diam_liftOptionFamily`, `squarefreeMonomialIdeal_liftOptionFamily`,
  `isReducibleEdge_liftOptionFamily_iff`, `irredHeuristic_liftOptionFamily`,
  `isLinearlyPresented_liftOptionFamily_iff`, `isNonHirsch_of_irredHeuristic_eq_zero`.
- `src/appendices/linear_ideals.tex` (`\label{Conj0}` remark, lines 38–40):
  `isGeneratedInSingleDegree_polarizeIdeal`,
  `exists_finset_eq_squarefreeMonomialIdeal_polarizeIdeal`,
  `card_sdiff_support_polarizeExponent`, `isLinearlyPresented_polarizeIdeal_squarefree_iff`.

## Source notes

In `src/appendices/rl_generated.tex` (`\label{lst:m2}`, lines 20–30, `arXiv:2606.22922v1`), the
Macaulay2 check `{d+1} == max degrees source syz gens I` requires at least two minimal generators
(`2 ≤ S.card`). When `S.card ≤ 1` (e.g. a nonempty principal ideal such as `{{0, 1}}` in
`Fin 2`), `syzOneDegrees` is empty (`syzOneDegrees_eq_empty_of_card_le_one`) while
`MvPolynomial.IsLinearlyPresented` holds (`isLinearlyPresented_of_card_le_one`,
`m2_isLinear_counterexample`). See `## Formalization Notes` in
`Papers/arxiv_2606_22922/README.md`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_22922

/-! ### 1. Low-Degree Non-Existence of Non-Hirsch Ideals (`d ≤ 2`) -/

section LowDegree

universe u

/-- When `d ≤ 2`, any linearly presented equigenerated squarefree monomial ideal
`squarefreeMonomialIdeal k S` satisfies the Hirsch diameter bound
`(SimpleGraph.generatorGraph S).diam ≤ d`. -/
theorem diam_generatorGraph_le_of_le_two {V k : Type u} [DecidableEq V] [Field k] {d : ℕ}
    (hd : d ≤ 2) {S : Finset {s : Finset V // s.card = d}}
    (hlin : MvPolynomial.IsLinearlyPresented
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d) :
    (SimpleGraph.generatorGraph S).diam ≤ d := by
  by_cases hS : S.Nonempty
  · exact SimpleGraph.diam_generatorGraph_le_of_inCalG hd ((dao2022linearity S hS).mpr hlin)
  · have hsub : Subsingleton S := ⟨fun a b ↦ False.elim (hS ⟨a.1, a.2⟩)⟩
    have hdiam0 : (SimpleGraph.generatorGraph S).diam = 0 :=
      SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)
    omega

/-- No equigenerated squarefree monomial ideal of degree `d ≤ 2` is non-Hirsch. -/
theorem not_isNonHirsch_of_le_two {V k : Type u} [DecidableEq V] [Field k] {d : ℕ}
    (hd : d ≤ 2) (S : Finset {s : Finset V // s.card = d}) : ¬ IsNonHirsch k S := by
  intro h
  have hle := diam_generatorGraph_le_of_le_two hd h.isLinearlyPresented
  have hlt := h.lt_diam
  omega

/-- No equigenerated squarefree monomial ideal of degree `2` is non-Hirsch. -/
theorem not_isNonHirsch_two {V k : Type u} [DecidableEq V] [Field k]
    (S : Finset {s : Finset V // s.card = 2}) : ¬ IsNonHirsch k S :=
  not_isNonHirsch_of_le_two le_rfl S

end LowDegree

/-! ### 2. Minimal First-Syzygy Degrees and Macaulay2 `isLinear` Test -/

section SyzygyDegrees

open CategoryTheory CategoryTheory.Abelian

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- The set of integer degrees `j` in which the first syzygy module of
`squarefreeMonomialIdeal k S` has a nonzero graded Betti number `β_{1, j}`. -/
def syzOneDegrees {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : Set ℤ :=
  {j : ℤ |
    TauCeti.polyBetti
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) 1 j ≠ 0}

/-- Definitional formula for `syzOneDegrees`. -/
theorem syzOneDegrees_def {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    syzOneDegrees k S =
      {j : ℤ |
        TauCeti.polyBetti
          (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
            (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) 1 j ≠ 0} := (rfl)

/-- Membership characterization for `syzOneDegrees`. -/
@[simp, grind =]
theorem mem_syzOneDegrees_iff {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (j : ℤ) :
    j ∈ syzOneDegrees k S ↔
      TauCeti.polyBetti
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) 1 j ≠ 0 := Iff.rfl

private lemma squarefreeMonomial_eq_monomial_indicatorExp {V : Type*} (R : Type*) [CommSemiring R]
    (s : Finset V) :
    MvPolynomial.squarefreeMonomial R s = MvPolynomial.monomial (indicatorExp s) (1 : R) := by
  rw [indicatorExp_def, MvPolynomial.squarefreeMonomial_eq_monomial]

private lemma span_indicatorExp_eq_squarefreeMonomialIdeal {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    MvPolynomial.squarefreeMonomialIdeal k S =
      Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) ''
        ((fun s : {s : Finset V // s.card = d} ↦ indicatorExp s.1) ''
          (S : Set {s : Finset V // s.card = d}))) := by
  rw [MvPolynomial.squarefreeMonomialIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ by
    rw [squarefreeMonomial_eq_monomial_indicatorExp]

private lemma coeff_mul_monomial_one {V : Type*} {R : Type*} [CommSemiring R]
    (p : MvPolynomial V R) (α μ : V →₀ ℕ) :
    (p * MvPolynomial.monomial α (1 : R)).coeff μ = if α ≤ μ then p.coeff (μ - α) else 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  split_ifs with hα
  · rw [Finset.sum_eq_single (μ - α, α)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hb
      · subst hb
        exfalso
        apply hne
        refine Prod.ext ?_ rfl
        ext v
        have hv := congrArg (fun f : V →₀ ℕ ↦ f v) hab
        simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hv ⊢
        omega
      · simp
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_antidiagonal]
      ext v
      have hv := hα v
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
  · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hb
    · exfalso
      apply hα
      intro v
      have hv := congrArg (fun f : V →₀ ℕ ↦ f v) hab
      simp only [Finsupp.add_apply] at hv
      have hbv : α v = b v := congrArg (fun f : V →₀ ℕ ↦ f v) hb
      omega
    · simp

private noncomputable def presGen {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u : S) :
    (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
      (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)).grading.piece (d : ℤ) :=
  ⟨⟨MvPolynomial.squarefreeMonomial k u.1.1,
      MvPolynomial.squarefreeMonomial_mem_squarefreeMonomialIdeal k u.2⟩, by
    rw [TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff]
    dsimp only
    rw [squarefreeMonomial_eq_monomial_indicatorExp,
      show (d : ℤ) = ((indicatorExp u.1.1).degree : ℤ) by rw [degree_indicatorExp, u.1.2]]
    exact TauCeti.monomial_mem_mvPolynomialGrade V k (indicatorExp u.1.1) 1⟩

private noncomputable def presMap {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (fun _ : S ↦ (d : ℤ)) ⟶
      TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S) :=
  TauCeti.GradedModuleCat.freeLift (presGen k S)

private lemma presMap_surjective {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    Function.Surjective (presMap k S).hom := by
  rw [presMap, TauCeti.GradedModuleCat.freeLift_surjective_iff]
  refine top_unique fun y _ ↦ ?_
  rcases y with ⟨f, hf⟩
  have hf' : f ∈ Ideal.span (MvPolynomial.squarefreeMonomial k ''
      (Subtype.val '' (S : Set {s : Finset V // s.card = d}))) := by
    simpa only [MvPolynomial.squarefreeMonomialIdeal_def] using hf
  let J := TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
    (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)
  let U : Submodule (MvPolynomial V k) J :=
    Submodule.span (MvPolynomial V k) (Set.range fun u : S ↦ (presGen k S u : J))
  have hmem : ∀ (g : MvPolynomial V k)
      (hg : g ∈ Ideal.span (MvPolynomial.squarefreeMonomial k ''
        (Subtype.val '' (S : Set {s : Finset V // s.card = d})))),
      (⟨g, by simpa only [MvPolynomial.squarefreeMonomialIdeal_def] using hg⟩ : J) ∈ U := by
    intro g hg
    refine Submodule.span_induction
      (p := fun g hg ↦ (⟨g, by
        simpa only [MvPolynomial.squarefreeMonomialIdeal_def] using hg⟩ : J) ∈ U)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    · exact U.zero_mem
    · intro a b _ _ haU hbU
      exact U.add_mem haU hbU
    · intro r a _ haU
      exact U.smul_mem r haU
  exact hmem f hf'

private noncomputable def presShortComplex {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    ShortComplex (TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) :=
  ShortComplex.mk (TauCeti.GradedModuleCat.kernelι (presMap k S)) (presMap k S)
    (TauCeti.GradedModuleCat.kernelι_comp (presMap k S))

private lemma presShortComplex_shortExact {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : (presShortComplex k S).ShortExact where
  exact := TauCeti.GradedModuleCat.exact_iff.mpr
    (LinearMap.exact_subtype_ker_map (presMap k S).hom)
  mono_f := (TauCeti.GradedModuleCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
  epi_g := (TauCeti.GradedModuleCat.epi_iff_surjective _).mpr (presMap_surjective k S)

private noncomputable def presFreeEquiv {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (fun _ : S ↦ (d : ℤ)) ≃ₗ[
      MvPolynomial V k] (S → MvPolynomial V k) :=
  DirectSum.linearEquivFunOnFintype (MvPolynomial V k) S (fun _ ↦ MvPolynomial V k)

private lemma coe_presMap_eq_syzygyMap {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d})
    (c : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (fun _ : S ↦ (d : ℤ))) :
    ((presMap k S).hom c).1 = syzygyMap k S (presFreeEquiv k S c) := by
  classical
  let A := MvPolynomial V k
  let lhsMap : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
      (fun _ : S ↦ (d : ℤ)) →ₗ[A] A :=
    (MvPolynomial.squarefreeMonomialIdeal k S).subtype.comp (presMap k S).hom
  let rhsMap : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
      (fun _ : S ↦ (d : ℤ)) →ₗ[A] A :=
    (syzygyMap k S).comp (presFreeEquiv k S).toLinearMap
  have heq : lhsMap = rhsMap := by
    apply DirectSum.linearMap_ext
    intro u
    apply LinearMap.ext_ring
    dsimp only [lhsMap, rhsMap, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    have hsingle : presFreeEquiv k S (DirectSum.lof A S (fun _ ↦ A) u 1) = Pi.single u 1 := by
      ext w
      simp only [presFreeEquiv, DirectSum.linearEquivFunOnFintype_apply,
        DirectSum.lof_eq_of, DirectSum.of_apply, Pi.single_apply]
      by_cases huw : u = w <;> simp [huw, eq_comm]
    change ((presMap k S).hom (DirectSum.lof A S (fun _ ↦ A) u 1)).1 =
      syzygyMap k S (presFreeEquiv k S (DirectSum.lof A S (fun _ ↦ A) u 1))
    rw [presMap, TauCeti.GradedModuleCat.freeLift_lof, one_smul, hsingle, syzygyMap_single]
    rfl
  exact LinearMap.congr_fun heq c

private noncomputable def presKerEquivSyzygyMod {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    (presShortComplex k S).X₁ ≃ₗ[MvPolynomial V k] syzygyMod k S where
  toFun c := ⟨presFreeEquiv k S c.1, (mem_syzygyMod_iff k).mpr <| by
    rw [← syzygyMap_apply, ← coe_presMap_eq_syzygyMap k S c.1, LinearMap.mem_ker.mp c.2]
    rfl⟩
  invFun z := ⟨(presFreeEquiv k S).symm z.1, LinearMap.mem_ker.mpr <| Subtype.ext <| by
    rw [coe_presMap_eq_syzygyMap k S, (presFreeEquiv k S).apply_symm_apply, syzygyMap_apply]
    exact (mem_syzygyMod_iff k).mp z.2⟩
  left_inv c := Subtype.ext ((presFreeEquiv k S).symm_apply_apply c.1)
  right_inv z := Subtype.ext ((presFreeEquiv k S).apply_symm_apply z.1)
  map_add' c₁ c₂ := Subtype.ext ((presFreeEquiv k S).map_add c₁.1 c₂.1)
  map_smul' r c := Subtype.ext ((presFreeEquiv k S).map_smul r c.1)

private noncomputable def presGenKer {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) : (presShortComplex k S).X₁ :=
  (presKerEquivSyzygyMod k S).symm ⟨syzygyGen k S u v, mem_syzygyMod_syzygyGen k S u v⟩

private lemma span_presGenKer_eq_top {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    Submodule.span (MvPolynomial V k) (Set.range fun e : S × S ↦ presGenKer k S e.1 e.2) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hx : ((presKerEquivSyzygyMod k S x) : S → MvPolynomial V k) ∈
      Submodule.span (MvPolynomial V k) (Set.range fun e : S × S ↦ syzygyGen k S e.1 e.2) := by
    rw [← syzygyMod_eq_span_syzygyGen]
    exact (presKerEquivSyzygyMod k S x).2
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨r, hr⟩ := hx
  have hx_eq : x = ∑ e : S × S, r e • presGenKer k S e.1 e.2 := by
    apply (presKerEquivSyzygyMod k S).injective
    rw [map_sum]
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [presGenKer, map_smul, LinearEquiv.apply_symm_apply, SetLike.val_smul]
    exact hr.symm
  rw [hx_eq]
  exact Submodule.sum_mem _ fun e _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

private lemma mem_presKer_piece_iff {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) {p : ℤ} {c : (presShortComplex k S).X₁} :
    c ∈ (presShortComplex k S).X₁.grading.piece p ↔
      ∀ w : S, c.1 w ∈ TauCeti.mvPolynomialGrade V k (p - (d : ℤ)) :=
  (TauCeti.InternalGrading.mem_ker_piece _ _).trans
    (TauCeti.GradedModuleCat.mem_free_piece_iff _ _ p c.1)

private lemma presKer_piece_eq_bot_of_le {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {p : ℤ} (hp : p ≤ (d : ℤ)) :
    (presShortComplex k S).X₁.grading.piece p = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).mpr fun c hc ↦ ?_
  rw [mem_presKer_piece_iff] at hc
  rcases lt_or_eq_of_le hp with hlt | rfl
  · refine Subtype.ext (DFinsupp.ext fun u ↦ ?_)
    have hu := hc u
    rw [TauCeti.mvPolynomialGrade_of_neg V k (sub_neg.mpr hlt), Submodule.mem_bot] at hu
    change c.1 u = 0
    exact hu
  · have hc0 : ∀ u : S, c.1 u = MvPolynomial.C (MvPolynomial.constantCoeff (c.1 u)) := fun u ↦ by
      have hu := hc u
      rw [sub_self] at hu
      exact (congrArg Subtype.val
        ((TauCeti.mvPolynomialGradeZeroRingEquiv V k).left_inv ⟨c.1 u, hu⟩)).symm
    have hsyz : (∑ u : S, c.1 u * MvPolynomial.squarefreeMonomial k u.1.1) = 0 :=
      (mem_syzygyMod_iff k).mp (presKerEquivSyzygyMod k S c).2
    refine Subtype.ext (DFinsupp.ext fun w ↦ ?_)
    change c.1 w = 0
    rw [hc0 w]
    have hcoeff := congrArg (fun p : MvPolynomial V k ↦ p.coeff (indicatorExp w.1.1)) hsyz
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ u : S,
        (c.1 u * MvPolynomial.squarefreeMonomial k u.1.1).coeff (indicatorExp w.1.1) =
          if u = w then MvPolynomial.constantCoeff (c.1 u) else 0 := fun u ↦ by
      have hind : indicatorExp u.1.1 = indicatorExp w.1.1 ↔ u = w :=
        ⟨fun h ↦ Subtype.ext (Subtype.ext (by
          simpa only [support_indicatorExp] using congrArg Finsupp.support h)),
         fun h ↦ h ▸ rfl⟩
      conv_lhs =>
        rw [hc0 u, squarefreeMonomial_eq_monomial_indicatorExp, MvPolynomial.C_apply,
          MvPolynomial.monomial_mul_monomial, zero_add, mul_one, MvPolynomial.coeff_monomial]
      simp only [hind]
    rw [Finset.sum_congr rfl (fun u _ ↦ hterm u), Finset.sum_ite_eq' Finset.univ w,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ w) h)] at hcoeff
    rw [hcoeff, map_zero]

private lemma polyBetti_one_eq_zero_of_subsingleton_hom {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (j : ℤ)
    (hSub : Subsingleton
      ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j)) :
    TauCeti.polyBetti
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) 1 j = 0 := by
  let 𝒜 := TauCeti.mvPolynomialGrade V k
  let K := TauCeti.mvPolynomialResidueObj V k
  let Yj := ((TauCeti.GradedModuleCat.shift 𝒜) ^ j).functor.obj K
  have hProjMod : Module.Projective (MvPolynomial V k)
      (DirectSum S fun _ : S ↦ MvPolynomial V k) := inferInstance
  have hProj : Projective (presShortComplex k S).X₂ :=
    let _ : Module.Projective (MvPolynomial V k) (presShortComplex k S).X₂ := hProjMod
    TauCeti.GradedModuleCat.projective_of_module_projective _
  have hSubHom : Subsingleton ((presShortComplex k S).X₁ ⟶ Yj) :=
    (TauCeti.GradedModuleCat.homShiftPowEquiv 𝒜
      (presShortComplex k S).X₁ K j).toEquiv.subsingleton
  have hSubQuot : Subsingleton (TauCeti.HomCokernel k (presShortComplex k S).f Yj) :=
    (Submodule.mkQ_surjective _).subsingleton
  have hSubExt : Subsingleton (TauCeti.GradedExt.{u}
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k))
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S))
      (TauCeti.mvPolynomialResidueObj V k) 1 j) :=
    (TauCeti.homCokernelEquivExt k (presShortComplex_shortExact k S) Yj).symm.toEquiv.subsingleton
  let _ := hSubExt
  rw [TauCeti.polyBetti_def]
  exact Module.finrank_zero_of_subsingleton

private lemma polyBetti_one_eq_zero_of_le {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ≤ (d : ℤ)) :
    TauCeti.polyBetti
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) 1 j = 0 := by
  classical
  refine polyBetti_one_eq_zero_of_subsingleton_hom k S j ?_
  refine subsingleton_of_forall_eq 0 fun f ↦ TauCeti.GradedModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ ?_
  rw [TauCeti.GradedModuleCat.hom_zero, LinearMap.zero_apply,
    ← DirectSum.sum_support_decompose (presShortComplex k S).X₁.grading.piece x, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p ≤ (d : ℤ)
  · rw [(Submodule.eq_bot_iff _).mp (presKer_piece_eq_bot_of_le k S hp) _
      (DirectSum.decompose (presShortComplex k S).X₁.grading.piece x p).2, map_zero]
  · have him := TauCeti.GradedModuleCat.map_mem f
      (DirectSum.decompose (presShortComplex k S).X₁.grading.piece x p).2
    rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff] at him
    exact (Submodule.eq_bot_iff _).mp
      (TauCeti.mvPolynomialResidueObj_piece_eq_bot V k (by omega : p - j ≠ 0)) _ him

private lemma subsingleton_hom_presFree_of_ne {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ≠ (d : ℤ)) :
    Subsingleton
      ((presShortComplex k S).X₂ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  refine subsingleton_of_forall_eq 0 fun f ↦ TauCeti.GradedModuleCat.free_hom_ext fun u ↦ ?_
  have hmem := TauCeti.GradedModuleCat.map_mem f
    (TauCeti.GradedModuleCat.freeGenerator_mem_free_piece
      (𝒜 := TauCeti.mvPolynomialGrade V k) (d := fun _ : S ↦ (d : ℤ)) u)
  rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff] at hmem
  change f.hom (TauCeti.GradedModuleCat.freeGenerator u) = 0
  exact (Submodule.eq_bot_iff _).mp
    (TauCeti.mvPolynomialResidueObj_piece_eq_bot V k (sub_ne_zero.mpr hj.symm)) _ hmem

private noncomputable def ext1EquivHomPresKer {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ≠ (d : ℤ)) :
    TauCeti.GradedExt.{u}
        (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k))
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S))
        (TauCeti.mvPolynomialResidueObj V k) 1 j ≃ₗ[k]
      ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  let 𝒜 := TauCeti.mvPolynomialGrade V k
  let K := TauCeti.mvPolynomialResidueObj V k
  let Yj := ((TauCeti.GradedModuleCat.shift 𝒜) ^ j).functor.obj K
  have hProjMod : Module.Projective (MvPolynomial V k)
      (DirectSum S fun _ : S ↦ MvPolynomial V k) := inferInstance
  have hProj : Projective (presShortComplex k S).X₂ :=
    let _ : Module.Projective (MvPolynomial V k) (presShortComplex k S).X₂ := hProjMod
    TauCeti.GradedModuleCat.projective_of_module_projective _
  have hSubFreeShift : Subsingleton ((presShortComplex k S).X₂ ⟶ Yj) :=
    let _ := subsingleton_hom_presFree_of_ne k S hj
    (TauCeti.GradedModuleCat.homShiftPowEquiv 𝒜
      (presShortComplex k S).X₂ K j).toEquiv.subsingleton
  have hRangeBot : (Linear.leftComp k Yj (presShortComplex k S).f).range = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨g, rfl⟩
    rw [hSubFreeShift.elim g 0, map_zero]
  let eQuot : TauCeti.HomCokernel k (presShortComplex k S).f Yj ≃ₗ[k]
      ((presShortComplex k S).X₁ ⟶ Yj) :=
    (LinearEquiv.ofBijective ((Linear.leftComp k Yj (presShortComplex k S).f).range.mkQ)
      ⟨(LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, hRangeBot])),
        Submodule.mkQ_surjective _⟩).symm
  exact (TauCeti.homCokernelEquivExt k (presShortComplex_shortExact k S) Yj).symm.trans
    (eQuot.trans (TauCeti.GradedModuleCat.homShiftPowEquiv 𝒜 (presShortComplex k S).X₁ K j))

private lemma moduleFinite_hom_presKer {V : Type u} (k : Type u) [Field k]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (j : ℤ) :
    Module.Finite k
      ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  classical
  let ev : ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) →ₗ[k]
      (S × S → k) :=
    { toFun := fun f e ↦
        TauCeti.mvPolynomialResidueAlgEquiv V k (f.hom (presGenKer k S e.1 e.2))
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  refine Module.Finite.of_injective ev ?_
  intro f g hfg
  apply TauCeti.GradedModuleCat.hom_ext
  rw [← sub_eq_zero]
  refine LinearMap.ker_eq_top.mp (top_unique ?_)
  rw [← span_presGenKer_eq_top k S, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  have he := congrFun hfg e
  dsimp only [ev] at he
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact (TauCeti.mvPolynomialResidueAlgEquiv V k).injective he

private lemma polyBetti_one_eq_zero_iff_subsingleton_of_ne {V : Type u}
    (k : Type u) [Field k] {d : ℕ} (S : Finset {s : Finset V // s.card = d}) {j : ℤ}
    (hj : j ≠ (d : ℤ)) :
    TauCeti.polyBetti
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) 1 j = 0 ↔
      Subsingleton
        ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
  let e := ext1EquivHomPresKer k S hj
  have hfinHom : Module.Finite k
      ((presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) :=
    moduleFinite_hom_presKer k S j
  have hfinExt : Module.Finite k (TauCeti.GradedExt.{u}
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k))
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S))
      (TauCeti.mvPolynomialResidueObj V k) 1 j) :=
    Module.Finite.equiv e.symm
  rw [TauCeti.polyBetti_def, Module.finrank_zero_iff]
  exact e.toEquiv.subsingleton_congr

private lemma exists_ne_zero_hom_presKer_of_two_le {V : Type u} (k : Type u)
    [Field k] {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (hS : 2 ≤ S.card) :
    ∃ (j : ℤ), (d : ℤ) < j ∧
      ∃ ψ : (presShortComplex k S).X₁ ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j,
        ψ ≠ 0 := by
  classical
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  let pairs : Finset (S × S) := Finset.univ.filter fun e : S × S ↦ e.1 ≠ e.2
  have hpairs : pairs.Nonempty := ⟨(⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hab₀ (congrArg Subtype.val h)⟩⟩
  obtain ⟨⟨u, v⟩, huv_mem, huv_le⟩ :=
    Finset.exists_min_image pairs (fun e : S × S ↦ (e.1.1.1 ∪ e.2.1.1).card) hpairs
  have huv_ne : u ≠ v := (Finset.mem_filter.mp huv_mem).2
  have hmin : ∀ a b : S, a ≠ b → (u.1.1 ∪ v.1.1).card ≤ (a.1.1 ∪ b.1.1).card := fun a b hab ↦
    huv_le (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  let j : ℤ := ((u.1.1 ∪ v.1.1).card : ℤ)
  have hdiff_pos : 0 < (u.1.1 \ v.1.1).card := by
    by_contra! h0
    have hsub : u.1.1 ⊆ v.1.1 :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp h0))
    exact huv_ne (Subtype.ext (Subtype.ext
      (Finset.eq_of_subset_of_card_le hsub (by rw [u.1.2, v.1.2]))))
  have hunion_eq : (u.1.1 \ v.1.1) ∪ v.1.1 = u.1.1 ∪ v.1.1 := Finset.sdiff_union_self_eq_union
  have hW_card : (u.1.1 \ v.1.1).card + d = (u.1.1 ∪ v.1.1).card := by
    rw [← hunion_eq, Finset.card_union_of_disjoint disjoint_sdiff_self_left, v.1.2]
  have hdj : (d : ℤ) < j := by simp only [j]; omega
  let toA : (presShortComplex k S).X₁ →ₗ[k] (S → MvPolynomial V k) :=
    ((syzygyMod k S).subtype.restrictScalars k).comp
      ((presKerEquivSyzygyMod k S).toLinearMap.restrictScalars k)
  let α : V →₀ ℕ := indicatorExp (u.1.1 \ v.1.1)
  let φ : (presShortComplex k S).X₁ →ₗ[k] k :=
    ((MvPolynomial.lcoeff k α).comp (LinearMap.proj v)).comp toA
  have hφ_gen : φ (presGenKer k S u v) = 1 := by
    have htoA : toA (presGenKer k S u v) = syzygyGen k S u v := by simp [toA, presGenKer]
    simp only [φ, LinearMap.comp_apply, LinearMap.proj_apply, htoA, syzygyGen_apply,
      huv_ne.symm, ↓reduceIte, sub_zero, MvPolynomial.lcoeff_apply,
      squarefreeMonomial_eq_monomial_indicatorExp]
    rw [MvPolynomial.coeff_monomial, ite_eq_left_iff]
    exact fun hne ↦ absurd rfl hne
  have hkill : ∀ (q : MvPolynomial V k) (x : S), x ≠ v → MvPolynomial.constantCoeff q = 0 →
      (q * MvPolynomial.squarefreeMonomial k (x.1.1 \ v.1.1)).coeff α = 0 := fun q x hxv hq0 ↦ by
    rw [squarefreeMonomial_eq_monomial_indicatorExp, coeff_mul_monomial_one]
    split_ifs with hle
    · have hsub_diff : x.1.1 \ v.1.1 ⊆ u.1.1 \ v.1.1 := by
        simpa only [α, support_indicatorExp] using indicatorExp_le_iff.mp hle
      have hsub_union : x.1.1 ∪ v.1.1 ⊆ u.1.1 ∪ v.1.1 := by
        rw [← Finset.sdiff_union_self_eq_union (s := x.1.1) (t := v.1.1)]
        exact Finset.union_subset
          (hsub_diff.trans (Finset.sdiff_subset.trans Finset.subset_union_left))
          Finset.subset_union_right
      have heq_union : x.1.1 ∪ v.1.1 = u.1.1 ∪ v.1.1 :=
        Finset.eq_of_subset_of_card_le hsub_union (hmin x v hxv)
      have heq_diff : x.1.1 \ v.1.1 = u.1.1 \ v.1.1 := by
        have hdisj₁ : Disjoint (x.1.1 \ v.1.1) v.1.1 := disjoint_sdiff_self_left
        have hdisj₂ : Disjoint (u.1.1 \ v.1.1) v.1.1 := disjoint_sdiff_self_left
        rw [← Finset.union_sdiff_cancel_right hdisj₁, Finset.sdiff_union_self_eq_union, heq_union,
          ← Finset.sdiff_union_self_eq_union (s := u.1.1) (t := v.1.1),
          Finset.union_sdiff_cancel_right hdisj₂]
      have hsub0 : α - indicatorExp (x.1.1 \ v.1.1) = 0 := by simp [α, heq_diff]
      rw [hsub0, ← MvPolynomial.constantCoeff_eq, hq0]
    · rfl
  have hφ_ideal : ∀ (a : MvPolynomial V k) (x : (presShortComplex k S).X₁),
      a ∈ TauCeti.idealOfVars V k → φ (a • x) = 0 := fun a x ha ↦ by
    have ha0 : MvPolynomial.constantCoeff a = 0 := by
      change a ∈ MvPolynomial.idealOfVars V k at ha
      rw [← MvPolynomial.ker_constantCoeff] at ha
      exact RingHom.mem_ker.mp ha
    have hx_span : toA x ∈
        Submodule.span (MvPolynomial V k) (Set.range fun e : S × S ↦ syzygyGen k S e.1 e.2) := by
      rw [← syzygyMod_eq_span_syzygyGen]
      exact (presKerEquivSyzygyMod k S x).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
    obtain ⟨r, hr⟩ := hx_span
    have hax : toA (a • x) = ∑ e : S × S, (a * r e) • syzygyGen k S e.1 e.2 := by
      change ((presKerEquivSyzygyMod k S (a • x)) : S → MvPolynomial V k) = _
      rw [map_smul, SetLike.val_smul]
      change a • toA x = _
      rw [← hr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by rw [smul_smul]
    simp only [φ, LinearMap.comp_apply, LinearMap.proj_apply, hax, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rcases eq_or_ne e.1 e.2 with heq | hne
    · simp [heq]
    · have hq0 : MvPolynomial.constantCoeff (a * r e) = 0 := by rw [map_mul, ha0, zero_mul]
      rw [syzygyGen_apply]
      rcases eq_or_ne v e.2 with rfl | hv2
      · simp only [↓reduceIte, hne.symm, sub_zero]
        exact hkill (a * r e) e.1 hne hq0
      · rcases eq_or_ne v e.1 with rfl | hv1
        · simp only [hv2, ↓reduceIte, zero_sub, mul_neg, MvPolynomial.coeff_neg]
          rw [hkill (a * r e) e.2 hne.symm hq0, neg_zero]
        · simp [hv2, hv1]
  have hφ_smul : ∀ (a : MvPolynomial V k) (x : (presShortComplex k S).X₁),
      φ (a • x) = MvPolynomial.constantCoeff a * φ x := fun a x ↦ by
    have hsub : a - MvPolynomial.C (MvPolynomial.constantCoeff a) ∈ TauCeti.idealOfVars V k := by
      change a - MvPolynomial.C (MvPolynomial.constantCoeff a) ∈ MvPolynomial.idealOfVars V k
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, map_sub,
        MvPolynomial.constantCoeff_C, sub_self]
    have h0 := hφ_ideal (a - MvPolynomial.C (MvPolynomial.constantCoeff a)) x hsub
    rw [sub_smul, map_sub, sub_eq_zero] at h0
    rw [h0, ← MvPolynomial.algebraMap_eq,
      algebraMap_smul (MvPolynomial V k) (MvPolynomial.constantCoeff a) x, map_smul, smul_eq_mul]
  have hφ_piece : ∀ {p : ℤ}, p ≠ j → ∀ x ∈ (presShortComplex k S).X₁.grading.piece p,
      φ x = 0 := fun {p} hpj x hx ↦ by
    have hx_piece : x.1 v ∈ TauCeti.mvPolynomialGrade V k (p - (d : ℤ)) :=
      (mem_presKer_piece_iff k S).mp hx v
    have htoA : toA x v = x.1 v := rfl
    simp only [φ, LinearMap.comp_apply, LinearMap.proj_apply, htoA, MvPolynomial.lcoeff_apply]
    rcases lt_or_ge (p - (d : ℤ)) 0 with hneg | hnonneg
    · rw [TauCeti.mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at hx_piece
      simp [hx_piece]
    · lift p - (d : ℤ) to ℕ using hnonneg with m hm
      rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hx_piece
      have hmne : α.degree ≠ m := by
        intro heq
        apply hpj
        dsimp only [α] at heq
        rw [degree_indicatorExp] at heq
        dsimp only [j]
        omega
      exact hx_piece.coeff_eq_zero hmne
  let K := TauCeti.mvPolynomialResidueObj V k
  let f₀ : (presShortComplex k S).X₁ →ₗ[MvPolynomial V k] K :=
    { toFun := fun x ↦ (TauCeti.mvPolynomialResidueAlgEquiv V k).symm (φ x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        have hy : (TauCeti.mvPolynomialResidueAlgEquiv V k).symm (φ x) =
            Ideal.Quotient.mk (TauCeti.idealOfVars V k) (MvPolynomial.C (φ x)) :=
          (TauCeti.mvPolynomialResidueAlgEquiv V k).injective (by
            rw [AlgEquiv.apply_symm_apply, TauCeti.mvPolynomialResidueAlgEquiv_mk,
              MvPolynomial.constantCoeff_C])
        apply (TauCeti.mvPolynomialResidueAlgEquiv V k).injective
        rw [AlgEquiv.apply_symm_apply, hy]
        change φ (a • x) = TauCeti.mvPolynomialResidueAlgEquiv V k
          (Ideal.Quotient.mk (TauCeti.idealOfVars V k) (a * MvPolynomial.C (φ x)))
        rw [TauCeti.mvPolynomialResidueAlgEquiv_mk, map_mul, MvPolynomial.constantCoeff_C,
          hφ_smul] }
  let ψ : (presShortComplex k S).X₁ ⟶ K.shiftObj j :=
    TauCeti.GradedModuleCat.ofHom (M := (presShortComplex k S).X₁) (N := K.shiftObj j) f₀ <|
      TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero, TauCeti.GradedModuleCat.mem_shiftObj_piece_iff]
        by_cases hpj : p = j
        · subst hpj
          rw [sub_self, TauCeti.mem_quotientIdealGrading_piece_iff]
          refine ⟨MvPolynomial.C (φ x), ?_, ?_⟩
          · rw [← Nat.cast_zero, TauCeti.mvPolynomialGrade_natCast,
              MvPolynomial.mem_homogeneousSubmodule]
            exact MvPolynomial.isHomogeneous_C V (φ x)
          · apply (TauCeti.mvPolynomialResidueAlgEquiv V k).injective
            rw [TauCeti.mvPolynomialResidueAlgEquiv_mk, MvPolynomial.constantCoeff_C]
            change _ = TauCeti.mvPolynomialResidueAlgEquiv V k
              ((TauCeti.mvPolynomialResidueAlgEquiv V k).symm (φ x))
            rw [AlgEquiv.apply_symm_apply]
        · have hf0 : f₀ x = 0 := by simp [f₀, hφ_piece hpj x hx]
          rw [hf0]
          exact Submodule.zero_mem _
  refine ⟨j, hdj, ψ, fun h0 ↦ (one_ne_zero : (1 : k) ≠ 0) ?_⟩
  have h0' := LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom h0)
    (presGenKer k S u v)
  simp only [ψ, f₀, LinearMap.coe_mk, AddHom.coe_mk, TauCeti.GradedModuleCat.hom_zero,
    LinearMap.zero_apply] at h0'
  rw [← hφ_gen]
  exact (map_eq_zero_iff _ (TauCeti.mvPolynomialResidueAlgEquiv V k).symm.injective).mp h0'

/-- Every minimal first-syzygy degree of `squarefreeMonomialIdeal k S` exceeds `d`:
`syzOneDegrees k S ⊆ Set.Ioi (d : ℤ)`. -/
theorem syzOneDegrees_subset_Ioi {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) {j : ℤ} (hj : j ∈ syzOneDegrees k S) :
    (d : ℤ) < j := by
  by_contra! hle
  exact (mem_syzOneDegrees_iff k S j).mp hj (polyBetti_one_eq_zero_of_le k S hle)

/-- `squarefreeMonomialIdeal k S` is linearly presented of degree `d` iff every degree in
`syzOneDegrees k S` equals `(d : ℤ) + 1`. -/
theorem isLinearlyPresented_iff_syzOneDegrees_subset_singleton {V : Type u} (k : Type u)
    [Field k] {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ↔
      ∀ j ∈ syzOneDegrees k S, j = (d : ℤ) + 1 := by
  let B : Set (V →₀ ℕ) :=
    (fun s : {s : Finset V // s.card = d} ↦ indicatorExp s.1) ''
      (S : Set {s : Finset V // s.card = d})
  have hdeg : ∀ β ∈ B, β.degree = d := by
    rintro _ ⟨s, _, rfl⟩
    rw [degree_indicatorExp, s.2]
  rw [MvPolynomial.isLinearlyPresented_of_span_same_degree_iff hdeg
    (span_indicatorExp_eq_squarefreeMonomialIdeal k S)]
  constructor
  · intro h j hj
    by_contra hne
    exact (mem_syzOneDegrees_iff k S j).mp hj (h j hne)
  · intro h j hne
    by_contra hj0
    exact hne (h j ((mem_syzOneDegrees_iff k S j).mpr hj0))

/-- When `S.card ≤ 1`, the ideal `squarefreeMonomialIdeal k S` is zero or principal, so its set of
minimal first-syzygy degrees `syzOneDegrees k S` is empty. -/
theorem syzOneDegrees_eq_empty_of_card_le_one {V : Type u} (k : Type u) [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (hS : S.card ≤ 1) : syzOneDegrees k S = ∅ := by
  classical
  have hsubS : Subsingleton S :=
    ⟨fun a b ↦ Subtype.ext (Finset.card_le_one.mp hS a.1 a.2 b.1 b.2)⟩
  have hsyzBot : ∀ c ∈ syzygyMod k S, c = 0 := fun c hc ↦ by
    funext w
    have huniv : (Finset.univ : Finset S) = {w} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ w, fun u _ ↦ Subsingleton.elim u w⟩
    have hsum : ∑ u : S, c u * MvPolynomial.squarefreeMonomial k u.1.1 = 0 :=
      (mem_syzygyMod_iff k).mp hc
    rw [huniv, Finset.sum_singleton] at hsum
    have hmon0 : MvPolynomial.squarefreeMonomial k w.1.1 ≠ 0 := by
      rw [squarefreeMonomial_eq_monomial_indicatorExp]
      exact fun h ↦ one_ne_zero (MvPolynomial.monomial_eq_zero.mp h)
    exact (mul_eq_zero.mp hsum).resolve_right hmon0
  have hsubX1 : Subsingleton (presShortComplex k S).X₁ := ⟨fun x y ↦ by
    apply (presKerEquivSyzygyMod k S).injective
    apply Subtype.ext
    rw [hsyzBot _ (presKerEquivSyzygyMod k S x).2, hsyzBot _ (presKerEquivSyzygyMod k S y).2]⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ (mem_syzOneDegrees_iff k S j).mp hj ?_
  refine polyBetti_one_eq_zero_of_subsingleton_hom k S j ?_
  exact subsingleton_of_forall_eq 0 fun f ↦ TauCeti.GradedModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, TauCeti.GradedModuleCat.hom_zero, LinearMap.zero_apply]

/-- When `S.card ≤ 1`, `squarefreeMonomialIdeal k S` is linearly presented of degree `d`. -/
theorem isLinearlyPresented_of_card_le_one {V : Type u} (k : Type u) [Field k]
    {d : ℕ} {S : Finset {s : Finset V // s.card = d}} (hS : S.card ≤ 1) :
    MvPolynomial.IsLinearlyPresented
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d := by
  classical
  rw [thm_reducible S]
  intro e he
  have hsubS : Subsingleton S :=
    ⟨fun a b ↦ Subtype.ext (Finset.card_le_one.mp hS a.1 a.2 b.1 b.2)⟩
  have heq : e.1 = e.2 := Subsingleton.elim e.1 e.2
  simp [heq] at he

/-- For any family with `S.card ≤ 1`, `squarefreeMonomialIdeal k S` is linearly presented while
the Macaulay2 check `syzOneDegrees k S = {(d : ℤ) + 1}` (and `IsGreatest`) fails. -/
theorem not_m2_isLinear_of_card_le_one {V : Type u} (k : Type u) [Field k]
    {d : ℕ} {S : Finset {s : Finset V // s.card = d}} (hS : S.card ≤ 1) :
    MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ∧
      syzOneDegrees k S ≠ {(d : ℤ) + 1} ∧
      ¬ ∃ m : ℤ, IsGreatest (syzOneDegrees k S) m ∧ m = (d : ℤ) + 1 := by
  have hempty := syzOneDegrees_eq_empty_of_card_le_one k hS
  refine ⟨isLinearlyPresented_of_card_le_one k hS, ?_, ?_⟩
  · rw [hempty]
    exact Ne.symm (Set.singleton_ne_empty ((d : ℤ) + 1))
  · rintro ⟨m, hm, _⟩
    rw [hempty] at hm
    exact hm.1

/-- Explicit Counterexample for the Macaulay2 `isLinear` test (`lst:m2`): the principal
ideal generated by `X 0 * X 1` in `MvPolynomial (Fin 2) ℚ` (`S.Nonempty`, `S.card = 1`) is
linearly presented of degree `2`, yet `syzOneDegrees ℚ S = ∅ ≠ {3}` and no `IsGreatest` witness
equals `3`. -/
theorem m2_isLinear_counterexample :
    let S : Finset {s : Finset (Fin 2) // s.card = 2} := {⟨{0, 1}, by decide⟩}
    S.Nonempty ∧ S.card = 1 ∧
      MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj (Fin 2) ℚ (MvPolynomial.squarefreeMonomialIdeal ℚ S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal ℚ S)) 2 ∧
      syzOneDegrees ℚ S = ∅ ∧
      syzOneDegrees ℚ S ≠ {(2 : ℤ) + 1} ∧
      ¬ ∃ m : ℤ, IsGreatest (syzOneDegrees ℚ S) m ∧ m = (2 : ℤ) + 1 := by
  intro S
  have hcard : S.card = 1 := Finset.card_singleton _
  have hne : S.Nonempty := ⟨⟨{0, 1}, by decide⟩, Finset.mem_singleton_self _⟩
  obtain ⟨hlin, hne_sing, hno_max⟩ := not_m2_isLinear_of_card_le_one ℚ (le_of_eq hcard)
  exact ⟨hne, hcard, hlin, syzOneDegrees_eq_empty_of_card_le_one ℚ (le_of_eq hcard),
    hne_sing, hno_max⟩

/-- When `S` has at least two generators (`2 ≤ S.card`), `syzOneDegrees k S` is nonempty. -/
theorem syzOneDegrees_nonempty_of_two_le_card {V : Type u} (k : Type u) [Field k]
    {d : ℕ} {S : Finset {s : Finset V // s.card = d}} (hS : 2 ≤ S.card) :
    (syzOneDegrees k S).Nonempty := by
  obtain ⟨j, hdj, ψ, hψ⟩ := exists_ne_zero_hom_presKer_of_two_le k S hS
  refine ⟨j, (mem_syzOneDegrees_iff k S j).mpr fun h0 ↦ ?_⟩
  have hSub := (polyBetti_one_eq_zero_iff_subsingleton_of_ne k S (ne_of_gt hdj)).mp h0
  exact hψ (hSub.elim ψ 0)

/-- Since every minimal first-syzygy degree exceeds `d`, `syzOneDegrees k S = {(d : ℤ) + 1}`
is equivalent to `(d : ℤ) + 1` being the greatest element of `syzOneDegrees k S`. -/
theorem syzOneDegrees_eq_singleton_iff_isGreatest {V : Type u} (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    syzOneDegrees k S = {(d : ℤ) + 1} ↔ IsGreatest (syzOneDegrees k S) ((d : ℤ) + 1) := by
  constructor
  · intro h
    rw [h]
    exact isGreatest_singleton
  · rintro ⟨hmem, hub⟩
    ext j
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ hmem⟩
    have hgt : (d : ℤ) < j := syzOneDegrees_subset_Ioi k S hj
    have hle : j ≤ (d : ℤ) + 1 := hub hj
    omega

/-- When `2 ≤ S.card`, `squarefreeMonomialIdeal k S` is linearly presented of degree `d` iff
`syzOneDegrees k S = {(d : ℤ) + 1}`. -/
theorem m2_isLinear_iff {V : Type u} (k : Type u) [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (hS : 2 ≤ S.card) :
    MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ↔
      syzOneDegrees k S = {(d : ℤ) + 1} := by
  rw [isLinearlyPresented_iff_syzOneDegrees_subset_singleton]
  constructor
  · intro h
    obtain ⟨j₀, hj₀⟩ := syzOneDegrees_nonempty_of_two_le_card k hS
    have hj₀_eq : j₀ = (d : ℤ) + 1 := h j₀ hj₀
    ext j
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hj ↦ h j hj, fun hj ↦ hj ▸ hj₀_eq ▸ hj₀⟩
  · intro h j hj
    rw [h, Set.mem_singleton_iff] at hj
    exact hj

/-- When `2 ≤ S.card`, `squarefreeMonomialIdeal k S` is linearly presented of degree `d` iff
`IsGreatest (syzOneDegrees k S) ((d : ℤ) + 1)` (the Macaulay2 `max degrees` criterion). -/
theorem m2_isLinear_iff_isGreatest {V : Type u} (k : Type u) [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (hS : 2 ≤ S.card) :
    MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ↔
      IsGreatest (syzOneDegrees k S) ((d : ℤ) + 1) :=
  (m2_isLinear_iff k hS).trans (syzOneDegrees_eq_singleton_iff_isGreatest k S)

end SyzygyDegrees

/-! ### 3. Single-Variable Lifting (`I ↦ x_{n+1} I`) -/

section SingleVariableLifting

section Combinatorics

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Lift a `d`-element subset `s ⊆ V` to the `(d + 1)`-element subset
`insert none (s.image Option.some) ⊆ Option V`. -/
def liftOptionSubset (s : {s : Finset V // s.card = d}) :
    {t : Finset (Option V) // t.card = d + 1} :=
  ⟨insert none (s.1.image Option.some), by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective V), s.2]⟩

/-- Definitional formula for `liftOptionSubset`. -/
theorem liftOptionSubset_def (s : {s : Finset V // s.card = d}) :
    liftOptionSubset s = ⟨insert none (s.1.image Option.some), by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective V), s.2]⟩ := (rfl)

/-- Underlying finset of `liftOptionSubset s`. -/
@[simp, grind =]
theorem liftOptionSubset_apply_val (s : {s : Finset V // s.card = d}) :
    (liftOptionSubset s).1 = insert none (s.1.image Option.some) := (rfl)

/-- `none` belongs to every lifted subset `liftOptionSubset s`. -/
theorem mem_liftOptionSubset_none (s : {s : Finset V // s.card = d}) :
    (none : Option V) ∈ (liftOptionSubset s).1 :=
  Finset.mem_insert_self none _

/-- Membership of `some v` in `liftOptionSubset s`. -/
theorem mem_liftOptionSubset_some (s : {s : Finset V // s.card = d}) (v : V) :
    some v ∈ (liftOptionSubset s).1 ↔ v ∈ s.1 := by
  simp [liftOptionSubset_apply_val]

/-- `liftOptionSubset` is injective. -/
theorem liftOptionSubset_injective :
    Function.Injective (liftOptionSubset (V := V) (d := d)) := fun s₁ s₂ h ↦ by
  refine Subtype.ext (Finset.ext fun v ↦ ?_)
  have hv := congrArg (fun t : {t : Finset (Option V) // t.card = d + 1} ↦ some v ∈ t.1) h
  simpa only [mem_liftOptionSubset_some, eq_iff_iff] using hv

/-- Injectivity equivalence for `liftOptionSubset`. -/
@[simp]
theorem liftOptionSubset_inj (s₁ s₂ : {s : Finset V // s.card = d}) :
    liftOptionSubset s₁ = liftOptionSubset s₂ ↔ s₁ = s₂ :=
  liftOptionSubset_injective.eq_iff

/-- Lift a family `S` of `d`-element subsets of `V` to `(d + 1)`-element subsets of `Option V`
via `s ↦ insert none (s.image Option.some)`. -/
def liftOptionFamily (S : Finset {s : Finset V // s.card = d}) :
    Finset {t : Finset (Option V) // t.card = d + 1} :=
  S.image liftOptionSubset

/-- Definitional formula for `liftOptionFamily`. -/
theorem liftOptionFamily_def (S : Finset {s : Finset V // s.card = d}) :
    liftOptionFamily S = S.image liftOptionSubset := (rfl)

/-- Membership characterization for `liftOptionFamily`. -/
@[simp, grind =]
theorem mem_liftOptionFamily_iff (S : Finset {s : Finset V // s.card = d})
    (t : {t : Finset (Option V) // t.card = d + 1}) :
    t ∈ liftOptionFamily S ↔ ∃ s ∈ S, liftOptionSubset s = t := by
  simp [liftOptionFamily_def]

/-- `liftOptionSubset s` belongs to `liftOptionFamily S` iff `s ∈ S`. -/
theorem liftOptionSubset_mem_liftOptionFamily_iff (S : Finset {s : Finset V // s.card = d})
    (s : {s : Finset V // s.card = d}) :
    liftOptionSubset s ∈ liftOptionFamily S ↔ s ∈ S := by
  simp [mem_liftOptionFamily_iff]

/-- `liftOptionFamily S` is nonempty iff `S` is nonempty. -/
@[simp]
theorem liftOptionFamily_nonempty_iff (S : Finset {s : Finset V // s.card = d}) :
    (liftOptionFamily S).Nonempty ↔ S.Nonempty :=
  Finset.image_nonempty

/-- `liftOptionFamily` preserves the number of generators. -/
@[simp]
theorem card_liftOptionFamily (S : Finset {s : Finset V // s.card = d}) :
    (liftOptionFamily S).card = S.card :=
  Finset.card_image_of_injective S liftOptionSubset_injective

private lemma liftOptionSubset_inter (s₁ s₂ : {s : Finset V // s.card = d}) :
    (liftOptionSubset s₁).1 ∩ (liftOptionSubset s₂).1 =
      insert none ((s₁.1 ∩ s₂.1).image Option.some) := by
  ext o
  cases o <;> simp

private lemma liftOptionSubset_sdiff (s₁ s₂ : {s : Finset V // s.card = d}) :
    (liftOptionSubset s₁).1 \ (liftOptionSubset s₂).1 = (s₁.1 \ s₂.1).image Option.some := by
  ext o
  cases o <;> simp

/-- Canonical graph isomorphism `SimpleGraph.generatorGraph S ≃g SimpleGraph.generatorGraph
(liftOptionFamily S)`. -/
noncomputable def liftOptionGraphIso (S : Finset {s : Finset V // s.card = d}) :
    SimpleGraph.generatorGraph S ≃g SimpleGraph.generatorGraph (liftOptionFamily S) where
  toEquiv := Equiv.ofBijective
    (fun u ↦ ⟨liftOptionSubset u.1, (liftOptionSubset_mem_liftOptionFamily_iff S u.1).mpr u.2⟩)
    ⟨fun u₁ u₂ h ↦ Subtype.ext (liftOptionSubset_injective (congrArg Subtype.val h)),
     fun v ↦ by
      obtain ⟨s, hs, hst⟩ := (mem_liftOptionFamily_iff S v.1).mp v.2
      exact ⟨⟨s, hs⟩, Subtype.ext hst⟩⟩
  map_rel_iff' {u v} := by
    rw [SimpleGraph.generatorGraph_adj, SimpleGraph.generatorGraph_adj]
    change ((liftOptionSubset u.1).1 ∩ (liftOptionSubset v.1).1).card + 1 = d + 1 ↔
      (u.1.1 ∩ v.1.1).card + 1 = d
    rw [liftOptionSubset_inter, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective V)]
    omega

/-- Underlying finset of `liftOptionGraphIso S u`. -/
@[simp, grind =]
theorem liftOptionGraphIso_apply_val (S : Finset {s : Finset V // s.card = d}) (u : S) :
    (liftOptionGraphIso S u).1 = liftOptionSubset u.1 := (rfl)

/-- Inverse evaluation on a lifted vertex in `liftOptionFamily S`. -/
@[simp]
theorem liftOptionGraphIso_symm_apply_lift (S : Finset {s : Finset V // s.card = d})
    {s : {s : Finset V // s.card = d}} (hs : s ∈ S) :
    (liftOptionGraphIso S).symm
        ⟨liftOptionSubset s, (liftOptionSubset_mem_liftOptionFamily_iff S s).mpr hs⟩ =
      ⟨s, hs⟩ :=
  (liftOptionGraphIso S).symm_apply_apply ⟨s, hs⟩

/-- Single-variable lifting preserves generator-graph diameter. -/
theorem diam_liftOptionFamily (S : Finset {s : Finset V // s.card = d}) :
    (SimpleGraph.generatorGraph (liftOptionFamily S)).diam =
      (SimpleGraph.generatorGraph S).diam := by
  classical
  let e := liftOptionGraphIso S
  have hed : (SimpleGraph.generatorGraph (liftOptionFamily S)).ediam =
      (SimpleGraph.generatorGraph S).ediam := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
      have hle := @SimpleGraph.edist_le_ediam _ (SimpleGraph.generatorGraph S)
        (e.symm x) (e.symm y)
      rwa [e.symm.edist_eq] at hle
    · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      have hle := @SimpleGraph.edist_le_ediam _ (SimpleGraph.generatorGraph (liftOptionFamily S))
        (e u) (e v)
      rwa [e.edist_eq] at hle
  simp only [SimpleGraph.diam, hed]

end Combinatorics

section AlgebraAndHeuristics

private lemma squarefreeMonomial_liftOptionSubset (R : Type*) [CommSemiring R] {V : Type*}
    [DecidableEq V] {d : ℕ} (s : {s : Finset V // s.card = d}) :
    MvPolynomial.squarefreeMonomial R (liftOptionSubset s).1 =
      MvPolynomial.X (none : Option V) *
        MvPolynomial.rename Option.some (MvPolynomial.squarefreeMonomial R s.1) := by
  rw [liftOptionSubset_apply_val, MvPolynomial.squarefreeMonomial_def,
    Finset.prod_insert (by simp),
    Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective V h),
    MvPolynomial.squarefreeMonomial_def, map_prod]
  simp [MvPolynomial.rename_X]

/-- Algebraically, `squarefreeMonomialIdeal R (liftOptionFamily S)` equals
`x_{none} · rename I`. -/
theorem squarefreeMonomialIdeal_liftOptionFamily (R : Type*) [CommSemiring R] {V : Type*}
    [DecidableEq V] {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    MvPolynomial.squarefreeMonomialIdeal R (liftOptionFamily S) =
      Ideal.span {MvPolynomial.X (none : Option V)} *
        Ideal.map (MvPolynomial.rename Option.some).toRingHom
          (MvPolynomial.squarefreeMonomialIdeal R S) := by
  rw [MvPolynomial.squarefreeMonomialIdeal_def, MvPolynomial.squarefreeMonomialIdeal_def,
    Ideal.map_span, Ideal.span_mul_span]
  congr 1
  ext p
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_image, Finset.mem_coe,
    mem_liftOptionFamily_iff]
  constructor
  · rintro ⟨t, ⟨u, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    refine ⟨MvPolynomial.X none, rfl,
      MvPolynomial.rename Option.some (MvPolynomial.squarefreeMonomial R s.1),
      ⟨MvPolynomial.squarefreeMonomial R s.1, ⟨s.1, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    exact (squarefreeMonomial_liftOptionSubset R s).symm
  · rintro ⟨_, rfl, _, ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(liftOptionSubset s).1, ⟨liftOptionSubset s, ⟨s, hs, rfl⟩, rfl⟩, ?_⟩
    exact squarefreeMonomial_liftOptionSubset R s

private lemma liftOptionSubset_subset_union_iff {V : Type*} [DecidableEq V] {d : ℕ}
    (x u v : {s : Finset V // s.card = d}) :
    (liftOptionSubset x).1 ⊆ (liftOptionSubset u).1 ∪ (liftOptionSubset v).1 ↔
      x.1 ⊆ u.1 ∪ v.1 := by
  constructor
  · intro h a ha
    have hmem := h ((mem_liftOptionSubset_some x a).mpr ha)
    rcases Finset.mem_union.mp hmem with hu | hv
    · exact Finset.mem_union_left _ ((mem_liftOptionSubset_some u a).mp hu)
    · exact Finset.mem_union_right _ ((mem_liftOptionSubset_some v a).mp hv)
  · intro h o ho
    cases o with
    | none => exact Finset.mem_union_left _ (mem_liftOptionSubset_none u)
    | some a =>
      rcases Finset.mem_union.mp (h ((mem_liftOptionSubset_some x a).mp ho)) with hu | hv
      · exact Finset.mem_union_left _ ((mem_liftOptionSubset_some u a).mpr hu)
      · exact Finset.mem_union_right _ ((mem_liftOptionSubset_some v a).mpr hv)

/-- Single-variable lifting preserves and reflects edge reducibility over any commutative ring. -/
theorem isReducibleEdge_liftOptionFamily_iff (R : Type*) [CommRing R] {V : Type*} [DecidableEq V]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    IsReducibleEdge R (liftOptionFamily S)
        (liftOptionGraphIso S u) (liftOptionGraphIso S v) ↔
      IsReducibleEdge R S u v := by
  rcases subsingleton_or_nontrivial R with _ | _
  · refine iff_of_true ?_ ?_
    · rw [isReducibleEdge_def, Subsingleton.elim (syzygyGen R _ _ _) 0]
      exact Submodule.zero_mem _
    · rw [isReducibleEdge_def, Subsingleton.elim (syzygyGen R _ _ _) 0]
      exact Submodule.zero_mem _
  · rw [isReducibleEdge_iff_walk_in_union, isReducibleEdge_iff_walk_in_union]
    let e := liftOptionGraphIso S
    constructor
    · rintro ⟨w', hw'⟩
      refine ⟨(w'.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
        fun x hx ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy_sub := hw' y hy
      have hy_eq : e (e.symm y) = y := e.apply_symm_apply y
      rw [← hy_eq] at hy_sub
      exact (liftOptionSubset_subset_union_iff (e.symm y).1 u.1 v.1).mp hy_sub
    · rintro ⟨w, hw⟩
      refine ⟨w.map e.toHom, fun y hy ↦ ?_⟩
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (liftOptionSubset_subset_union_iff x.1 u.1 v.1).mpr (hw x hx)

/-- Single-variable lifting preserves the irreducible-edge heuristic `irredHeuristic R S`. -/
theorem irredHeuristic_liftOptionFamily (R : Type*) [CommRing R] {V : Type*} [DecidableEq V]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) :
    irredHeuristic R (liftOptionFamily S) = irredHeuristic R S := by
  rw [irredHeuristic_def, irredHeuristic_def]
  symm
  let e := liftOptionGraphIso S
  let f : S × S → liftOptionFamily S × liftOptionFamily S := fun p ↦ (e p.1, e p.2)
  have hf_bij : Set.BijOn f
      {p : S × S | 1 < (p.1.1.1 \ p.2.1.1).card ∧ ¬ IsReducibleEdge R S p.1 p.2}
      {q : liftOptionFamily S × liftOptionFamily S |
        1 < (q.1.1.1 \ q.2.1.1).card ∧ ¬ IsReducibleEdge R (liftOptionFamily S) q.1 q.2} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v⟩ ⟨hgt, hirr⟩
      refine ⟨?_, ?_⟩
      · simpa only [f, e, liftOptionGraphIso_apply_val, liftOptionSubset_sdiff,
          Finset.card_image_of_injective _ (Option.some_injective V)] using hgt
      · simpa only [f, e, isReducibleEdge_liftOptionFamily_iff] using hirr
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
    · rintro ⟨u', v'⟩ ⟨hgt', hirr'⟩
      refine ⟨(e.symm u', e.symm v'), ⟨?_, ?_⟩, Prod.ext (e.apply_symm_apply u')
        (e.apply_symm_apply v')⟩
      · have hcard : ((e.symm u').1.1 \ (e.symm v').1.1).card = (u'.1.1 \ v'.1.1).card := by
          have h1 : e (e.symm u') = u' := e.apply_symm_apply u'
          have h2 : e (e.symm v') = v' := e.apply_symm_apply v'
          conv_rhs => rw [← h1, ← h2]
          simp only [liftOptionGraphIso_apply_val, liftOptionSubset_sdiff,
            Finset.card_image_of_injective _ (Option.some_injective V), e]
        dsimp only at hgt' ⊢
        omega
      · intro hred
        apply hirr'
        have h1 : e (e.symm u') = u' := e.apply_symm_apply u'
        have h2 : e (e.symm v') = v' := e.apply_symm_apply v'
        dsimp only
        rw [← h1, ← h2]
        exact (isReducibleEdge_liftOptionFamily_iff R S (e.symm u') (e.symm v')).mpr hred
  exact Set.ncard_congr (fun p _ ↦ f p) (fun _ hp ↦ (hf_bij.1 hp))
    (fun x y hx hy h ↦ hf_bij.2.1 hx hy h)
    (fun q hq ↦ let ⟨p, hp, hpq⟩ := hf_bij.2.2 hq; ⟨p, hp, hpq⟩)

universe u

/-- Single-variable lifting preserves and reflects linear presentation. -/
theorem isLinearlyPresented_liftOptionFamily_iff {V k : Type u} [DecidableEq V] [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj (Option V) k
          (MvPolynomial.squarefreeMonomialIdeal k (liftOptionFamily S))
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k (liftOptionFamily S)))
        (d + 1 : ℕ) ↔
      MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d := by
  rw [← irredHeuristic_eq_zero_iff_isLinearlyPresented,
    ← irredHeuristic_eq_zero_iff_isLinearlyPresented, irredHeuristic_liftOptionFamily]

/-- Lifting a non-Hirsch ideal by one variable yields a linearly presented ideal of degree `d + 1`
(with unchanged diameter). -/
theorem isLinearlyPresented_liftOptionFamily_of_isNonHirsch {V k : Type u} [DecidableEq V]
    [Field k] {d : ℕ} {S : Finset {s : Finset V // s.card = d}} (h : IsNonHirsch k S) :
    MvPolynomial.IsLinearlyPresented
      (TauCeti.ofIdealObj (Option V) k
        (MvPolynomial.squarefreeMonomialIdeal k (liftOptionFamily S))
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k (liftOptionFamily S)))
      (d + 1 : ℕ) :=
  (isLinearlyPresented_liftOptionFamily_iff S).mpr h.isLinearlyPresented

/-- If `irredHeuristic k S = 0` and `d < (SimpleGraph.generatorGraph S).diam`, then `S` defines a
non-Hirsch ideal over `k`. -/
theorem isNonHirsch_of_irredHeuristic_eq_zero {V k : Type u} [DecidableEq V] [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h0 : irredHeuristic k S = 0)
    (hdiam : d < (SimpleGraph.generatorGraph S).diam) : IsNonHirsch k S :=
  (isNonHirsch_iff k S).mpr ⟨(irredHeuristic_eq_zero_iff_isLinearlyPresented S).mp h0, hdiam⟩

end AlgebraAndHeuristics

end SingleVariableLifting

/-! ### 4. Polarization Reduction to Squarefree Monomial Ideals -/

section PolarizationReduction

section MonomialCombinatorics

/-- When a monomial ideal `I` is generated in single degree `d` and bounded coordinatewise by `b`,
the minimal monomial exponents of `polarizeIdeal R b I` are the polarizations of the minimal
monomial exponents of `I`. -/
theorem minimalMonomialExponents_polarizeIdeal_of_isGeneratedInSingleDegree
    {V R : Type*} [CommSemiring R] [Nontrivial R] {d : ℕ} (b : V → ℕ)
    {I : Ideal (MvPolynomial V R)} (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    MvPolynomial.minimalMonomialExponents (MvPolynomial.polarizeIdeal R b I) =
      MvPolynomial.polarizeExponent b '' MvPolynomial.minimalMonomialExponents I := by
  have hspan : MvPolynomial.polarizeIdeal R b I =
      Ideal.span ((fun γ : MvPolynomial.PolarVar b →₀ ℕ ↦ MvPolynomial.monomial γ (1 : R)) ''
        (MvPolynomial.polarizeExponent b '' MvPolynomial.minimalMonomialExponents I)) := by
    conv_lhs => rw [hdeg.1.eq_span_minimalMonomialExponents]
    rw [MvPolynomial.polarizeIdeal_span_monomial, Set.image_image]
  refine MvPolynomial.minimalMonomialExponents_eq_of_span_same_degree (d := d) hspan ?_
  rintro _ ⟨α, hα, rfl⟩
  rw [MvPolynomial.degree_polarizeExponent (hb α hα), hdeg.2 α hα]

/-- Polarization of a monomial ideal generated in single degree `d` (within the bound `b`) is
generated in single degree `d`. -/
theorem isGeneratedInSingleDegree_polarizeIdeal {V R : Type*} [CommSemiring R] [Nontrivial R]
    {d : ℕ} (b : V → ℕ) {I : Ideal (MvPolynomial V R)}
    (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    MvPolynomial.IsGeneratedInSingleDegree (MvPolynomial.polarizeIdeal R b I) d := by
  refine ⟨MvPolynomial.isMonomialIdeal_polarizeIdeal R b I, fun γ hγ ↦ ?_⟩
  rw [minimalMonomialExponents_polarizeIdeal_of_isGeneratedInSingleDegree b hdeg hb] at hγ
  obtain ⟨α, hα, rfl⟩ := hγ
  rw [MvPolynomial.degree_polarizeExponent (hb α hα), hdeg.2 α hα]

/-- Every monomial ideal `I` in finitely many variables generated in single degree `d` polarizes
to a unique `squarefreeMonomialIdeal R S` of degree `d`. -/
theorem exists_finset_eq_squarefreeMonomialIdeal_polarizeIdeal {V R : Type*} [Finite V]
    [CommSemiring R] [Nontrivial R] {d : ℕ} (b : V → ℕ) {I : Ideal (MvPolynomial V R)}
    (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    ∃! S : Finset {s : Finset (MvPolynomial.PolarVar b) // s.card = d},
      MvPolynomial.polarizeIdeal R b I = MvPolynomial.squarefreeMonomialIdeal R S :=
  MvPolynomial.exists_finset_eq_squarefreeMonomialIdeal R
    (MvPolynomial.isSquarefreeMonomialIdeal_polarizeIdeal R b I)
    (isGeneratedInSingleDegree_polarizeIdeal b hdeg hb)

/-- `polarizeExponent b` is injective on exponents bounded coordinatewise by `max 1 (b ·)`. -/
theorem polarizeExponent_injOn_of_le {V : Type*} (b : V → ℕ) {α β : V →₀ ℕ}
    (hα : ∀ v, α v ≤ max 1 (b v)) (hβ : ∀ v, β v ≤ max 1 (b v))
    (heq : MvPolynomial.polarizeExponent b α = MvPolynomial.polarizeExponent b β) : α = β := by
  ext v
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h01 := congrArg (fun γ : MvPolynomial.PolarVar b →₀ ℕ ↦
      γ ⟨v, ⟨α v, lt_of_lt_of_le hlt (hβ v)⟩⟩) heq
    simp only [MvPolynomial.polarizeExponent_apply, lt_self_iff_false, ↓reduceIte, hlt] at h01
    exact zero_ne_one h01
  · have h10 := congrArg (fun γ : MvPolynomial.PolarVar b →₀ ℕ ↦
      γ ⟨v, ⟨β v, lt_of_lt_of_le hlt (hα v)⟩⟩) heq
    simp only [MvPolynomial.polarizeExponent_apply, hlt, ↓reduceIte, lt_self_iff_false] at h10
    exact one_ne_zero h10

/-- The polarized support difference
`(polarizeExponent b α).support \ (polarizeExponent b β).support`
has cardinality equal to the multiset/exponent difference `(α - β).degree`. -/
theorem card_sdiff_support_polarizeExponent {V : Type*} [DecidableEq V] (b : V → ℕ)
    {α β : V →₀ ℕ} (hα : ∀ v, α v ≤ max 1 (b v)) :
    ((MvPolynomial.polarizeExponent b α).support \
        (MvPolynomial.polarizeExponent b β).support).card = (α - β).degree := by
  classical
  have hsdiff :
      (MvPolynomial.polarizeExponent b α).support \ (MvPolynomial.polarizeExponent b β).support =
        α.support.sigma fun v ↦
          (Finset.univ : Finset (Fin (max 1 (b v)))).filter fun j ↦
            β v ≤ j.val ∧ j.val < α v := by
    ext ⟨v, j⟩
    simp only [Finset.mem_sdiff, Finsupp.mem_support_iff, MvPolynomial.polarizeExponent_apply,
      ne_eq, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hlt : j.val < α v := by by_contra hnot; simp [hnot] at h1
      have hge : β v ≤ j.val := by
        by_contra hnot
        have hltβ : j.val < β v := lt_of_not_ge hnot
        simp [hltβ] at h2
      exact ⟨by omega, hge, hlt⟩
    · rintro ⟨_, hge, hlt⟩
      exact ⟨by simp [hlt], by simp [Nat.not_lt.mpr hge]⟩
  rw [hsdiff, Finset.card_sigma]
  have hterm : ∀ v ∈ α.support,
      ((Finset.univ : Finset (Fin (max 1 (b v)))).filter fun j ↦
        β v ≤ j.val ∧ j.val < α v).card = α v - β v := fun v _ ↦ by
    let f : Fin (α v - β v) → Fin (max 1 (b v)) :=
      fun i ↦ ⟨β v + i.val, by have := hα v; omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ Fin.ext <| by
      have hv := congrArg Fin.val h
      dsimp only [f] at hv
      omega
    have heq :
        (Finset.univ : Finset (Fin (max 1 (b v)))).filter
          (fun j ↦ β v ≤ j.val ∧ j.val < α v) = Finset.univ.image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      refine ⟨fun ⟨hge, hlt⟩ ↦ ⟨⟨j.val - β v, by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
      rintro ⟨i, rfl⟩
      exact ⟨Nat.le_add_right _ _, by have := i.isLt; dsimp; omega⟩
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm, Finsupp.degree_apply]
  have hsub : (α - β).support ⊆ α.support := fun v hv ↦ by
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hv
    exact Finsupp.mem_support_iff.mpr (by omega)
  exact (Finset.sum_subset hsub fun v _ hnv ↦ by
    simpa [Finsupp.notMem_support_iff, Finsupp.tsub_apply] using hnv).symm

end MonomialCombinatorics

section LinearPresentationPolarization

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma ofIdealObj_eq_of_eq {V k : Type u} [Field k]
    {I J : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) (h : I = J) :
    TauCeti.ofIdealObj V k I hI = TauCeti.ofIdealObj V k J hJ := by
  subst h; rfl

/-- Given `S` realizing `polarizeIdeal k b I = squarefreeMonomialIdeal k S`, `I` is linearly
presented of degree `d` iff `squarefreeMonomialIdeal k S` is linearly presented of degree `d`. -/
theorem isLinearlyPresented_polarizeIdeal_squarefree_iff {V k : Type u} [Finite V] [Field k]
    {d : ℕ} (b : V → ℕ) {I : Ideal (MvPolynomial V k)}
    (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v))
    {S : Finset {s : Finset (MvPolynomial.PolarVar b) // s.card = d}}
    (hS : MvPolynomial.polarizeIdeal k b I = MvPolynomial.squarefreeMonomialIdeal k S) :
    MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj (MvPolynomial.PolarVar b) k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ↔
      MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k I (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hdeg.1))
        d := by
  rw [← ofIdealObj_eq_of_eq (TauCeti.isHomogeneous_polarizeIdeal b I)
    (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S) hS]
  exact MvPolynomial.isLinearlyPresented_polarizeIdeal_iff b hdeg.1 hb d

/-- Every monomial ideal `I` generated in single degree `d` polarizes to a unique squarefree
monomial ideal `squarefreeMonomialIdeal k S` of degree `d` with equivalent linear presentation. -/
theorem exists_unique_squarefree_polarization_isLinearlyPresented_iff {V k : Type u} [Finite V]
    [Field k] {d : ℕ} (b : V → ℕ) {I : Ideal (MvPolynomial V k)}
    (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    ∃! S : Finset {s : Finset (MvPolynomial.PolarVar b) // s.card = d},
      MvPolynomial.polarizeIdeal k b I = MvPolynomial.squarefreeMonomialIdeal k S ∧
      (MvPolynomial.IsLinearlyPresented
          (TauCeti.ofIdealObj (MvPolynomial.PolarVar b) k
            (MvPolynomial.squarefreeMonomialIdeal k S)
            (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ↔
        MvPolynomial.IsLinearlyPresented
          (TauCeti.ofIdealObj V k I
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hdeg.1)) d) := by
  obtain ⟨S, hS, hSuniq⟩ :=
    exists_finset_eq_squarefreeMonomialIdeal_polarizeIdeal b hdeg hb
  exact ⟨S, ⟨hS, isLinearlyPresented_polarizeIdeal_squarefree_iff b hdeg hb hS⟩,
    fun S' hS' ↦ hSuniq S' hS'.1⟩

end LinearPresentationPolarization

end PolarizationReduction

end Papers.arxiv_2606_22922
