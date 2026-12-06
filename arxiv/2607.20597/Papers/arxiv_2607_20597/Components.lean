module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Jelonek, "On mappings with
   Jacobian one", arXiv:2607.20597v2, https://arxiv.org/abs/2607.20597. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20597.Closedness
public import Papers.arxiv_2607_20597.LinearOrbit

import Mathlib.Topology.GDelta.Basic

/-!
# Irreducible Components of $X(n, d)$, Generic Counterexamples, and Main Theorem

This module completes the formalization of Zbigniew Jelonek's *On mappings with Jacobian one*
(`arXiv:2607.20597v2`), proving Jelonek's Main Theorem and Main Corollary from the Zariski
closedness of `AVar n d` (`Closedness.lean`) and the `SL_n(ℂ)`-orbit dimension bound
(`LinearOrbit.lean`). Every declaration in this module uses only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_20597.le_topologicalKrullDim_component_XVar`: for all `n d : ℕ`, every
  Zariski irreducible component `Y` of `XVar n d` satisfies `n ^ 2 - 1 ≤ topologicalKrullDim Y`.
- `Papers.arxiv_2607_20597.dichotomy_subset_or_open_dense_diff_AVar`: for any Zariski-irreducible
  subset `Y ⊆ XVar n d`, either `Y ⊆ AVar n d` or `Y \ AVar n d` is nonempty, Zariski-open, and
  Zariski-dense in `Y` (with `Y ∩ AVar n d` nowhere dense in `Y`), and every element of
  `Y \ AVar n d` satisfies `IsJacobianCounterexample`.
- `Papers.arxiv_2607_20597.component_dichotomy_and_dim`: **Jelonek's Main Theorem** combining
  the component dichotomy and the `n ^ 2 - 1` Krull dimension lower bound for every Zariski
  irreducible component `Y` of `XVar n d`.
- `Papers.arxiv_2607_20597.generic_counterexample_of_isIrreducible_XVar_of_not_bound`,
  `Papers.arxiv_2607_20597.generic_counterexample_of_isIrreducible_XVar_three_seven`,
  `Papers.arxiv_2607_20597.generic_counterexample_of_isIrreducible_XVar_three_six`: **Jelonek's
  Main Corollary** under irreducibility of `XVar n d` and
  `¬ MvPolynomial.JacobianConjectureBound ℂ n d`, (`3 ≤ n`, `7 ≤ d`, and
  `¬ MvPolynomial.JacobianConjectureBound ℂ 3 7`, matching `arXiv:2607.20597v2`), or the
  preserved `(3, 6)` specialization.
- `Papers.arxiv_2607_20597.joint_nonvacuity_component_fin_two_one`,
  `Papers.arxiv_2607_20597.joint_nonvacuity_component_three_seven`,
  `Papers.arxiv_2607_20597.joint_nonvacuity_component_three_six`: concrete intended-domain
  joint-satisfiability witnesses for `(n, d) = (2, 1)`, `(3, 7)`, and `(3, 6)`.

## Source correspondence

- Zbigniew Jelonek, *On mappings with Jacobian one*, `arXiv:2607.20597v2`
  (`jacobian-copy.tex`, Section 2, lines 120–133):
  - Theorem 2.2 (lines 120–125): `component_dichotomy_and_dim` (using
    `dichotomy_subset_or_open_dense_diff_AVar` and `le_topologicalKrullDim_component_XVar`).
  - Corollary 2.3 (lines 127–133, conditional on the unrefereed communication `\cite{cjc}`):
    `generic_counterexample_of_isIrreducible_XVar_three_seven` (derived via
    `generic_counterexample_of_isIrreducible_XVar_of_not_bound` and
    `not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_seven`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20597

open Set TopologicalSpace Topology

/-! ### 1. Component dimension lower bound and open-dense dichotomy -/

/-- For all `n d : ℕ`, every Zariski irreducible component `Y` of `XVar n d` has Zariski subspace
topological Krull dimension at least `n ^ 2 - 1`. -/
theorem le_topologicalKrullDim_component_XVar (n d : ℕ) {Y : Set (OmegaSpace n d)}
    (hY : Y ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d)) :
    ((n ^ 2 - 1 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim Y
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let _ : TopologicalSpace (OmegaSpace 0 d) :=
      AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord 0 d)
    have hY_ne : Nonempty Y :=
      (AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff.mp hY).1.2.nonempty.to_subtype
    let _ : T1Space Y := by
      let _ : T1Space (OmegaSpace 0 d) := AlgebraicGeometry.t1Space_affineZariski
      exact inferInstance
    obtain ⟨y₀⟩ := hY_ne
    have _ : Nonempty (IrreducibleCloseds Y) :=
      ⟨⟨{y₀}, isIrreducible_singleton, isClosed_singleton⟩⟩
    have hnonneg : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Y := by
      rw [topologicalKrullDim, Order.krullDim_nonneg_iff]
      infer_instance
    simpa using hnonneg
  · exact le_topologicalKrullDim_of_mem_irreducibleComponents_XVar hn hY

/-- For any Zariski-irreducible subset `Y ⊆ XVar n d`, either `Y ⊆ AVar n d`, or the locus
`U = {F : Y | F.1 ∉ AVar n d}` of Jacobian-conjecture counterexamples in `Y` is nonempty,
Zariski-open, and Zariski-dense in `Y` (equivalently `Y ∩ AVar n d` is nowhere dense in `Y`), and
every point of `U` satisfies `IsJacobianCounterexample`. -/
theorem dichotomy_subset_or_open_dense_diff_AVar {n d : ℕ} {Y : Set (OmegaSpace n d)}
    (hY_sub : Y ⊆ XVar n d)
    (hY_irr : @IsIrreducible (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) Y) :
    Y ⊆ AVar n d ∨
      (let U : Set Y := {F : Y | F.1 ∉ AVar n d}
      @IsOpen Y
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) U ∧
      U.Nonempty ∧
      @Dense Y
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) U ∧
      @IsNowhereDense Y
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
        {F : Y | F.1 ∈ AVar n d} ∧
      ∀ F ∈ U, IsJacobianCounterexample F.1) := by
  by_cases hsub : Y ⊆ AVar n d
  · exact Or.inl hsub
  · refine Or.inr ?_
    let _ : TopologicalSpace (OmegaSpace n d) :=
      AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)
    let U : Set Y := {F : Y | F.1 ∉ AVar n d}
    let K : Set Y := {F : Y | F.1 ∈ AVar n d}
    have hK_closed : IsClosed K :=
      (isClosed_affineZariski_AVar n d).preimage continuous_subtype_val
    have hU_open : IsOpen U := hK_closed.isOpen_compl
    have hU_ne : U.Nonempty := by
      obtain ⟨F, hFY, hFA⟩ := Set.not_subset.mp hsub
      exact ⟨⟨F, hFY⟩, hFA⟩
    have hY_pre : IsPreirreducible (Set.univ : Set Y) :=
      (Subtype.irreducibleSpace hY_irr).isPreirreducible_univ
    have hU_dense : Dense U := by
      rw [dense_iff_closure_eq]
      refine Set.Subset.antisymm (Set.subset_univ _) ?_
      have hsub_cl := (isPreirreducible_iff_subset_closure_inter_open (Set.univ : Set Y)).mp
        hY_pre U hU_open (by simpa using hU_ne)
      simpa using hsub_cl
    have hK_nowhere : IsNowhereDense K := by
      rw [hK_closed.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hne : (interior K ∩ U).Nonempty :=
        dense_iff_inter_open.mp hU_dense (interior K) isOpen_interior ⟨x, hx⟩
      obtain ⟨z, hzK, hzU⟩ := hne
      exact hzU (@interior_subset Y _ K z hzK)
    have hcex : ∀ F ∈ U, IsJacobianCounterexample F.1 := fun F hFU ↦
      mem_XVar_diff_AVar_iff.mp ⟨hY_sub F.2, hFU⟩
    exact ⟨hU_open, hU_ne, hU_dense, hK_nowhere, hcex⟩

/-! ### 2. Jelonek's Main Theorem and Main Corollary -/

/-- **Jelonek's Main Theorem** (`arXiv:2607.20597v2`, Section 2, Theorem 2.2): for every `n d : ℕ`
and every Zariski irreducible component `Y` of `XVar n d` (`X(n, d)`), either `Y ⊆ AVar n d`
(so `Y` consists entirely of polynomial automorphisms), or `Y \ AVar n d` is nonempty,
Zariski-open, and Zariski-dense in `Y` (equivalently `Y ∩ AVar n d` is nowhere dense in `Y`) with
every element of `Y \ AVar n d` a counterexample to the Jacobian conjecture; moreover,
`topologicalKrullDim Y ≥ n ^ 2 - 1`. -/
theorem component_dichotomy_and_dim (n d : ℕ) {Y : Set (OmegaSpace n d)}
    (hY : Y ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d)) :
    (Y ⊆ AVar n d ∨
      (let U : Set Y := {F : Y | F.1 ∉ AVar n d}
      @IsOpen Y
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) U ∧
      U.Nonempty ∧
      @Dense Y
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) U ∧
      @IsNowhereDense Y
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
        {F : Y | F.1 ∈ AVar n d} ∧
      ∀ F ∈ U, IsJacobianCounterexample F.1)) ∧
    ((n ^ 2 - 1 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim Y
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) := by
  have ⟨⟨hY_sub, hY_irr⟩, _⟩ :=
    AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff.mp hY
  exact ⟨dichotomy_subset_or_open_dense_diff_AVar hY_sub hY_irr,
    le_topologicalKrullDim_component_XVar n d hY⟩

/-- General conditional form of Jelonek's Corollary (`arXiv:2607.20597v2`, Section 2,
Corollary 2.3): if `XVar n d` is Zariski irreducible and
`MvPolynomial.JacobianConjectureBound ℂ n d` fails, then `XVar n d \ AVar n d` is nonempty,
Zariski-open, and Zariski-dense in `XVar n d` (`XVar n d ∩ AVar n d` is nowhere dense in
`XVar n d`), and every element of `XVar n d \ AVar n d` is a counterexample to the Jacobian
conjecture. -/
theorem generic_counterexample_of_isIrreducible_XVar_of_not_bound {n d : ℕ}
    (hX_irr : @IsIrreducible (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) (XVar n d))
    (h_not : ¬ MvPolynomial.JacobianConjectureBound ℂ n d) :
    @IsOpen (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
      {F : XVar n d | F.1 ∉ AVar n d} ∧
    ({F : XVar n d | F.1 ∉ AVar n d} : Set (XVar n d)).Nonempty ∧
    @Dense (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
      {F : XVar n d | F.1 ∉ AVar n d} ∧
    @IsNowhereDense (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
      {F : XVar n d | F.1 ∈ AVar n d} ∧
    ∀ F ∈ ({F : XVar n d | F.1 ∉ AVar n d} : Set (XVar n d)), IsJacobianCounterexample F.1 := by
  have hmem : XVar n d ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d) := by
    rw [AlgebraicGeometry.affineZariskiIrreducibleComponents_of_isIrreducible hX_irr]
    rfl
  have hnot_sub : ¬ (XVar n d ⊆ AVar n d) := by
    rwa [XVar_subset_AVar_iff_jacobianConjectureBound]
  exact (component_dichotomy_and_dim n d hmem).1.resolve_left hnot_sub

/-- **Jelonek's Main Corollary** (`arXiv:2607.20597v2`, Section 2, Corollary 2.3, conditional on the
unrefereed counterexample claim `\cite{cjc}` in dimension `3` and degree `7`): if `XVar n d` is
Zariski irreducible, `3 ≤ n`, `7 ≤ d`, and `¬ MvPolynomial.JacobianConjectureBound ℂ 3 7`, then
a Zariski-generic element of `XVar n d` is a counterexample to the Jacobian conjecture (the set
`XVar n d \ AVar n d` is nonempty, Zariski-open, and Zariski-dense in `XVar n d`, while
`XVar n d ∩ AVar n d` is nowhere dense in `XVar n d`). -/
theorem generic_counterexample_of_isIrreducible_XVar_three_seven {n d : ℕ}
    (hn : 3 ≤ n) (hd : 7 ≤ d)
    (hX_irr : @IsIrreducible (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) (XVar n d))
    (h_cjc : ¬ MvPolynomial.JacobianConjectureBound ℂ 3 7) :
    @IsOpen (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
      {F : XVar n d | F.1 ∉ AVar n d} ∧
    ({F : XVar n d | F.1 ∉ AVar n d} : Set (XVar n d)).Nonempty ∧
    @Dense (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
      {F : XVar n d | F.1 ∉ AVar n d} ∧
    @IsNowhereDense (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
      {F : XVar n d | F.1 ∈ AVar n d} ∧
    ∀ F ∈ ({F : XVar n d | F.1 ∉ AVar n d} : Set (XVar n d)), IsJacobianCounterexample F.1 :=
  generic_counterexample_of_isIrreducible_XVar_of_not_bound hX_irr
    (MvPolynomial.not_jacobianConjectureBound_mono hn (by decide) hd h_cjc)

/-- Preserved `(3, 6)` specialization of **Jelonek's Main Corollary**: if `XVar n d` is Zariski
irreducible, `3 ≤ n`, `6 ≤ d`, and `¬ MvPolynomial.JacobianConjectureBound ℂ 3 6`, then a
Zariski-generic element of `XVar n d` is a counterexample to the Jacobian conjecture. (See
`generic_counterexample_of_isIrreducible_XVar_three_seven` for the `n ≥ 3, d ≥ 7` statement in
`arXiv:2607.20597v2`.) -/
theorem generic_counterexample_of_isIrreducible_XVar_three_six {n d : ℕ}
    (hn : 3 ≤ n) (hd : 6 ≤ d)
    (hX_irr : @IsIrreducible (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) (XVar n d))
    (h_cjc : ¬ MvPolynomial.JacobianConjectureBound ℂ 3 6) :
    let U : Set (XVar n d) := {F : XVar n d | F.1 ∉ AVar n d}
    @IsOpen (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) U ∧
    U.Nonempty ∧
    @Dense (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) U ∧
    @IsNowhereDense (XVar n d)
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
      {F : XVar n d | F.1 ∈ AVar n d} ∧
    ∀ F ∈ U, IsJacobianCounterexample F.1 :=
  generic_counterexample_of_isIrreducible_XVar_of_not_bound hX_irr
    (MvPolynomial.not_jacobianConjectureBound_mono hn (by decide) hd h_cjc)

/-! ### 3. Intended-domain joint non-vacuity witnesses -/

/-- Joint non-vacuity witness at `(n, d) = (2, 1)`: `XVar 2 1` is itself a Zariski irreducible
component (`isIrreducible_affineZariski_XVar_one`), `component_dichotomy_and_dim 2 1` applies to
`Y = XVar 2 1` realizing the automorphism branch `XVar 2 1 ⊆ AVar 2 1`, and
`3 ≤ topologicalKrullDim (XVar 2 1)`. -/
theorem joint_nonvacuity_component_fin_two_one :
    XVar 2 1 ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar 2 1) ∧
    (XVar 2 1 ⊆ AVar 2 1 ∧
      ((2 ^ 2 - 1 : ℕ) : WithBot ℕ∞) ≤
        @topologicalKrullDim (XVar 2 1)
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord 2 1)))) := by
  have hirr : @IsIrreducible (OmegaSpace 2 1)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord 2 1)) (XVar 2 1) :=
    isIrreducible_affineZariski_XVar_one (by decide)
  have hmem : XVar 2 1 ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar 2 1) := by
    rw [AlgebraicGeometry.affineZariskiIrreducibleComponents_of_isIrreducible hirr]
    rfl
  have hthm := component_dichotomy_and_dim 2 1 hmem
  exact ⟨hmem, (XVar_one_eq_AVar_one 2).subset, hthm.2⟩

/-- Joint non-vacuity witness at `(n, d) = (3, 7)`: `XVar 3 7` contains a nonlinear quadratic shear
automorphism of exact total degree `2`, `AVar 3 7` is Zariski closed, and `XVar 3 7` admits at
least one Zariski irreducible component `Y` satisfying `component_dichotomy_and_dim 3 7` with
dimension lower bound `8 = 3 ^ 2 - 1 ≤ topologicalKrullDim Y`. -/
theorem joint_nonvacuity_component_three_seven :
    @IsClosed (OmegaSpace 3 7)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord 3 7)) (AVar 3 7) ∧
    (∃ F ∈ AVar 3 7, (polyOf F 0).totalDegree = 2) ∧
    ∃ Y ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar 3 7),
      ((3 ^ 2 - 1 : ℕ) : WithBot ℕ∞) ≤
        @topologicalKrullDim Y
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord 3 7))) := by
  refine ⟨isClosed_affineZariski_AVar 3 7,
    exists_quadratic_shear_mem_AVar (by decide) (by decide), ?_⟩
  obtain ⟨Y, hY⟩ := nonempty_irreducibleComponents_XVar (n := 3) (d := 7) (by decide)
  exact ⟨Y, hY, (component_dichotomy_and_dim 3 7 hY).2⟩

/-- Preserved joint non-vacuity witness at `(n, d) = (3, 6)`: `XVar 3 6` contains a nonlinear
quadratic shear automorphism of exact total degree `2`, `AVar 3 6` is Zariski closed, and
`XVar 3 6` admits at least one Zariski irreducible component `Y` satisfying
`component_dichotomy_and_dim 3 6` with dimension lower bound
`8 = 3 ^ 2 - 1 ≤ topologicalKrullDim Y`. -/
theorem joint_nonvacuity_component_three_six :
    @IsClosed (OmegaSpace 3 6)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord 3 6)) (AVar 3 6) ∧
    (∃ F ∈ AVar 3 6, (polyOf F 0).totalDegree = 2) ∧
    ∃ Y ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar 3 6),
      ((3 ^ 2 - 1 : ℕ) : WithBot ℕ∞) ≤
        @topologicalKrullDim Y
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord 3 6))) := by
  refine ⟨isClosed_affineZariski_AVar 3 6,
    exists_quadratic_shear_mem_AVar (by decide) (by decide), ?_⟩
  obtain ⟨Y, hY⟩ := nonempty_irreducibleComponents_XVar (n := 3) (d := 6) (by decide)
  exact ⟨Y, hY, (component_dichotomy_and_dim 3 6 hY).2⟩

end Papers.arxiv_2607_20597
