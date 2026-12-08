module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Düntsch, Ewa Orłowska, "Discrete
   dualities for some algebras from rough sets", arXiv:2601.05843 (v1),
   https://arxiv.org/abs/2601.05843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05843.Prerequisites.Logic.NonClassical.SufficiencyAlgebra
public import PaperLib.Order.Lattice.DoubleStoneDuality
public import Papers.arxiv_2601_05843.RoughRelationAlgebra

import Mathlib.Data.Fintype.Prod

/-!
# Counterexamples to Compiled Statement Discrepancies

This module constructs concrete mathematical counterexamples demonstrating each compiled-source
statement discrepancy recorded in `README.md#formalization-notes` for `arXiv:2601.05843v1`:

1. **Section 2, eqs. `(Up)` (`\label{Yp}`) and `(Low)` (`\label{Low}`)**: bounding the outer and
   inner quantifiers by $Y$ instead of $X$ makes both formulas equal $Y$ for every equivalence
   relation $\theta$ and every $Y \subseteq X$.
2. **Section 3, line 311**: writing $\{x \in X : R(x) \subseteq Y\}$ instead of
   $\{x \in X : Y \subseteq R(x)\}$ violates co-normality $\llbracket R \rrbracket(\emptyset) = X$.
3. **Section 4, eq. `(rMeet)` (`\label{rMeet}`)**: writing $\overline{Z} \cup \overline{Y}$ in
   the second coordinate of rough set meet violates lattice absorption $(a \land b) \lor a = a$.
4. **Section 5, eqs. `(c*)` (`\label{c*}`) and `(c+)` (`\label{c+}`)**: writing
   $Y \setminus \overline{Y}$ and $Y \setminus \underline{Y}$ instead of $X \setminus \overline{Y}$
   and $X \setminus \underline{Y}$ makes $a^* = \emptyset$ identically and violates $0^+ = 1$.
5. **Section 5, eq. `(RDS)` (`\label{rds1}`)**: writing $(\forall z)[x \le z \Rightarrow z = y]$
   with non-strict $\le$ instead of strict $x < z$ collapses RDSA frames to discrete antichains.
6. **Section 7, line 540**: writing
   $\breve{R} \coloneqq \{\langle y, x \rangle : x \mathrel{\theta} y\}$
   with $\theta$ instead of $R$ makes $\breve{R}$ independent of $R$ and equal to $\theta$.
7. **Section 7, line 547**: componentwise rough composition
   $\langle \underline{R} \mathrel{;} \underline{S}, \overline{R} \mathrel{;} \overline{S} \rangle$
   leaves $\mathrm{Rel}_\theta(X)$ when $\theta$ has a singleton equivalence class.

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`DO_-_Discrete_dualities_for_algebras_from_rough_sets.tex`
(`arXiv:2601.05843v1`).
-/

namespace Papers.arxiv_2601_05843

public section

/-! ### 1. Section 2: Literal `(Up)` and `(Low)` formulas -/

/-- Literal upper-approximation formula printed in Section 2, eq. `(Up)` (`\label{Yp}`):
$\{x \in Y \mid \exists y \in Y,\; x \mathrel{\theta} y\}$. -/
def literalUpperApprox {X : Type*} (A : ApproximationSpace X) (Y : Set X) : Set X :=
  {x ∈ Y | ∃ y ∈ Y, A.rel x y}

/-- Literal lower-approximation formula printed in Section 2, eq. `(Low)` (`\label{Low}`):
$\{x \in Y \mid \forall y \in Y,\; x \mathrel{\theta} y \to y \in Y\}$. -/
def literalLowerApprox {X : Type*} (A : ApproximationSpace X) (Y : Set X) : Set X :=
  {x ∈ Y | ∀ y ∈ Y, A.rel x y → y ∈ Y}

/-- For every approximation space `A` and subset `Y`, `literalUpperApprox A Y` collapses to `Y`. -/
theorem literalUpperApprox_eq_self {X : Type*} (A : ApproximationSpace X) (Y : Set X) :
    literalUpperApprox A Y = Y := by
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x, hx, A.refl x⟩⟩

/-- For every approximation space `A` and subset `Y`, `literalLowerApprox A Y` collapses to `Y`. -/
theorem literalLowerApprox_eq_self {X : Type*} (A : ApproximationSpace X) (Y : Set X) :
    literalLowerApprox A Y = Y := by
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun _ hy _ ↦ hy⟩⟩

/-- The indiscrete approximation space on `Fin 2` where all elements are $\theta$-related. -/
def fin2IndiscreteApprox : ApproximationSpace (Fin 2) where
  rel _ _ := True
  equiv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Counterexample showing `literalUpperApprox` and `literalLowerApprox` disagree with Pawlak's
upper and lower approximations on `fin2IndiscreteApprox` for `Y = {0}`. -/
theorem literalApprox_counterexample :
    literalUpperApprox fin2IndiscreteApprox ({0} : Set (Fin 2)) ≠
      fin2IndiscreteApprox.upperApprox ({0} : Set (Fin 2)) ∧
    literalLowerApprox fin2IndiscreteApprox ({0} : Set (Fin 2)) ≠
      fin2IndiscreteApprox.lowerApprox ({0} : Set (Fin 2)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (1 : Fin 2) ∈ fin2IndiscreteApprox.upperApprox ({0} : Set (Fin 2)) :=
      ⟨0, rfl, trivial⟩
    rw [← h, literalUpperApprox_eq_self] at h1
    exact absurd h1 (by decide)
  · have h0 : (0 : Fin 2) ∈ literalLowerApprox fin2IndiscreteApprox ({0} : Set (Fin 2)) := by
      rw [literalLowerApprox_eq_self]; rfl
    rw [h] at h0
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h0 1 trivial
    exact absurd h1 (by decide)

/-! ### 2. Section 3: Reversed inclusion in prose definition of `[[R]](Y)` -/

/-- Counterexample showing that $\{x \in X \mid R(x) \subseteq Y\}$ (printed in Section 3, line 311)
fails co-normality on `Fin 2` with the equality relation `R = Eq`. -/
theorem reversed_suff_inclusion_counterexample :
    {x : Fin 2 | {y : Fin 2 | x = y} ⊆ (∅ : Set (Fin 2))} ≠ Set.univ := by
  intro h
  have h0 : (0 : Fin 2) ∈ {x : Fin 2 | {y : Fin 2 | x = y} ⊆ (∅ : Set (Fin 2))} := by
    rw [h]; trivial
  exact h0 rfl

/-! ### 3. Section 4: Union in the second coordinate of `(rMeet)` -/

/-- Counterexample showing that $\langle \underline{Z}, \overline{Z} \rangle \land
\langle \underline{Y}, \overline{Y} \rangle \coloneqq
\langle \underline{Z} \cap \underline{Y}, \overline{Z} \cup \overline{Y} \rangle$
(eq. `\label{rMeet}`) violates the lattice absorption law $(a \land b) \lor a = a$. -/
theorem literal_rMeet_absorption_counterexample :
    ∃ a b : RoughSet fin2IndiscreteApprox,
      (a.lower ∩ b.lower ∪ a.lower, a.upper ∪ b.upper ∪ a.upper) ≠ (a.lower, a.upper) := by
  refine ⟨RoughSet.ofSet fin2IndiscreteApprox ∅, RoughSet.ofSet fin2IndiscreteApprox {0},
    fun h ↦ ?_⟩
  have hu := congrArg Prod.snd h
  dsimp only at hu
  have h1 : (1 : Fin 2) ∈ (RoughSet.ofSet fin2IndiscreteApprox ∅).upper := by
    rw [← hu]
    exact Or.inl (Or.inr ⟨0, rfl, trivial⟩)
  obtain ⟨y, hy, _⟩ := h1
  exact hy

/-! ### 4. Section 5: `Y \ ...` instead of `X \ ...` in `(c*)` and `(c+)` -/

/-- Counterexample showing that `Y \ A.upperApprox Y` (eq. `\label{c*}`) is always empty, and
`Y \ A.lowerApprox Y` (eq. `\label{c+}`) fails `0^+ = 1` on `fin2IndiscreteApprox`. -/
theorem literal_pcompl_dpcompl_counterexample :
    (∀ {X : Type*} (A : ApproximationSpace X) (Y : Set X), Y \ A.upperApprox Y = ∅) ∧
    ((∅ : Set (Fin 2)) \ fin2IndiscreteApprox.lowerApprox ∅ ≠ Set.univ) := by
  refine ⟨fun A Y ↦ ?_, fun h ↦ ?_⟩
  · ext x
    exact ⟨fun ⟨hxY, hxU⟩ ↦ hxU (A.subset_upperApprox Y hxY), False.elim⟩
  · have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) \ fin2IndiscreteApprox.lowerApprox ∅ := by
      rw [h]; trivial
    exact h0.1

/-! ### 5. Section 5: Non-strict `x ≤ z` in `(RDS)` (`\label{rds1}`) -/

/-- The literal condition `(RDS)` (`\label{rds1}`) with non-strict `x ≤ z` forces every partial
order to be discrete (`x ≤ y → x = y`), falsified by the two-element chain `Fin 2`. -/
theorem literal_rds1_counterexample :
    (∀ {X : Type*} [PartialOrder X],
      (∀ x y : X, (x ≤ y → x = y) ∨ (∀ z : X, x ≤ z → z = y)) →
      ∀ x y : X, x ≤ y → x = y) ∧
    IsRDSAOrder (Fin 2) ∧
    ¬ (∀ x y : Fin 2, (x ≤ y → x = y) ∨ (∀ z : Fin 2, x ≤ z → z = y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ hrds x y hxy
    rcases hrds x y with h1 | h2
    · exact h1 hxy
    · exact h2 x le_rfl
  · exact
      { eq_or_eq_of_le_of_le := by decide
        eq_of_lt_of_lt := by decide
        eq_of_lt_of_lt' := by decide }
  · intro h
    rcases h 0 1 with h1 | h2
    · exact absurd (h1 (by decide)) (by decide)
    · exact absurd (h2 0 le_rfl) (by decide)

/-! ### 6. Section 7: $\theta$ in place of $R$ in relational converse $\breve{R}$ -/

/-- Counterexample showing that $\{\langle y, x \rangle \mid x \mathrel{\theta} y\}$ (printed on
line 540 of Section 7) disagrees with relational converse `relConv R` for $R = \emptyset$ on
`fin2IndiscreteApprox`. -/
theorem literal_relConv_counterexample :
    {p : Fin 2 × Fin 2 | fin2IndiscreteApprox.rel p.2 p.1} ≠
      relConv (∅ : Set (Fin 2 × Fin 2)) := by
  intro h
  have hmem : (0, 0) ∈ {p : Fin 2 × Fin 2 | fin2IndiscreteApprox.rel p.2 p.1} := trivial
  rw [h] at hmem
  exact hmem

/-! ### 7. Section 7: Singleton equivalence classes in componentwise rough composition -/

/-- Approximation space on `Fin 3` partitioning into singleton `{0}` and pair `{1, 2}`. -/
def fin3SingletonClassApprox : ApproximationSpace (Fin 3) where
  rel x y := (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0)
  equiv :=
    { refl := fun x ↦ by by_cases hx : x = 0 <;> simp [hx]
      symm := fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
      trans := fun h1 h2 ↦ by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
        · exact h2
        · rcases h2 with ⟨hy0, _⟩ | ⟨_, hz⟩
          · exact False.elim (hy hy0)
          · exact Or.inr ⟨hx, hz⟩ }

/-- Counterexample showing that when $\theta$ has a singleton equivalence class (`{0}` in
`fin3SingletonClassApprox`), the componentwise pair
$\langle \underline{p} \mathrel{;} \underline{q}, \overline{p} \mathrel{;} \overline{q} \rangle$
of two valid rough relations need not lie in $\mathrm{Rel}_\theta(X)$. -/
theorem singleton_class_roughComp_counterexample :
    ∃ p q : RoughRelation fin3SingletonClassApprox,
      ¬ ∃ R : Set (Fin 3 × Fin 3),
        relComp p.lower q.lower = fin3SingletonClassApprox.prod.lowerApprox R ∧
        relComp p.upper q.upper = fin3SingletonClassApprox.prod.upperApprox R := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  refine ⟨RoughSet.ofSet fin3SingletonClassApprox.prod {(0, 1)},
    RoughSet.ofSet fin3SingletonClassApprox.prod {(1, 0)}, ?_⟩
  rw [RoughSet.exists_set_iff]
  rintro ⟨_, _, _, hsep⟩
  have h00U : (0, 0) ∈
      relComp (RoughSet.ofSet fin3SingletonClassApprox.prod {(0, 1)}).upper
        (RoughSet.ofSet fin3SingletonClassApprox.prod {(1, 0)}).upper :=
    ⟨1, ⟨(0, 1), rfl, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨h10, h10⟩⟩,
      ⟨(1, 0), rfl, Or.inr ⟨h10, h10⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h00L : (0, 0) ∉
      relComp (RoughSet.ofSet fin3SingletonClassApprox.prod {(0, 1)}).lower
        (RoughSet.ofSet fin3SingletonClassApprox.prod {(1, 0)}).lower := by
    rintro ⟨z, hz, _⟩
    rcases eq_or_ne z 0 with hz0 | hzne
    · have h00 : ((0, 0) : Fin 3 × Fin 3) = (0, 1) :=
        Set.mem_singleton_iff.mp
          (hz (0, 0) ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨hz0, rfl⟩⟩)
      exact absurd (congrArg Prod.snd h00) (by decide)
    · have h02 : ((0, 2) : Fin 3 × Fin 3) = (0, 1) :=
        Set.mem_singleton_iff.mp
          (hz (0, 2) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨hzne, h20⟩⟩)
      exact absurd (congrArg Prod.snd h02) (by decide)
  obtain ⟨⟨x, y⟩, ⟨hx0, hy0⟩, hne⟩ := hsep (0, 0) ⟨h00U, h00L⟩
  rcases hx0 with ⟨_, hx⟩ | ⟨hx, _⟩
  · rcases hy0 with ⟨_, hy⟩ | ⟨hy, _⟩
    · exact hne (Prod.ext hx hy)
    · exact hy rfl
  · exact hx rfl

end

end Papers.arxiv_2601_05843
