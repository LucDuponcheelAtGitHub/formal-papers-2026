module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Young, "Hierarchical Solomonoff
   Induction: An Unbounded Machine Learning Model", arXiv:2608.01005 (v1),
   https://arxiv.org/abs/2608.01005v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_01005.MonotoneTM
public import Papers.arxiv_2608_01005.Semimeasure

/-!
# Universal Monotone Turing Machines, Universality Hierarchy, and Solomonoff Priors

This module formalizes Sections 2.1–2.3 of Nathan Young, *"Hierarchical Solomonoff Induction: An
Unbounded Machine Learning Model"* (`arXiv:2608.01005v1`), together with Lemma 6, Lemma 10, and
Theorem 14 of Wood et al. (2013):

- **Wood et al. (2013) Lemma 6 semimeasure bridge**: every `solomonoffSemimeasure M` is an
  enumerable semimeasure (`isEnumerableSemimeasure_solomonoffSemimeasure`), `enumMonotoneTM` induces
  a universal semimeasure enumeration up to nonempty-string equivalence
  (`isUniversalSemimeasureEnumNonempty_enumMonotoneTM`), and every enumerable semimeasure `μ` is
  realized on nonempty strings by the Solomonoff semimeasure of some monotone Turing machine
  (`exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty`, and everywhere when `μ [] = 1` via
  `exists_monotoneTM_solomonoffSemimeasure_eq_of_nil_eq_one`).
- **Three universality classes and strict hierarchy (Section 2.2)**:
  - Surjectivity (`IsSurjectiveTM`, `isSurjectiveTM_iff_solomonoffSemimeasure_pos`), satisfied by
    `identityTM` (`isSurjectiveTM_identityTM`) and refuted for `silentTM` and `allZeroesTM`.
  - Optimality (`IsOptimalTM`, `isOptimalTM_iff_isUniversallyDominantSemimeasure`) and separation
    from surjectivity (`not_isOptimalTM_identityTM`, `exists_isSurjectiveTM_not_isOptimalTM`).
  - Universality by adjunction / UTMs (`IsTMEnumeration`, `IsPrefixFreeEncoding`,
    `EmulatesWithPrefix`, `IsUniversalByAdjunction`, `IsStrictWoodUTM`, `canonicalUTM`), infinitude
    of emulating prefixes (`infinite_emulatesWithPrefix_of_isUniversalByAdjunction`), Wood et al.
    Lemma 10 (`solomonoffSemimeasure_mem_universalMixtureClassNonempty_of_isUniversalByAdjunction`),
    separation of optimal TMs from UTMs (`exists_isOptimalTM_not_isUniversalByAdjunction`), and the
    strict inclusion chain $A \subsetneq O \subsetneq S$
    (`setOf_isUniversalByAdjunction_ssubset_isOptimalTM`,
    `setOf_isOptimalTM_ssubset_isSurjectiveTM`).
- **Solomonoff Induction, Kolmogorov complexity bounds, and Wood et al. Theorem 14 (Section 2.3)**:
  `machineComplexityOn`, strict dominance
  `two_inv_pow_mul_lt_solomonoffSemimeasure_of_isUniversalByAdjunction`, ratio bound
  `solomonoff_ratio_gt_of_isUniversalByAdjunction`, base-2 logarithmic loss bounds
  `solomonoff_log_loss_lt_of_isUniversalByAdjunction` and
  `solomonoff_log_loss_le_machineComplexityOn`, and prior classes `solomonoffPriorClass`
  ($\mathcal{U}_M$), `strictWoodUTMPriorClass`, and `optimalPriorClass` ($\mathcal{U}_\delta$)
  satisfying `solomonoffPriorClass_eq_universalMixtureClassNonempty` and
  `strictWoodUTMPriorClass_eq_universalMixtureClassNonempty`.

## Main declarations

- `Papers.arxiv_2608_01005.isSemimeasure_solomonoffSemimeasure`,
  `Papers.arxiv_2608_01005.isEnumerableSemimeasure_solomonoffSemimeasure`,
  `Papers.arxiv_2608_01005.exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty`,
  `Papers.arxiv_2608_01005.isUniversalSemimeasureEnumNonempty_enumMonotoneTM`.
- `Papers.arxiv_2608_01005.IsSurjectiveTM`, `Papers.arxiv_2608_01005.IsOptimalTM`,
  `Papers.arxiv_2608_01005.IsTMEnumeration`, `Papers.arxiv_2608_01005.IsPrefixFreeEncoding`,
  `Papers.arxiv_2608_01005.EmulatesWithPrefix`,
  `Papers.arxiv_2608_01005.IsUniversalByAdjunction`,
  `Papers.arxiv_2608_01005.IsStrictWoodUTM`, `Papers.arxiv_2608_01005.canonicalUTM`,
  `Papers.arxiv_2608_01005.infinite_emulatesWithPrefix_of_isUniversalByAdjunction`.
- `Papers.arxiv_2608_01005.exists_isOptimalTM_not_isUniversalByAdjunction`,
  `Papers.arxiv_2608_01005.exists_isSurjectiveTM_not_isOptimalTM`,
  `Papers.arxiv_2608_01005.setOf_isUniversalByAdjunction_ssubset_isOptimalTM`,
  `Papers.arxiv_2608_01005.setOf_isOptimalTM_ssubset_isSurjectiveTM`.
- `Papers.arxiv_2608_01005.machineComplexityOn`,
  `Papers.arxiv_2608_01005.solomonoff_log_loss_lt_of_isUniversalByAdjunction`,
  `Papers.arxiv_2608_01005.solomonoff_log_loss_le_machineComplexityOn`.
- `Papers.arxiv_2608_01005.solomonoffPriorClass`,
  `Papers.arxiv_2608_01005.strictWoodUTMPriorClass`,
  `Papers.arxiv_2608_01005.optimalPriorClass`,
  `Papers.arxiv_2608_01005.solomonoffPriorClass_eq_universalMixtureClassNonempty`,
  `Papers.arxiv_2608_01005.strictWoodUTMPriorClass_eq_universalMixtureClassNonempty`.

## Source correspondence

Corresponds to `arXiv_version_1.tex`:
- Section 2.1 (line 95, Wood et al. 2013 Lemma 6):
  `isSemimeasure_solomonoffSemimeasure`, `isEnumerableSemimeasure_solomonoffSemimeasure`,
  `exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty`,
  `exists_monotoneTM_solomonoffSemimeasure_eq_of_nil_eq_one`,
  `isUniversalSemimeasureEnumNonempty_enumMonotoneTM`.
- Section 2.2 (lines 97–165, Lemmas 2.1, 2.2, and 2.3, and Wood et al. 2013 Lemma 10):
  `IsSurjectiveTM`, `IsOptimalTM`, `IsUniversalByAdjunction`, `IsStrictWoodUTM`, `canonicalUTM`,
  `infinite_emulatesWithPrefix_of_isUniversalByAdjunction`,
  `solomonoffSemimeasure_mem_universalMixtureClassNonempty_of_isUniversalByAdjunction`,
  `exists_isOptimalTM_not_isUniversalByAdjunction`, `not_isOptimalTM_identityTM`,
  `exists_isSurjectiveTM_not_isOptimalTM`, `IsUniversalByAdjunction.isOptimalTM`,
  `IsOptimalTM.isSurjectiveTM`, `setOf_isUniversalByAdjunction_ssubset_isOptimalTM`,
  `setOf_isOptimalTM_ssubset_isSurjectiveTM`,
  `two_inv_pow_mul_lt_solomonoffSemimeasure_of_isUniversalByAdjunction`.
- Section 2.3 (lines 166–189, Wood et al. 2013 Theorem 14): `machineComplexityOn`,
  `exists_emulatesWithPrefix_length_eq_machineComplexityOn`,
  `two_inv_pow_machineComplexityOn_mul_le_solomonoffSemimeasure`,
  `solomonoff_ratio_gt_of_isUniversalByAdjunction`,
  `solomonoff_log_loss_lt_of_isUniversalByAdjunction`,
  `solomonoff_log_loss_le_machineComplexityOn`,
  `solomonoffPriorClass_eq_universalMixtureClassNonempty`,
  `strictWoodUTMPriorClass_eq_universalMixtureClassNonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01005

open scoped ENNReal

/-! ### Part 1: Wood et al. (2013) Lemma 6 Bridge (`Semimeasure` ↔ `MonotoneTM`) -/

/-- For every monotone Turing machine `M`, its Solomonoff semimeasure `solomonoffSemimeasure M` is
a semimeasure on binary strings. -/
theorem isSemimeasure_solomonoffSemimeasure (M : MonotoneTM) :
    IsSemimeasure (solomonoffSemimeasure M) :=
  ⟨solomonoffSemimeasure_nonneg M, (solomonoffSemimeasure_nil M).le,
    solomonoffSemimeasure_step_le M⟩

/-- For every monotone Turing machine `M`, its Solomonoff semimeasure `solomonoffSemimeasure M` is
an enumerable (lower-semicomputable) semimeasure. -/
theorem isEnumerableSemimeasure_solomonoffSemimeasure (M : MonotoneTM) :
    IsEnumerableSemimeasure (solomonoffSemimeasure M) :=
  ⟨isSemimeasure_solomonoffSemimeasure M, isLeftCE_solomonoffSemimeasure M⟩

/-- The indexed family `i ↦ solomonoffSemimeasure (enumMonotoneTM i)` is a uniformly left-c.e.
enumeration of enumerable semimeasures. -/
theorem isSemimeasureEnum_enumMonotoneTM :
    IsSemimeasureEnum (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) :=
  ⟨fun i ↦ isEnumerableSemimeasure_solomonoffSemimeasure (enumMonotoneTM i),
    isLeftCE_enumMonotoneTM_solomonoffSemimeasure⟩

/-- **Wood et al. (2013) Lemma 6 (semimeasure form)**: For every enumerable semimeasure
`μ : List Bool → ℝ`, there exists a monotone Turing machine `M : MonotoneTM` whose Solomonoff
semimeasure agrees with `μ` on all nonempty binary strings (`EqOnNonempty`). -/
theorem exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty {μ : List Bool → ℝ}
    (hμ : IsEnumerableSemimeasure μ) :
    ∃ M : MonotoneTM, EqOnNonempty (solomonoffSemimeasure M) μ := by
  rcases isEnumerableSemimeasure_iff_isCESupermartingale.mp hμ with ⟨hd, hnil⟩
  obtain ⟨M, hM⟩ := exists_monotoneTM_of_isCESupermartingale hd hnil
  refine ⟨M, fun x hx ↦ ?_⟩
  rw [hM x hx, ← ofSupermartingale_def, ofSupermartingale_toSupermartingale]

/-- For every enumerable semimeasure `μ : List Bool → ℝ` normalized with `μ [] = 1`, there exists a
monotone Turing machine `M : MonotoneTM` with `solomonoffSemimeasure M = μ` everywhere. -/
theorem exists_monotoneTM_solomonoffSemimeasure_eq_of_nil_eq_one {μ : List Bool → ℝ}
    (hμ : IsEnumerableSemimeasure μ) (hnil : μ [] = 1) :
    ∃ M : MonotoneTM, solomonoffSemimeasure M = μ := by
  obtain ⟨M, hM⟩ := exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty hμ
  refine ⟨M, funext fun x ↦ ?_⟩
  by_cases hx : x = []
  · subst hx; rw [solomonoffSemimeasure_nil, hnil]
  · exact hM x hx

/-- The canonical machine enumeration `i ↦ solomonoffSemimeasure (enumMonotoneTM i)` is a universal
semimeasure enumeration up to nonempty-string equivalence. -/
theorem isUniversalSemimeasureEnumNonempty_enumMonotoneTM :
    IsUniversalSemimeasureEnumNonempty (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) := by
  refine ⟨isSemimeasureEnum_enumMonotoneTM, fun μ hμ ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty hμ
  obtain ⟨i, hi⟩ := exists_enumMonotoneTM_codingEquiv M
  refine ⟨i, fun x hx ↦ ?_⟩
  dsimp only
  rw [congr_fun (solomonoffSemimeasure_eq_of_codingEquiv hi) x, hM x hx]

/-- The enumeration `i ↦ solomonoffSemimeasure (enumMonotoneTM i)` contains all universal mixtures
up to nonempty-string equivalence. -/
theorem containsAllUniversalMixturesNonempty_enumMonotoneTM :
    ContainsAllUniversalMixturesNonempty (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) :=
  isUniversalSemimeasureEnumNonempty_enumMonotoneTM.containsAllUniversalMixturesNonempty

/-! ### Part 2: Three Universality Classes (Section 2.2) -/

/-- A monotone Turing machine `U` is *surjective* (universal by surjection) if every binary output
string `x : List Bool` is coded for by some finite input string `s : List Bool` on `U`. -/
@[expose, nolint defsWithUnderscore] def IsSurjectiveTM (U : MonotoneTM) : Prop :=
  ∀ x : List Bool, ∃ s : List Bool, U.CodesFor s x

/-- Definitional unfolding of `IsSurjectiveTM`. -/
lemma isSurjectiveTM_def (U : MonotoneTM) :
    IsSurjectiveTM U = (∀ x : List Bool, ∃ s : List Bool, U.CodesFor s x) := by rfl

/-- Logical characterization of `IsSurjectiveTM`. -/
@[simp, grind =] lemma isSurjectiveTM_iff {U : MonotoneTM} :
    IsSurjectiveTM U ↔ ∀ x : List Bool, ∃ s : List Bool, U.CodesFor s x := Iff.rfl

/-- A monotone Turing machine `U` is surjective if and only if `0 < solomonoffSemimeasure U x` for
every binary string `x : List Bool`. -/
theorem isSurjectiveTM_iff_solomonoffSemimeasure_pos {U : MonotoneTM} :
    IsSurjectiveTM U ↔ ∀ x : List Bool, 0 < solomonoffSemimeasure U x :=
  forall_congr' fun x ↦ (solomonoffSemimeasure_pos_iff U x).symm

/-- Coding equivalence preserves `IsSurjectiveTM`. -/
theorem IsSurjectiveTM.of_codingEquiv {U V : MonotoneTM} (hU : IsSurjectiveTM U)
    (h : U.CodingEquiv V) : IsSurjectiveTM V :=
  fun x ↦ let ⟨s, hs⟩ := hU x; ⟨s, (h s x).mp hs⟩

/-- The identity monotone Turing machine `identityTM` ($U_I$) is surjective. -/
theorem isSurjectiveTM_identityTM : IsSurjectiveTM identityTM :=
  fun x ↦ ⟨x, identityTM_codesFor_iff.mpr (List.prefix_refl x)⟩

/-- The silent monotone Turing machine `silentTM` is not surjective. -/
theorem not_isSurjectiveTM_silentTM : ¬ IsSurjectiveTM silentTM := by
  rw [isSurjectiveTM_iff_solomonoffSemimeasure_pos]
  intro h
  have h1 := h [false]
  rw [solomonoffSemimeasure_silentTM_of_ne_nil (by decide)] at h1
  exact lt_irrefl 0 h1

/-- The all-zeroes monotone Turing machine `allZeroesTM` ($U_0$) is not surjective. -/
theorem not_isSurjectiveTM_allZeroesTM : ¬ IsSurjectiveTM allZeroesTM := by
  rintro h
  obtain ⟨s, t, ht⟩ := h [true]
  have hmem : true ∈ List.replicate t false := ht.subset (List.mem_singleton_self true)
  exact Bool.false_ne_true (List.eq_of_mem_replicate hmem).symm

/-- A monotone Turing machine `U` is *optimal* if its Solomonoff semimeasure multiplicatively
dominates the Solomonoff semimeasure of every monotone Turing machine `V`. -/
@[expose, nolint defsWithUnderscore] def IsOptimalTM (U : MonotoneTM) : Prop :=
  ∀ V : MonotoneTM, ∃ c : ℝ, 0 < c ∧
    ∀ x : List Bool, c * solomonoffSemimeasure V x ≤ solomonoffSemimeasure U x

/-- Definitional unfolding of `IsOptimalTM`. -/
lemma isOptimalTM_def (U : MonotoneTM) :
    IsOptimalTM U = (∀ V : MonotoneTM, ∃ c : ℝ, 0 < c ∧
      ∀ x : List Bool, c * solomonoffSemimeasure V x ≤ solomonoffSemimeasure U x) := by rfl

/-- Logical characterization of `IsOptimalTM`. -/
@[simp, grind =] lemma isOptimalTM_iff {U : MonotoneTM} :
    IsOptimalTM U ↔ ∀ V : MonotoneTM, ∃ c : ℝ, 0 < c ∧
      ∀ x : List Bool, c * solomonoffSemimeasure V x ≤ solomonoffSemimeasure U x := Iff.rfl

/-- A monotone Turing machine `U` is optimal if and only if its Solomonoff semimeasure
`solomonoffSemimeasure U` is a universally dominant enumerable semimeasure. -/
theorem isOptimalTM_iff_isUniversallyDominantSemimeasure {U : MonotoneTM} :
    IsOptimalTM U ↔ IsUniversallyDominantSemimeasure (solomonoffSemimeasure U) := by
  refine ⟨fun hU ↦ ⟨isEnumerableSemimeasure_solomonoffSemimeasure U, fun μ hμ ↦ ?_⟩,
    fun hdom V ↦ ?_⟩
  · obtain ⟨V, hV⟩ := exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty hμ
    obtain ⟨c, hc, hdom⟩ := hU V
    refine ⟨c, hc, fun x hx ↦ ?_⟩
    rw [← hV x hx]
    exact hdom x
  · obtain ⟨c, hc, hle⟩ := hdom.2 (solomonoffSemimeasure V)
      (isEnumerableSemimeasure_solomonoffSemimeasure V)
    refine ⟨min c 1, lt_min hc zero_lt_one, fun x ↦ ?_⟩
    by_cases hx : x = []
    · subst hx
      rw [solomonoffSemimeasure_nil, solomonoffSemimeasure_nil, mul_one]
      exact min_le_right c 1
    · calc min c 1 * solomonoffSemimeasure V x
          ≤ c * solomonoffSemimeasure V x :=
            mul_le_mul_of_nonneg_right (min_le_left c 1) (solomonoffSemimeasure_nonneg V x)
        _ ≤ solomonoffSemimeasure U x := hle x hx

/-- The identity monotone Turing machine `identityTM` ($U_I$) is not optimal, since on $0^n$ it
assigns mass $2^{-n} \to 0$ whereas `allZeroesTM` ($U_0$) assigns mass $1$. -/
theorem not_isOptimalTM_identityTM : ¬ IsOptimalTM identityTM := by
  intro hopt
  obtain ⟨c, hc, hle⟩ := hopt allZeroesTM
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hc)).exists
  have hbound := hle (List.replicate n false)
  rw [solomonoffSemimeasure_allZeroesTM_replicate, mul_one,
    solomonoffSemimeasure_identityTM, List.length_replicate] at hbound
  exact not_lt_of_ge hbound hn

/-- There exists a surjective monotone Turing machine that is not optimal. -/
theorem exists_isSurjectiveTM_not_isOptimalTM :
    ∃ U : MonotoneTM, IsSurjectiveTM U ∧ ¬ IsOptimalTM U :=
  ⟨identityTM, isSurjectiveTM_identityTM, not_isOptimalTM_identityTM⟩

/-- An indexed family `V : ℕ → MonotoneTM` is an *enumeration of all monotone Turing machines* if
every monotone Turing machine `M` is coding-equivalent to `V i` for some `i : ℕ`. -/
@[expose, nolint defsWithUnderscore] def IsTMEnumeration (V : ℕ → MonotoneTM) : Prop :=
  ∀ M : MonotoneTM, ∃ i : ℕ, (V i).CodingEquiv M

/-- Definitional unfolding of `IsTMEnumeration`. -/
lemma isTMEnumeration_def (V : ℕ → MonotoneTM) :
    IsTMEnumeration V = (∀ M : MonotoneTM, ∃ i : ℕ, (V i).CodingEquiv M) := by rfl

/-- Logical characterization of `IsTMEnumeration`. -/
@[simp, grind =] lemma isTMEnumeration_iff {V : ℕ → MonotoneTM} :
    IsTMEnumeration V ↔ ∀ M : MonotoneTM, ∃ i : ℕ, (V i).CodingEquiv M := Iff.rfl

/-- The canonical machine enumeration `enumMonotoneTM` satisfies `IsTMEnumeration`. -/
theorem isTMEnumeration_enumMonotoneTM : IsTMEnumeration enumMonotoneTM :=
  exists_enumMonotoneTM_codingEquiv

/-- A map `p : ℕ → List Bool` is a *prefix-free encoding* of natural numbers into binary words if it
is injective and its range `Set.range p` is prefix-free. -/
@[expose, nolint defsWithUnderscore] def IsPrefixFreeEncoding (p : ℕ → List Bool) : Prop :=
  Function.Injective p ∧ InformationTheory.IsPrefixFree (Set.range p)

/-- Definitional unfolding of `IsPrefixFreeEncoding`. -/
lemma isPrefixFreeEncoding_def (p : ℕ → List Bool) :
    IsPrefixFreeEncoding p =
      (Function.Injective p ∧ InformationTheory.IsPrefixFree (Set.range p)) := by rfl

/-- Logical characterization of `IsPrefixFreeEncoding`. -/
@[simp, grind =] lemma isPrefixFreeEncoding_iff {p : ℕ → List Bool} :
    IsPrefixFreeEncoding p ↔
      Function.Injective p ∧ InformationTheory.IsPrefixFree (Set.range p) := Iff.rfl

/-- Every codeword `p i` of a prefix-free encoding `p : ℕ → List Bool` is nonempty. -/
theorem IsPrefixFreeEncoding.ne_nil {p : ℕ → List Bool} (hp : IsPrefixFreeEncoding p) (i : ℕ) :
    p i ≠ [] := by
  intro hnil
  have hpref : p i <+: p (i + 1) := by rw [hnil]; exact List.nil_prefix
  have heq : p i = p (i + 1) := hp.2 (p i) ⟨i, rfl⟩ (p (i + 1)) ⟨i + 1, rfl⟩ hpref
  exact Nat.succ_ne_self i (hp.1 heq).symm

/-- Every codeword `p i` of a prefix-free encoding `p : ℕ → List Bool` has positive length. -/
theorem IsPrefixFreeEncoding.length_pos {p : ℕ → List Bool} (hp : IsPrefixFreeEncoding p) (i : ℕ) :
    0 < (p i).length :=
  List.length_pos_iff.mpr (hp.ne_nil i)

/-- Distinct indices `i ≠ j` under a prefix-free encoding `p` have disjoint word cylinders. -/
theorem IsPrefixFreeEncoding.disjoint_wordCylinder {p : ℕ → List Bool}
    (hp : IsPrefixFreeEncoding p) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (PiNat.wordCylinder (p i)) (PiNat.wordCylinder (p j)) := by
  rw [PiNat.disjoint_wordCylinder_iff]
  rintro (h₁ | h₂)
  · exact hne (hp.1 (hp.2 (p i) ⟨i, rfl⟩ (p j) ⟨j, rfl⟩ h₁))
  · exact hne (hp.1 (hp.2 (p j) ⟨j, rfl⟩ (p i) ⟨i, rfl⟩ h₂)).symm

/-- Canonical self-delimiting unary prefix-free encoding `i ↦ 0^i 1`
(`Computability.encodeWithIndex i [] = Computability.natAsString i ++ [true]`). -/
@[nolint defsWithUnderscore]
def unaryPrefixCode (i : ℕ) : List Bool := Computability.encodeWithIndex i []

/-- Definitional unfolding of `unaryPrefixCode`. -/
lemma unaryPrefixCode_def (i : ℕ) : unaryPrefixCode i = Computability.encodeWithIndex i [] := by rfl

/-- The length of `unaryPrefixCode i` is `i + 1`. -/
@[simp, grind =] lemma length_unaryPrefixCode (i : ℕ) : (unaryPrefixCode i).length = i + 1 := by
  simp [unaryPrefixCode]

/-- `unaryPrefixCode` (`i ↦ Computability.encodeWithIndex i []`) is a prefix-free encoding. -/
theorem isPrefixFreeEncoding_unaryPrefixCode : IsPrefixFreeEncoding unaryPrefixCode :=
  ⟨Computability.encodeWithIndex_nil_injective,
    Computability.isPrefixFree_range_encodeWithIndex_nil⟩

/-- `i ↦ Computability.encodeWithIndex i []` is a prefix-free encoding. -/
theorem isPrefixFreeEncoding_encodeWithIndex_nil :
    IsPrefixFreeEncoding (fun i ↦ Computability.encodeWithIndex i []) :=
  isPrefixFreeEncoding_unaryPrefixCode

/-- Monotone Turing machine `U` *emulates* `V` with prefix `p : List Bool` if prepending `p` to any
input `s` on `U` codes for the exact same output strings as `s` on `V`. -/
@[expose, nolint defsWithUnderscore]
def EmulatesWithPrefix (U V : MonotoneTM) (p : List Bool) : Prop :=
  ∀ s x : List Bool, U.CodesFor (p ++ s) x ↔ V.CodesFor s x

/-- Definitional unfolding of `EmulatesWithPrefix`. -/
lemma emulatesWithPrefix_def (U V : MonotoneTM) (p : List Bool) :
    EmulatesWithPrefix U V p = (∀ s x : List Bool, U.CodesFor (p ++ s) x ↔ V.CodesFor s x) := by rfl

/-- Logical characterization of `EmulatesWithPrefix`. -/
@[simp, grind =] lemma emulatesWithPrefix_iff {U V : MonotoneTM} {p : List Bool} :
    EmulatesWithPrefix U V p ↔ ∀ s x : List Bool, U.CodesFor (p ++ s) x ↔ V.CodesFor s x := Iff.rfl

/-- Emulation with prefix `p` is preserved under coding equivalence of the emulated machine. -/
theorem EmulatesWithPrefix.trans_codingEquiv {U V W : MonotoneTM} {p : List Bool}
    (hUV : EmulatesWithPrefix U V p) (hVW : V.CodingEquiv W) :
    EmulatesWithPrefix U W p :=
  fun s x ↦ (hUV s x).trans (hVW s x)

/-- If `U` emulates both `V₁` and `V₂` with the same prefix `p`, then `V₁` and `V₂` are
coding-equivalent. -/
theorem EmulatesWithPrefix.codingEquiv_of_same_prefix {U V₁ V₂ : MonotoneTM} {p : List Bool}
    (h₁ : EmulatesWithPrefix U V₁ p) (h₂ : EmulatesWithPrefix U V₂ p) :
    V₁.CodingEquiv V₂ :=
  fun s x ↦ (h₁ s x).symm.trans (h₂ s x)

private lemma prefixWord_prependWord_add (p : List Bool) (ω : ℕ → Bool) (k : ℕ) :
    Computability.prefixWord (PiNat.prependWord p ω) (p.length + k) =
      p ++ Computability.prefixWord ω k := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [Computability.getElem_prefixWord]
  rcases lt_or_ge i p.length with hlt | hge
  · rw [PiNat.prependWord_apply_of_lt hlt, List.getElem_append_left hlt]
  · rw [PiNat.prependWord_apply_of_le hge, List.getElem_append_right hge,
      Computability.getElem_prefixWord]

/-- If `U` emulates `V` with prefix `p`, then `PiNat.prependWord p ω` codes for `x` on `U` if and
only if `ω` codes for `x` on `V`. -/
theorem streamCodesFor_prependWord_iff_of_emulatesWithPrefix {U V : MonotoneTM} {p : List Bool}
    (h : EmulatesWithPrefix U V p) (ω : ℕ → Bool) (x : List Bool) :
    U.StreamCodesFor (PiNat.prependWord p ω) x ↔ V.StreamCodesFor ω x := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hle : n ≤ p.length + n := Nat.le_add_left n p.length
    have hn' := hn.of_isPrefixInput (Computability.prefixWord_isPrefix_iff.mpr hle)
    rw [prefixWord_prependWord_add p ω n] at hn'
    exact ⟨n, (h (Computability.prefixWord ω n) x).mp hn'⟩
  · refine ⟨p.length + k, ?_⟩
    rw [prefixWord_prependWord_add p ω k]
    exact (h (Computability.prefixWord ω k) x).mpr hk

private lemma setOf_streamCodesFor_inter_wordCylinder_eq_biUnion
    {U V : MonotoneTM} {p : List Bool} (h : EmulatesWithPrefix U V p) (x : List Bool) :
    {ω : ℕ → Bool | U.StreamCodesFor ω x} ∩ PiNat.wordCylinder p =
      ⋃ u ∈ (fun s ↦ p ++ s) '' V.minimalCodes x, PiNat.wordCylinder u := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop,
    exists_exists_and_eq_and]
  refine ⟨fun ⟨hU, hω⟩ ↦ ?_, fun ⟨s, hs, hω⟩ ↦ ?_⟩
  · rw [← PiNat.range_prependWord] at hω
    rcases hω with ⟨ω₁, rfl⟩
    have hV : V.StreamCodesFor ω₁ x :=
      (streamCodesFor_prependWord_iff_of_emulatesWithPrefix h ω₁ x).mp hU
    have hmem : ω₁ ∈ ⋃ s ∈ V.minimalCodes x, PiNat.wordCylinder s := by
      rw [← V.setOf_streamCodesFor_eq_biUnion_minimalCodes x]; exact hV
    rcases Set.mem_iUnion₂.mp hmem with ⟨s, hs, hω₂⟩
    rw [← PiNat.range_prependWord] at hω₂
    rcases hω₂ with ⟨ω₂, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [← PiNat.range_prependWord]
    exact ⟨ω₂, PiNat.prependWord_append p s ω₂⟩
  · rw [← PiNat.range_prependWord] at hω
    rcases hω with ⟨ω₂, rfl⟩
    rw [PiNat.prependWord_append]
    have hV : V.StreamCodesFor (PiNat.prependWord s ω₂) x := by
      change PiNat.prependWord s ω₂ ∈ {ω' : ℕ → Bool | V.StreamCodesFor ω' x}
      rw [V.setOf_streamCodesFor_eq_biUnion_minimalCodes x]
      exact Set.mem_iUnion₂.mpr ⟨s, hs, PiNat.prependWord_mem_wordCylinder s ω₂⟩
    exact ⟨(streamCodesFor_prependWord_iff_of_emulatesWithPrefix h _ x).mpr hV,
      PiNat.prependWord_mem_wordCylinder p _⟩

private lemma isPrefixFree_image_append {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) (p : List Bool) :
    InformationTheory.IsPrefixFree ((fun s ↦ p ++ s) '' S) := by
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hpref
  rw [List.prefix_append_right_inj] at hpref
  rw [hS s₁ hs₁ s₂ hs₂ hpref]

/-- If `U` emulates `V` with prefix `p`, the fair-coin measure of streams in `PiNat.wordCylinder p`
coding for `x` on `U` equals `2⁻¹ ^ p.length * solomonoffSemimeasure V x`. -/
theorem fairCoinMeasure_real_streamCodesFor_inter_wordCylinder
    {U V : MonotoneTM} {p : List Bool} (h : EmulatesWithPrefix U V p) (x : List Bool) :
    Computability.fairCoinMeasure.real
        ({ω : ℕ → Bool | U.StreamCodesFor ω x} ∩ PiNat.wordCylinder p) =
      (2 : ℝ)⁻¹ ^ p.length * solomonoffSemimeasure V x := by
  let S' : Set (List Bool) := (fun s ↦ p ++ s) '' V.minimalCodes x
  have hpf : InformationTheory.IsPrefixFree S' :=
    isPrefixFree_image_append (V.isPrefixFree_minimalCodes x) p
  rw [MeasureTheory.measureReal_def,
    setOf_streamCodesFor_inter_wordCylinder_eq_biUnion h x,
    Computability.fairCoinMeasure_biUnion_of_isPrefixFree hpf,
    ENNReal.tsum_toReal_eq (fun _ ↦ by finiteness)]
  have hcongr : (fun u : S' ↦ ((2 : ℝ≥0∞)⁻¹ ^ u.1.length).toReal) =
      fun u : S' ↦ (2 : ℝ)⁻¹ ^ u.1.length := by
    funext u; rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [hcongr, ← (Equiv.Set.image (fun s ↦ p ++ s) (V.minimalCodes x)
      (List.append_right_injective p)).tsum_eq,
    solomonoffSemimeasure_eq_tsum_minimalCodes, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [Equiv.Set.image_apply, List.length_append, pow_add]

/-- If `U` emulates `V` with prefix `p`, then `2⁻¹ ^ p.length * solomonoffSemimeasure V x ≤
solomonoffSemimeasure U x` for every binary string `x`. -/
theorem two_inv_pow_mul_solomonoffSemimeasure_le_of_emulatesWithPrefix
    {U V : MonotoneTM} {p : List Bool} (h : EmulatesWithPrefix U V p) (x : List Bool) :
    (2 : ℝ)⁻¹ ^ p.length * solomonoffSemimeasure V x ≤ solomonoffSemimeasure U x := by
  rw [← fairCoinMeasure_real_streamCodesFor_inter_wordCylinder h x, solomonoffSemimeasure_def]
  exact MeasureTheory.measureReal_mono Set.inter_subset_left (by finiteness)

/-- If `U` emulates `V₁` with prefix `p₁` and `V₂` with prefix `p₂` where `PiNat.wordCylinder p₁`
and `PiNat.wordCylinder p₂` are disjoint, the sum of their weighted Solomonoff semimeasures is
bounded above by `solomonoffSemimeasure U x`. -/
theorem add_two_inv_pow_mul_solomonoffSemimeasure_le_of_disjoint
    {U V₁ V₂ : MonotoneTM} {p₁ p₂ : List Bool}
    (h₁ : EmulatesWithPrefix U V₁ p₁) (h₂ : EmulatesWithPrefix U V₂ p₂)
    (hdisj : Disjoint (PiNat.wordCylinder p₁) (PiNat.wordCylinder p₂)) (x : List Bool) :
    (2 : ℝ)⁻¹ ^ p₁.length * solomonoffSemimeasure V₁ x +
      (2 : ℝ)⁻¹ ^ p₂.length * solomonoffSemimeasure V₂ x ≤ solomonoffSemimeasure U x := by
  rw [← fairCoinMeasure_real_streamCodesFor_inter_wordCylinder h₁ x,
    ← fairCoinMeasure_real_streamCodesFor_inter_wordCylinder h₂ x,
    ← MeasureTheory.measureReal_union
      (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
      ((U.measurableSet_setOf_streamCodesFor x).inter (PiNat.measurableSet_wordCylinder p₂)),
    solomonoffSemimeasure_def]
  exact MeasureTheory.measureReal_mono
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left) (by finiteness)

/-- A monotone Turing machine `U` is *universal by adjunction* (a *UTM*) if there exist an
enumeration `V : ℕ → MonotoneTM` of all monotone Turing machines and a prefix-free encoding
`p : ℕ → List Bool` such that `U` emulates `V i` with prefix `p i` for every `i : ℕ`. -/
@[expose, nolint defsWithUnderscore]
def IsUniversalByAdjunction (U : MonotoneTM) : Prop :=
  ∃ (V : ℕ → MonotoneTM) (p : ℕ → List Bool),
    IsTMEnumeration V ∧ IsPrefixFreeEncoding p ∧ ∀ i : ℕ, EmulatesWithPrefix U (V i) (p i)

/-- Definitional unfolding of `IsUniversalByAdjunction`. -/
lemma isUniversalByAdjunction_def (U : MonotoneTM) :
    IsUniversalByAdjunction U = (∃ (V : ℕ → MonotoneTM) (p : ℕ → List Bool),
      IsTMEnumeration V ∧ IsPrefixFreeEncoding p ∧
        ∀ i : ℕ, EmulatesWithPrefix U (V i) (p i)) := by rfl

/-- Logical characterization of `IsUniversalByAdjunction`. -/
@[simp, grind =] lemma isUniversalByAdjunction_iff {U : MonotoneTM} :
    IsUniversalByAdjunction U ↔ ∃ (V : ℕ → MonotoneTM) (p : ℕ → List Bool),
      IsTMEnumeration V ∧ IsPrefixFreeEncoding p ∧ ∀ i : ℕ, EmulatesWithPrefix U (V i) (p i) :=
  Iff.rfl

/-- A monotone Turing machine `U` is a *strict Wood et al. UTM* if it is universal by adjunction via
`(V, p)` and produces no nonempty output on any input `s` that does not begin with some `p i`. -/
@[expose, nolint defsWithUnderscore] def IsStrictWoodUTM (U : MonotoneTM) : Prop :=
  ∃ (V : ℕ → MonotoneTM) (p : ℕ → List Bool),
    IsTMEnumeration V ∧ IsPrefixFreeEncoding p ∧ (∀ i : ℕ, EmulatesWithPrefix U (V i) (p i)) ∧
      ∀ s x : List Bool, x ≠ [] → U.CodesFor s x → ∃ i : ℕ, p i <+: s

/-- Definitional unfolding of `IsStrictWoodUTM`. -/
lemma isStrictWoodUTM_def (U : MonotoneTM) :
    IsStrictWoodUTM U = (∃ (V : ℕ → MonotoneTM) (p : ℕ → List Bool),
      IsTMEnumeration V ∧ IsPrefixFreeEncoding p ∧ (∀ i : ℕ, EmulatesWithPrefix U (V i) (p i)) ∧
        ∀ s x : List Bool, x ≠ [] → U.CodesFor s x → ∃ i : ℕ, p i <+: s) := by rfl

/-- Logical characterization of `IsStrictWoodUTM`. -/
@[simp, grind =] lemma isStrictWoodUTM_iff {U : MonotoneTM} :
    IsStrictWoodUTM U ↔ ∃ (V : ℕ → MonotoneTM) (p : ℕ → List Bool),
      IsTMEnumeration V ∧ IsPrefixFreeEncoding p ∧ (∀ i : ℕ, EmulatesWithPrefix U (V i) (p i)) ∧
        ∀ s x : List Bool, x ≠ [] → U.CodesFor s x → ∃ i : ℕ, p i <+: s := Iff.rfl

/-- Every strict Wood et al. UTM is universal by adjunction. -/
theorem IsStrictWoodUTM.isUniversalByAdjunction {U : MonotoneTM} (hU : IsStrictWoodUTM U) :
    IsUniversalByAdjunction U := by
  rcases hU with ⟨V, p, hV, hp, hem, -⟩
  exact ⟨V, p, hV, hp, hem⟩

/-- Composing emulation prefixes: if `U` emulates `V` with prefix `p` and `V` emulates `W` with
prefix `q`, then `U` emulates `W` with prefix `p ++ q`. -/
theorem EmulatesWithPrefix.append {U V W : MonotoneTM} {p q : List Bool}
    (hUV : EmulatesWithPrefix U V p) (hVW : EmulatesWithPrefix V W q) :
    EmulatesWithPrefix U W (p ++ q) := fun s x ↦ by
  rw [List.append_assoc, hUV (q ++ s) x, hVW s x]

/-- **Section 2.2 (line 107)**: For any monotone Turing machine `U` universal by adjunction and any
monotone Turing machine `M`, there are infinitely many finite prefixes `w : List Bool` with which
`U` emulates `M`. -/
theorem infinite_emulatesWithPrefix_of_isUniversalByAdjunction
    {U : MonotoneTM} (hU : IsUniversalByAdjunction U) (M : MonotoneTM) :
    {w : List Bool | EmulatesWithPrefix U M w}.Infinite := by
  rcases hU with ⟨V, p, hV, hp, hem⟩
  obtain ⟨iU, hiU⟩ := hV U
  obtain ⟨iM, hiM⟩ := hV M
  have hUU : EmulatesWithPrefix U U (p iU) := (hem iU).trans_codingEquiv hiU
  have hUM : EmulatesWithPrefix U M (p iM) := (hem iM).trans_codingEquiv hiM
  have hlenU : 0 < (p iU).length := hp.length_pos iU
  let f : ℕ → List Bool := fun n ↦ (List.replicate n (p iU)).flatten ++ p iM
  have hf_mem : ∀ n : ℕ, EmulatesWithPrefix U M (f n) := by
    intro n
    induction n with
    | zero => simpa [f] using hUM
    | succ n ih =>
      have heq : f (n + 1) = p iU ++ f n := by
        simp [f, List.replicate_succ, List.append_assoc]
      rw [heq]
      exact hUU.append ih
  have hf_inj : Function.Injective f := by
    intro m n hEq
    have hlen := congr_arg List.length hEq
    simp only [f, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hlen
    exact mul_right_cancel₀ hlenU.ne' (Nat.add_right_cancel hlen)
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- Step-output function of `utmOfEnum V`, dispatching on `Computability.decodeWithIndex s` to
`(V i).stepOutput t r` (or `[]` when `decodeWithIndex s = none`). -/
@[nolint defsWithUnderscore]
def utmOfEnumStepOutput (V : ℕ → MonotoneTM) (t : ℕ) (s : List Bool) : List Bool :=
  Option.casesOn (Computability.decodeWithIndex s) [] fun p ↦ (V p.1).stepOutput t p.2

/-- Joint computability of `utmOfEnumStepOutput V` from uniform computability of `V`. -/
lemma computable_utmOfEnumStepOutput (V : ℕ → MonotoneTM)
    (hV : Computable (fun q : (ℕ × ℕ) × List Bool ↦ (V q.1.1).stepOutput q.1.2 q.2)) :
    Computable₂ (utmOfEnumStepOutput V) := by
  have hdec : Computable (fun q : ℕ × List Bool ↦ Computability.decodeWithIndex q.2) :=
    Computability.primrec_decodeWithIndex.to_comp.comp Computable.snd
  have hsome : Computable (fun r : (ℕ × List Bool) × (ℕ × List Bool) ↦
      (V r.2.1).stepOutput r.1.1 r.2.2) :=
    hV.comp (((Computable.fst.comp Computable.snd).pair
      (Computable.fst.comp Computable.fst)).pair (Computable.snd.comp Computable.snd))
  exact (Computable.option_casesOn hdec (Computable.const ([] : List Bool)) hsome.to₂).to₂

/-- Universal monotone Turing machine constructed from a uniformly computable family
`V : ℕ → MonotoneTM` by parsing the unary self-delimiting prefix `0^i 1` via
`Computability.decodeWithIndex`. -/
@[nolint defsWithUnderscore] def utmOfEnum (V : ℕ → MonotoneTM)
    (hV : Computable (fun q : (ℕ × ℕ) × List Bool ↦ (V q.1.1).stepOutput q.1.2 q.2)) :
    MonotoneTM where
  stepOutput := utmOfEnumStepOutput V
  computable_stepOutput := computable_utmOfEnumStepOutput V hV
  stepOutput_zero s := by
    dsimp only [utmOfEnumStepOutput]
    rcases Computability.decodeWithIndex s with _ | ⟨i, r⟩
    · rfl
    · exact (V i).stepOutput_zero r
  stepOutput_mono t₁ t₂ s₁ s₂ ht hs := by
    dsimp only [utmOfEnumStepOutput]
    rcases h₁ : Computability.decodeWithIndex s₁ with _ | ⟨i, r₁⟩
    · exact List.nil_prefix
    · obtain rfl := Computability.decodeWithIndex_eq_some_iff.mp h₁
      rcases hs with ⟨u, rfl⟩
      have h₂ : Computability.decodeWithIndex (Computability.encodeWithIndex i r₁ ++ u) =
          some (i, r₁ ++ u) := by
        rw [← Computability.encodeWithIndex_nil_append, List.append_assoc,
          Computability.encodeWithIndex_nil_append, Computability.decodeWithIndex_encodeWithIndex]
      rw [h₂]
      exact (V i).stepOutput_mono ht (List.prefix_append r₁ u)

/-- Step-output projection for `utmOfEnum`. -/
@[simp] lemma utmOfEnum_stepOutput (V : ℕ → MonotoneTM)
    (hV : Computable (fun q : (ℕ × ℕ) × List Bool ↦ (V q.1.1).stepOutput q.1.2 q.2))
    (t : ℕ) (s : List Bool) :
    (utmOfEnum V hV).stepOutput t s = utmOfEnumStepOutput V t s := by rfl

private lemma utmOfEnumStepOutput_encodeWithIndex (V : ℕ → MonotoneTM)
    (t : ℕ) (i : ℕ) (s : List Bool) :
    utmOfEnumStepOutput V t (Computability.encodeWithIndex i [] ++ s) =
      (V i).stepOutput t s := by
  dsimp only [utmOfEnumStepOutput]
  rw [Computability.encodeWithIndex_nil_append, Computability.decodeWithIndex_encodeWithIndex]

/-- `utmOfEnum V hV` emulates `V i` with prefix `Computability.encodeWithIndex i []` ($0^i 1$). -/
theorem utmOfEnum_emulatesWithPrefix (V : ℕ → MonotoneTM)
    (hV : Computable (fun q : (ℕ × ℕ) × List Bool ↦ (V q.1.1).stepOutput q.1.2 q.2)) (i : ℕ) :
    EmulatesWithPrefix (utmOfEnum V hV) (V i) (Computability.encodeWithIndex i []) := by
  intro s x
  simp only [codesFor_iff, utmOfEnum_stepOutput, utmOfEnumStepOutput_encodeWithIndex]

/-- Whenever `V` is an enumeration of all monotone Turing machines, `utmOfEnum V hV` is a strict
Wood et al. UTM. -/
theorem isStrictWoodUTM_utmOfEnum {V : ℕ → MonotoneTM}
    (hV_comp : Computable (fun q : (ℕ × ℕ) × List Bool ↦ (V q.1.1).stepOutput q.1.2 q.2))
    (hV_enum : IsTMEnumeration V) :
    IsStrictWoodUTM (utmOfEnum V hV_comp) := by
  refine ⟨V, fun i ↦ Computability.encodeWithIndex i [], hV_enum,
    isPrefixFreeEncoding_encodeWithIndex_nil, utmOfEnum_emulatesWithPrefix V hV_comp,
    fun s x hx ⟨t, ht⟩ ↦ ?_⟩
  dsimp only [utmOfEnum, utmOfEnumStepOutput] at ht
  rcases hd : Computability.decodeWithIndex s with _ | ⟨i, r⟩
  · rw [hd, List.prefix_nil] at ht; exact (hx ht).elim
  · obtain rfl := Computability.decodeWithIndex_eq_some_iff.mp hd
    exact ⟨i, r, Computability.encodeWithIndex_nil_append i r⟩

/-- On every nonempty binary string `x ≠ []`, the Solomonoff semimeasure of `utmOfEnum V hV` equals
the geometric mixture `semimeasureMixture (fun i ↦ solomonoffSemimeasure (V i)) geomWeight x`. -/
theorem solomonoffSemimeasure_utmOfEnum_of_ne_nil (V : ℕ → MonotoneTM)
    (hV : Computable (fun q : (ℕ × ℕ) × List Bool ↦ (V q.1.1).stepOutput q.1.2 q.2))
    {x : List Bool} (hx : x ≠ []) :
    solomonoffSemimeasure (utmOfEnum V hV) x =
      semimeasureMixture (fun i ↦ solomonoffSemimeasure (V i)) geomWeight x := by
  let U := utmOfEnum V hV
  let A (i : ℕ) : Set (ℕ → Bool) :=
    {ω : ℕ → Bool | U.StreamCodesFor ω x} ∩ PiNat.wordCylinder (Computability.encodeWithIndex i [])
  have hUnion : {ω : ℕ → Bool | U.StreamCodesFor ω x} = ⋃ i : ℕ, A i := by
    refine Set.Subset.antisymm (fun ω ⟨n, t, ht⟩ ↦ ?_)
      (Set.iUnion_subset fun i ↦ Set.inter_subset_left)
    have hstep := ht
    dsimp only [U, utmOfEnum, utmOfEnumStepOutput] at hstep
    rcases hd : Computability.decodeWithIndex (Computability.prefixWord ω n) with _ | ⟨i, r⟩
    · rw [hd, List.prefix_nil] at hstep; exact (hx hstep).elim
    · have heq := Computability.decodeWithIndex_eq_some_iff.mp hd
      have hpref : Computability.encodeWithIndex i [] <+: Computability.prefixWord ω n :=
        ⟨r, by rw [Computability.encodeWithIndex_nil_append, ← heq]⟩
      have hlen : (Computability.encodeWithIndex i []).length ≤ n := by
        simpa using hpref.length_le
      exact Set.mem_iUnion.mpr ⟨i, ⟨n, t, ht⟩,
        (Computability.mem_wordCylinder_iff_isPrefix hlen).mpr hpref⟩
  have hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := fun i j hne ↦
    (isPrefixFreeEncoding_encodeWithIndex_nil.disjoint_wordCylinder hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas (i : ℕ) : MeasurableSet (A i) :=
    (U.measurableSet_setOf_streamCodesFor x).inter (PiNat.measurableSet_wordCylinder _)
  rw [solomonoffSemimeasure_def, MeasureTheory.measureReal_def, hUnion,
    MeasureTheory.measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq (fun _ ↦ by finiteness), semimeasureMixture_def]
  refine tsum_congr fun i ↦ ?_
  rw [← MeasureTheory.measureReal_def,
    fairCoinMeasure_real_streamCodesFor_inter_wordCylinder
      (utmOfEnum_emulatesWithPrefix V hV i) x,
    Computability.length_encodeWithIndex, List.length_nil, Nat.add_zero, geomWeight_def]

/-- The canonical universal monotone Turing machine `canonicalUTM`, dispatching on
`Computability.decodeWithIndex s` to `enumMonotoneTM`. -/
@[nolint defsWithUnderscore] def canonicalUTM : MonotoneTM :=
  utmOfEnum enumMonotoneTM computable_enumMonotoneTM_stepOutput

/-- `canonicalUTM` emulates `enumMonotoneTM i` with prefix `Computability.encodeWithIndex i []`. -/
theorem canonicalUTM_emulatesWithPrefix (i : ℕ) :
    EmulatesWithPrefix canonicalUTM (enumMonotoneTM i) (Computability.encodeWithIndex i []) :=
  utmOfEnum_emulatesWithPrefix enumMonotoneTM computable_enumMonotoneTM_stepOutput i

/-- `canonicalUTM` is a strict Wood et al. UTM. -/
theorem isStrictWoodUTM_canonicalUTM : IsStrictWoodUTM canonicalUTM :=
  isStrictWoodUTM_utmOfEnum computable_enumMonotoneTM_stepOutput isTMEnumeration_enumMonotoneTM

/-- `canonicalUTM` is universal by adjunction. -/
theorem isUniversalByAdjunction_canonicalUTM : IsUniversalByAdjunction canonicalUTM :=
  isStrictWoodUTM_canonicalUTM.isUniversalByAdjunction

/-! ### Part 3: Wood et al. Lemma 10, Lemmas 2.1 & 2.3, and Section 2.3 Error Bounds -/

/-- Shifted monotone Turing machine `shiftTM U q`, running `U` on input `q ++ s`. -/
@[expose, nolint defsWithUnderscore] def shiftTM (U : MonotoneTM) (q : List Bool) : MonotoneTM where
  stepOutput t s := U.stepOutput t (q ++ s)
  computable_stepOutput :=
    (U.computable_stepOutput.comp Computable.fst
      ((Primrec.list_append.comp (Primrec.const q) Primrec.snd).to_comp)).to₂
  stepOutput_zero s := U.stepOutput_zero (q ++ s)
  stepOutput_mono _ _ _ _ ht hs := by
    rcases hs with ⟨u, rfl⟩
    exact U.stepOutput_mono ht ⟨u, by simp⟩

/-- Every monotone Turing machine `U` emulates `shiftTM U q` with prefix `q`. -/
theorem emulatesWithPrefix_shiftTM (U : MonotoneTM) (q : List Bool) :
    EmulatesWithPrefix U (shiftTM U q) q :=
  fun s x ↦ (Iff.rfl : U.CodesFor (q ++ s) x ↔ (shiftTM U q).CodesFor s x)

private lemma solomonoffSemimeasure_eq_sum_stringsOfLength (U : MonotoneTM) (m : ℕ)
    (x : List Bool) :
    solomonoffSemimeasure U x =
      ∑ q ∈ Computability.stringsOfLength m,
        (2 : ℝ)⁻¹ ^ m * solomonoffSemimeasure (shiftTM U q) x := by
  let A := {ω : ℕ → Bool | U.StreamCodesFor ω x}
  have hUnion : A = ⋃ q ∈ Computability.stringsOfLength m, (A ∩ PiNat.wordCylinder q) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Computability.mem_stringsOfLength, exists_prop]
    exact ⟨fun hω ↦ ⟨Computability.prefixWord ω m, Computability.length_prefixWord ω m, hω,
        Computability.prefixWord_self_mem_wordCylinder ω m⟩,
      fun ⟨_, _, hω, _⟩ ↦ hω⟩
  have hdisj : Set.Pairwise (Computability.stringsOfLength m : Set (List Bool))
      (fun q₁ q₂ ↦ Disjoint (A ∩ PiNat.wordCylinder q₁) (A ∩ PiNat.wordCylinder q₂)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hpf := InformationTheory.IsPrefixFree.of_length_eq m
      (S := (Computability.stringsOfLength m : Set (List Bool)))
      (fun q hq ↦ Computability.mem_stringsOfLength.mp hq)
    refine (PiNat.disjoint_wordCylinder_iff.mpr fun h ↦ ?_).mono
      Set.inter_subset_right Set.inter_subset_right
    exact h.elim (fun h1 ↦ hne (hpf q₁ hq₁ q₂ hq₂ h1))
      (fun h2 ↦ hne (hpf q₂ hq₂ q₁ hq₁ h2).symm)
  have hmeas : ∀ q ∈ Computability.stringsOfLength m,
      MeasurableSet (A ∩ PiNat.wordCylinder q) := fun q _ ↦
    (U.measurableSet_setOf_streamCodesFor x).inter (PiNat.measurableSet_wordCylinder q)
  change Computability.fairCoinMeasure.real A = _
  rw [hUnion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [fairCoinMeasure_real_streamCodesFor_inter_wordCylinder (emulatesWithPrefix_shiftTM U q) x,
    Computability.mem_stringsOfLength.mp hq]

private lemma isLeftCE_finset_sum {ι : Type*} (F : Finset ι) (f : ι → List Bool → ℝ)
    (hf : ∀ i ∈ F, Computability.IsLeftCE (f i)) :
    Computability.IsLeftCE (fun x : List Bool ↦ ∑ i ∈ F, f i x) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa using (Computability.isLeftCEReal_ratCast 0).isLeftCE_const
  | @insert a F ha ih =>
    have hsum : (fun x : List Bool ↦ ∑ i ∈ insert a F, f i x) =
        fun x : List Bool ↦ f a x + ∑ i ∈ F, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a F)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Wood et al. (2013) Lemma 10**: For every monotone Turing machine `U` that is universal by
adjunction, `solomonoffSemimeasure U` belongs to `universalMixtureClassNonempty`. -/
theorem solomonoffSemimeasure_mem_universalMixtureClassNonempty_of_isUniversalByAdjunction
    {U : MonotoneTM} (hU : IsUniversalByAdjunction U) :
    solomonoffSemimeasure U ∈ universalMixtureClassNonempty := by
  rcases hU with ⟨V, p, hV, hp, hem⟩
  obtain ⟨M_ξ, hM_ξ⟩ := exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty
    isEnumerableSemimeasure_canonicalUniversalMixture
  obtain ⟨i₀, hi₀⟩ := hV M_ξ
  let p₀ := p i₀
  let m := p₀.length
  have hm_pos : 0 < m := hp.length_pos i₀
  have hp₀_mem : p₀ ∈ Computability.stringsOfLength m :=
    Computability.mem_stringsOfLength.mpr rfl
  let F : Finset (List Bool) := (Computability.stringsOfLength m).erase p₀
  have hF_card : F.card = 2 ^ m - 1 := by
    rw [Finset.card_erase_of_mem hp₀_mem, Computability.card_stringsOfLength]
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hm_pos
  have hF_pos : 0 < F.card := by omega
  have hF_pos_rat : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.mpr hF_pos
  have hF_pos_real : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_pos
  let μ_rem (x : List Bool) : ℝ :=
    (((F.card : ℚ)⁻¹ : ℚ) : ℝ) * ∑ q ∈ F, solomonoffSemimeasure (shiftTM U q) x
  have hμ_rem_sem : IsSemimeasure μ_rem := by
    refine ⟨fun x ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun q _ ↦ solomonoffSemimeasure_nonneg _ x), ?_, fun x ↦ ?_⟩
    · dsimp only [μ_rem]
      simp only [solomonoffSemimeasure_nil, Finset.sum_const, nsmul_eq_mul, mul_one,
        Rat.cast_inv, Rat.cast_natCast]
      rw [inv_mul_cancel₀ hF_pos_real.ne']
    · dsimp only [μ_rem]
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun q _ ↦ solomonoffSemimeasure_step_le (shiftTM U q) x)
        (by positivity)
  have hμ_rem_ce : Computability.IsLeftCE μ_rem :=
    (isLeftCE_finset_sum F (fun q ↦ solomonoffSemimeasure (shiftTM U q))
      (fun q _ ↦ isLeftCE_solomonoffSemimeasure (shiftTM U q))).rat_mul_of_pos
      (inv_pos.mpr hF_pos_rat)
  obtain ⟨e, he⟩ := exists_enumSemimeasure_eq ⟨hμ_rem_sem, hμ_rem_ce⟩
  rw [mem_universalMixtureClassNonempty_iff_normalizeRoot
    (isEnumerableSemimeasure_solomonoffSemimeasure U)]
  refine ⟨canonicalUMEnum (Nat.pair e (m - 1)),
    isUniversalMixtureEnum_canonicalUMEnum.2.1 (Nat.pair e (m - 1)), fun x hx ↦ ?_⟩
  have hm_eq : (Nat.pair e (m - 1)).unpair.2 + 1 = m := by
    rw [Nat.unpair_pair]; omega
  rw [canonicalUMEnum_def, hm_eq, Nat.unpair_pair, he x]
  have hshift_eq : solomonoffSemimeasure (shiftTM U p₀) x = canonicalUniversalMixture x := by
    have hce : (shiftTM U p₀).CodingEquiv M_ξ :=
      ((emulatesWithPrefix_shiftTM U p₀).codingEquiv_of_same_prefix (hem i₀)).trans hi₀
    rw [congr_fun (solomonoffSemimeasure_eq_of_codingEquiv hce) x, hM_ξ x hx]
  rw [solomonoffSemimeasure_eq_sum_stringsOfLength U m x,
    ← Finset.add_sum_erase _ _ hp₀_mem, hshift_eq]
  change (2 : ℝ)⁻¹ ^ m * canonicalUniversalMixture x +
      (∑ q ∈ F, (2 : ℝ)⁻¹ ^ m * solomonoffSemimeasure (shiftTM U q) x) =
    ((1 - (2 : ℚ)⁻¹ ^ m : ℚ) : ℝ) *
      ((((F.card : ℚ)⁻¹ : ℚ) : ℝ) * ∑ q ∈ F, solomonoffSemimeasure (shiftTM U q) x) +
      (((2 : ℚ)⁻¹ ^ m : ℚ) : ℝ) * canonicalUniversalMixture x
  rw [← Finset.mul_sum]
  have hcoeff : ((1 - (2 : ℚ)⁻¹ ^ m : ℚ) : ℝ) * (((F.card : ℚ)⁻¹ : ℚ) : ℝ) = (2 : ℝ)⁻¹ ^ m := by
    have hcard_real : (F.card : ℝ) = (2 : ℝ) ^ m - 1 := by
      rw [hF_card, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h1 : (1 : ℝ) - (2 : ℝ)⁻¹ ^ m = (F.card : ℝ) * (2 : ℝ)⁻¹ ^ m := by
      rw [hcard_real, sub_mul, one_mul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    push_cast
    rw [h1, mul_right_comm, mul_inv_cancel₀ hF_pos_real.ne', one_mul]
  rw [← mul_assoc, hcoeff, add_comm]
  push_cast
  rfl

/-- **Lemma 2.1**: There exists an optimal monotone Turing machine
that is not universal by adjunction. -/
theorem exists_isOptimalTM_not_isUniversalByAdjunction :
    ∃ U : MonotoneTM, IsOptimalTM U ∧ ¬ IsUniversalByAdjunction U := by
  obtain ⟨U, hU⟩ := exists_monotoneTM_solomonoffSemimeasure_eq_of_nil_eq_one
    isEnumerableSemimeasure_dominantNonMixtureSemimeasure dominantNonMixtureSemimeasure_nil
  refine ⟨U, ?_, fun hutm ↦ ?_⟩
  · rw [isOptimalTM_iff_isUniversallyDominantSemimeasure, hU]
    exact isUniversallyDominantSemimeasure_dominantNonMixtureSemimeasure
  · have hmem :=
      solomonoffSemimeasure_mem_universalMixtureClassNonempty_of_isUniversalByAdjunction hutm
    rw [hU] at hmem
    exact not_mem_universalMixtureClassNonempty_dominantNonMixtureSemimeasure hmem

/-- Monotone Turing machine `tailIdentityTM` that ignores the first input bit and copies `s.tail`.
Used to witness a second surjective machine not coding-equivalent to `identityTM`. -/
private def tailIdentityTM : MonotoneTM where
  stepOutput t s := s.tail.take t
  computable_stepOutput :=
    (Primrec.list_take.comp Primrec.fst (Primrec.list_tail.comp Primrec.snd)).to_comp.to₂
  stepOutput_zero _ := rfl
  stepOutput_mono t₁ t₂ s₁ s₂ ht hs := by
    rcases s₁ with _ | ⟨b, r₁⟩
    · simp
    · rcases hs with ⟨u, rfl⟩
      exact identityTM.stepOutput_mono ht ⟨u, rfl⟩

@[simp] private lemma tailIdentityTM_stepOutput (t : ℕ) (s : List Bool) :
    tailIdentityTM.stepOutput t s = s.tail.take t := by rfl

private lemma isSurjectiveTM_tailIdentityTM : IsSurjectiveTM tailIdentityTM := by
  intro x
  refine ⟨false :: x, x.length, ?_⟩
  simp

private lemma not_codingEquiv_identityTM_tailIdentityTM :
    ¬ identityTM.CodingEquiv tailIdentityTM := by
  intro h
  have h1 : identityTM.CodesFor [false] [false] :=
    identityTM_codesFor_iff.mpr (List.prefix_refl [false])
  rcases (h [false] [false]).mp h1 with ⟨t, ht⟩
  simp at ht

/-- Strict dominance inequality for UTMs (Section 2.2 line 154 and Section 2.3 line 173): for every
`U` universal by adjunction and every `M : MonotoneTM`, there exists a prefix `p : List Bool` such
that `U` emulates `M` with prefix `p` and `(2 : ℝ)⁻¹ ^ p.length * solomonoffSemimeasure M x <
solomonoffSemimeasure U x` for all `x : List Bool`. -/
theorem two_inv_pow_mul_lt_solomonoffSemimeasure_of_isUniversalByAdjunction
    {U : MonotoneTM} (hU : IsUniversalByAdjunction U) (M : MonotoneTM) :
    ∃ p : List Bool, EmulatesWithPrefix U M p ∧
      ∀ x : List Bool, (2 : ℝ)⁻¹ ^ p.length * solomonoffSemimeasure M x <
        solomonoffSemimeasure U x := by
  rcases hU with ⟨V, p, hV, hp, hem⟩
  obtain ⟨i, hi⟩ := hV M
  obtain ⟨j₁, hj₁⟩ := hV identityTM
  obtain ⟨j₂, hj₂⟩ := hV tailIdentityTM
  have hne : j₁ ≠ i ∨ j₂ ≠ i := by
    by_contra! hboth
    rcases hboth with ⟨rfl, rfl⟩
    exact not_codingEquiv_identityTM_tailIdentityTM (hj₁.symm.trans hj₂)
  obtain ⟨j, hji, hsurj⟩ : ∃ j : ℕ, j ≠ i ∧ IsSurjectiveTM (V j) := by
    rcases hne with h₁ | h₂
    · exact ⟨j₁, h₁, isSurjectiveTM_identityTM.of_codingEquiv hj₁.symm⟩
    · exact ⟨j₂, h₂, isSurjectiveTM_tailIdentityTM.of_codingEquiv hj₂.symm⟩
  have hemM : EmulatesWithPrefix U M (p i) := (hem i).trans_codingEquiv hi
  refine ⟨p i, hemM, fun x ↦ ?_⟩
  have hle := add_two_inv_pow_mul_solomonoffSemimeasure_le_of_disjoint
    hemM (hem j) (hp.disjoint_wordCylinder hji.symm) x
  have hpos : 0 < (2 : ℝ)⁻¹ ^ (p j).length * solomonoffSemimeasure (V j) x :=
    mul_pos (by positivity) (isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp hsurj x)
  linarith

/-- Every monotone Turing machine that is universal by adjunction is optimal. -/
theorem IsUniversalByAdjunction.isOptimalTM {U : MonotoneTM} (hU : IsUniversalByAdjunction U) :
    IsOptimalTM U := by
  intro V
  obtain ⟨p, -, hlt⟩ := two_inv_pow_mul_lt_solomonoffSemimeasure_of_isUniversalByAdjunction hU V
  exact ⟨(2 : ℝ)⁻¹ ^ p.length, by positivity, fun x ↦ (hlt x).le⟩

/-- Every optimal monotone Turing machine is surjective. -/
theorem IsOptimalTM.isSurjectiveTM {U : MonotoneTM} (hU : IsOptimalTM U) :
    IsSurjectiveTM U := by
  rw [isSurjectiveTM_iff_solomonoffSemimeasure_pos]
  obtain ⟨c, hc, hle⟩ := hU identityTM
  intro x
  have hpos : 0 < solomonoffSemimeasure identityTM x :=
    isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp isSurjectiveTM_identityTM x
  exact (mul_pos hc hpos).trans_le (hle x)

/-- **Lemma 2.3 (first strict inclusion $A \subsetneq O$)**: The
set of universal-by-adjunction monotone Turing machines is a strict subset of the set of optimal
monotone Turing machines. -/
theorem setOf_isUniversalByAdjunction_ssubset_isOptimalTM :
    {U : MonotoneTM | IsUniversalByAdjunction U} ⊂ {U : MonotoneTM | IsOptimalTM U} := by
  have hsub : {U : MonotoneTM | IsUniversalByAdjunction U} ⊆ {U : MonotoneTM | IsOptimalTM U} :=
    fun _ h ↦ IsUniversalByAdjunction.isOptimalTM h
  rw [Set.ssubset_iff_of_subset hsub]
  obtain ⟨U, hopt, hnot⟩ := exists_isOptimalTM_not_isUniversalByAdjunction
  exact ⟨U, hopt, hnot⟩

/-- **Lemma 2.3 (second strict inclusion $O \subsetneq S$)**: The
set of optimal monotone Turing machines is a strict subset of the set of surjective monotone
Turing machines. -/
theorem setOf_isOptimalTM_ssubset_isSurjectiveTM :
    {U : MonotoneTM | IsOptimalTM U} ⊂ {U : MonotoneTM | IsSurjectiveTM U} := by
  have hsub : {U : MonotoneTM | IsOptimalTM U} ⊆ {U : MonotoneTM | IsSurjectiveTM U} :=
    fun _ h ↦ IsOptimalTM.isSurjectiveTM h
  rw [Set.ssubset_iff_of_subset hsub]
  exact ⟨identityTM, isSurjectiveTM_identityTM, not_isOptimalTM_identityTM⟩

/-- The Kolmogorov complexity $K_U(M)$ of a monotone Turing machine `M` on `U`: the minimum length
of a prefix `p : List Bool` such that `EmulatesWithPrefix U M p`. -/
@[nolint defsWithUnderscore]
noncomputable def machineComplexityOn (U M : MonotoneTM) : ℕ :=
  sInf {n : ℕ | ∃ p : List Bool, p.length = n ∧ EmulatesWithPrefix U M p}

/-- Definitional unfolding of `machineComplexityOn`. -/
lemma machineComplexityOn_def (U M : MonotoneTM) :
    machineComplexityOn U M =
      sInf {n : ℕ | ∃ p : List Bool, p.length = n ∧ EmulatesWithPrefix U M p} := by rfl

/-- If `EmulatesWithPrefix U M p`, then `machineComplexityOn U M ≤ p.length`. -/
theorem machineComplexityOn_le_of_emulatesWithPrefix {U M : MonotoneTM} {p : List Bool}
    (h : EmulatesWithPrefix U M p) :
    machineComplexityOn U M ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, h⟩

/-- When `U` is universal by adjunction, there exists an emulating prefix `p` for `M` on `U` of
minimum length `p.length = machineComplexityOn U M`. -/
theorem exists_emulatesWithPrefix_length_eq_machineComplexityOn
    {U : MonotoneTM} (hU : IsUniversalByAdjunction U) (M : MonotoneTM) :
    ∃ p : List Bool, p.length = machineComplexityOn U M ∧ EmulatesWithPrefix U M p := by
  obtain ⟨p₀, hp₀, -⟩ := two_inv_pow_mul_lt_solomonoffSemimeasure_of_isUniversalByAdjunction hU M
  have hne : {n : ℕ | ∃ p : List Bool, p.length = n ∧ EmulatesWithPrefix U M p}.Nonempty :=
    ⟨p₀.length, p₀, rfl, hp₀⟩
  exact Nat.sInf_mem hne

/-- For any UTM `U` and monotone TM `M`, $P_U(x) \ge 2^{-K_U(M)} P_M(x)$ for all `x : List Bool`.
-/
theorem two_inv_pow_machineComplexityOn_mul_le_solomonoffSemimeasure
    {U : MonotoneTM} (hU : IsUniversalByAdjunction U) (M : MonotoneTM) (x : List Bool) :
    (2 : ℝ)⁻¹ ^ machineComplexityOn U M * solomonoffSemimeasure M x ≤
      solomonoffSemimeasure U x := by
  obtain ⟨p, hlen, hp⟩ := exists_emulatesWithPrefix_length_eq_machineComplexityOn hU M
  rw [← hlen]
  exact two_inv_pow_mul_solomonoffSemimeasure_le_of_emulatesWithPrefix hp x

/-- Ratio bound for Solomonoff Induction (Section 2.3, line 174): for any UTM `U` and monotone TM
`M`, there exists an emulating prefix `p` such that $P_U(x) / P_M(x) > 2^{-\ell(p)}$ whenever
$P_M(x) > 0$. -/
theorem solomonoff_ratio_gt_of_isUniversalByAdjunction
    {U : MonotoneTM} (hU : IsUniversalByAdjunction U) (M : MonotoneTM) :
    ∃ p : List Bool, EmulatesWithPrefix U M p ∧
      ∀ x : List Bool, 0 < solomonoffSemimeasure M x →
        (2 : ℝ)⁻¹ ^ p.length < solomonoffSemimeasure U x / solomonoffSemimeasure M x := by
  obtain ⟨p, hp, hlt⟩ := two_inv_pow_mul_lt_solomonoffSemimeasure_of_isUniversalByAdjunction hU M
  exact ⟨p, hp, fun x hx ↦ (lt_div_iff₀ hx).mpr (hlt x)⟩

private lemma logb_two_two_inv_pow (n : ℕ) :
    Real.logb 2 ((2 : ℝ)⁻¹ ^ n) = -(n : ℝ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.logb, Real.log_pow, Real.log_inv, mul_neg, neg_div, mul_div_cancel_right₀ _ hlog2]

/-- Logarithmic loss bound for Solomonoff Induction (Section 2.3, line 175): for any UTM `U` and
monotone TM `M`, there exists an emulating prefix `p` such that
$-\log_2(P_U(x) / P_M(x)) < \ell(p)$ whenever $P_M(x) > 0$. -/
theorem solomonoff_log_loss_lt_of_isUniversalByAdjunction
    {U : MonotoneTM} (hU : IsUniversalByAdjunction U) (M : MonotoneTM) :
    ∃ p : List Bool, EmulatesWithPrefix U M p ∧
      ∀ x : List Bool, 0 < solomonoffSemimeasure M x →
        -Real.logb 2 (solomonoffSemimeasure U x / solomonoffSemimeasure M x) < (p.length : ℝ) := by
  obtain ⟨p, hp, hrat⟩ := solomonoff_ratio_gt_of_isUniversalByAdjunction hU M
  refine ⟨p, hp, fun x hx ↦ ?_⟩
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (hrat x hx)
  rw [logb_two_two_inv_pow] at hlog
  linarith

/-- Kolmogorov complexity logarithmic loss bound for Solomonoff Induction (Section 2.3, lines
175–180): for any UTM `U`, monotone TM `M`, and `x` with $P_M(x) > 0$,
$-\log_2(P_U(x) / P_M(x)) \le K_U(M)$. -/
theorem solomonoff_log_loss_le_machineComplexityOn
    {U : MonotoneTM} (hU : IsUniversalByAdjunction U) (M : MonotoneTM)
    {x : List Bool} (hx : 0 < solomonoffSemimeasure M x) :
    -Real.logb 2 (solomonoffSemimeasure U x / solomonoffSemimeasure M x) ≤
      (machineComplexityOn U M : ℝ) := by
  have hrat : (2 : ℝ)⁻¹ ^ machineComplexityOn U M ≤
      solomonoffSemimeasure U x / solomonoffSemimeasure M x :=
    (le_div_iff₀ hx).mpr (two_inv_pow_machineComplexityOn_mul_le_solomonoffSemimeasure hU M x)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hrat
  rw [logb_two_two_inv_pow] at hlog
  linarith

/-! ### Part 4: Wood et al. Theorem 14 and Section 3.2 Corollaries 3.1.2–3.1.5 -/

/-- The class $\mathcal{U}_M$ of Solomonoff priors: enumerable semimeasures agreeing on all nonempty
strings with `solomonoffSemimeasure U` for some `U` universal by adjunction. -/
@[expose, nolint defsWithUnderscore] def solomonoffPriorClass : Set (List Bool → ℝ) :=
  {μ | IsEnumerableSemimeasure μ ∧
    ∃ U : MonotoneTM, IsUniversalByAdjunction U ∧ EqOnNonempty μ (solomonoffSemimeasure U)}

/-- Definitional unfolding of `solomonoffPriorClass`. -/
lemma solomonoffPriorClass_def :
    solomonoffPriorClass = {μ | IsEnumerableSemimeasure μ ∧
      ∃ U : MonotoneTM, IsUniversalByAdjunction U ∧ EqOnNonempty μ (solomonoffSemimeasure U)} := by
  rfl

/-- Membership characterization for `solomonoffPriorClass`. -/
@[simp, grind =] lemma mem_solomonoffPriorClass_iff {μ : List Bool → ℝ} :
    μ ∈ solomonoffPriorClass ↔ IsEnumerableSemimeasure μ ∧
      ∃ U : MonotoneTM, IsUniversalByAdjunction U ∧ EqOnNonempty μ (solomonoffSemimeasure U) :=
  Iff.rfl

/-- The class of Solomonoff priors induced by strict Wood et al. UTMs (`IsStrictWoodUTM`). -/
@[expose, nolint defsWithUnderscore] def strictWoodUTMPriorClass : Set (List Bool → ℝ) :=
  {μ | IsEnumerableSemimeasure μ ∧
    ∃ U : MonotoneTM, IsStrictWoodUTM U ∧ EqOnNonempty μ (solomonoffSemimeasure U)}

/-- Definitional unfolding of `strictWoodUTMPriorClass`. -/
lemma strictWoodUTMPriorClass_def :
    strictWoodUTMPriorClass = {μ | IsEnumerableSemimeasure μ ∧
      ∃ U : MonotoneTM, IsStrictWoodUTM U ∧ EqOnNonempty μ (solomonoffSemimeasure U)} := by rfl

/-- Membership characterization for `strictWoodUTMPriorClass`. -/
@[simp, grind =] lemma mem_strictWoodUTMPriorClass_iff {μ : List Bool → ℝ} :
    μ ∈ strictWoodUTMPriorClass ↔ IsEnumerableSemimeasure μ ∧
      ∃ U : MonotoneTM, IsStrictWoodUTM U ∧ EqOnNonempty μ (solomonoffSemimeasure U) := Iff.rfl

/-- The class $\mathcal{U}_\delta$ of Solomonoff semimeasures over optimal monotone Turing machines.
-/
@[expose, nolint defsWithUnderscore] def optimalPriorClass : Set (List Bool → ℝ) :=
  {μ | IsEnumerableSemimeasure μ ∧
    ∃ U : MonotoneTM, IsOptimalTM U ∧ EqOnNonempty μ (solomonoffSemimeasure U)}

/-- Definitional unfolding of `optimalPriorClass`. -/
lemma optimalPriorClass_def :
    optimalPriorClass = {μ | IsEnumerableSemimeasure μ ∧
      ∃ U : MonotoneTM, IsOptimalTM U ∧ EqOnNonempty μ (solomonoffSemimeasure U)} := by rfl

/-- Membership characterization for `optimalPriorClass`. -/
@[simp, grind =] lemma mem_optimalPriorClass_iff {μ : List Bool → ℝ} :
    μ ∈ optimalPriorClass ↔ IsEnumerableSemimeasure μ ∧
      ∃ U : MonotoneTM, IsOptimalTM U ∧ EqOnNonempty μ (solomonoffSemimeasure U) := Iff.rfl

/-- The class $\mathcal{U}_\delta$ of optimal Solomonoff semimeasures coincides with the set of all
universally dominant enumerable semimeasures. -/
theorem optimalPriorClass_eq_setOf_isUniversallyDominantSemimeasure :
    optimalPriorClass = {δ | IsUniversallyDominantSemimeasure δ} := by
  ext δ
  simp only [mem_optimalPriorClass_iff, Set.mem_ofPred_eq,
    isOptimalTM_iff_isUniversallyDominantSemimeasure]
  refine ⟨fun ⟨hδ, U, hdom, heq⟩ ↦ ⟨hδ, fun μ hμ ↦ ?_⟩, fun hdom ↦ ⟨hdom.1, ?_⟩⟩
  · obtain ⟨c, hc, hle⟩ := hdom.2 μ hμ
    exact ⟨c, hc, fun x hx ↦ by rw [heq x hx]; exact hle x hx⟩
  · obtain ⟨U, hU⟩ := exists_monotoneTM_solomonoffSemimeasure_eq_on_nonempty hdom.1
    refine ⟨U, ⟨isEnumerableSemimeasure_solomonoffSemimeasure U, fun μ hμ ↦ ?_⟩, hU.symm⟩
    obtain ⟨c, hc, hle⟩ := hdom.2 μ hμ
    exact ⟨c, hc, fun x hx ↦ by rw [hU x hx]; exact hle x hx⟩

/-- Padded machine enumeration placing `M₀` at the first `m` indices `0, ..., m - 1` and shifting
`enumMonotoneTM` to indices `i ≥ m`. -/
@[expose, nolint defsWithUnderscore] def paddedEnumTM (M₀ : MonotoneTM) (m : ℕ) (i : ℕ) :
    MonotoneTM :=
  if i < m then M₀ else enumMonotoneTM (i - m)

/-- Definitional unfolding of `paddedEnumTM`. -/
lemma paddedEnumTM_def (M₀ : MonotoneTM) (m i : ℕ) :
    paddedEnumTM M₀ m i = if i < m then M₀ else enumMonotoneTM (i - m) := by rfl

private lemma paddedEnumTM_of_lt (M₀ : MonotoneTM) {m i : ℕ} (h : i < m) :
    paddedEnumTM M₀ m i = M₀ :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

private lemma paddedEnumTM_of_not_lt (M₀ : MonotoneTM) {m i : ℕ} (h : ¬ i < m) :
    paddedEnumTM M₀ m i = enumMonotoneTM (i - m) :=
  ite_eq_right_iff.mpr fun hlt ↦ (h hlt).elim

/-- Uniform computability of the step-output function of `paddedEnumTM M₀ m`. -/
lemma computable_paddedEnumTM_stepOutput (M₀ : MonotoneTM) (m : ℕ) :
    Computable (fun q : (ℕ × ℕ) × List Bool ↦
      (paddedEnumTM M₀ m q.1.1).stepOutput q.1.2 q.2) := by
  let Q := (ℕ × ℕ) × List Bool
  have hfst : Primrec (Prod.fst : Q → ℕ × ℕ) := Primrec.fst
  have hsnd : Primrec (Prod.snd : Q → List Bool) := Primrec.snd
  have hlt := (Primrec.nat_lt.decide.comp (Primrec.fst.comp hfst) (Primrec.const m)).to_comp
  have hM₀ := M₀.computable_stepOutput.comp (Primrec.snd.comp hfst).to_comp hsnd.to_comp
  have harg : Primrec (fun q : Q ↦ ((q.1.1 - m, q.1.2), q.2)) :=
    ((Primrec.nat_sub.comp (Primrec.fst.comp hfst) (Primrec.const m)).pair
      (Primrec.snd.comp hfst)).pair hsnd
  have henum := computable_enumMonotoneTM_stepOutput.comp harg.to_comp
  refine (Computable.cond hlt hM₀ henum).of_eq fun q ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases h : q.1.1 < m
  · rw [decide_eq_true h, Bool.cond_true, paddedEnumTM_of_lt M₀ h]
  · rw [decide_eq_false h, Bool.cond_false, paddedEnumTM_of_not_lt M₀ h]

/-- `paddedEnumTM M₀ m` enumerates all monotone Turing machines up to coding equivalence. -/
theorem isTMEnumeration_paddedEnumTM (M₀ : MonotoneTM) (m : ℕ) :
    IsTMEnumeration (paddedEnumTM M₀ m) := by
  intro M
  obtain ⟨e, he⟩ := exists_enumMonotoneTM_codingEquiv M
  refine ⟨e + m, ?_⟩
  have hnot : ¬ e + m < m := by omega
  rw [paddedEnumTM_of_not_lt M₀ hnot, Nat.add_sub_cancel]
  exact he

private lemma sum_geomWeight_range (m : ℕ) :
    (∑ i ∈ Finset.range m, geomWeight i) = 1 - (2 : ℝ)⁻¹ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, geomWeight_def, pow_succ']
    ring

/-- Geometric mixture formula for `paddedEnumTM M₀ m`. -/
theorem semimeasureMixture_paddedEnumTM (M₀ : MonotoneTM) (m : ℕ) (x : List Bool) :
    semimeasureMixture (fun i ↦ solomonoffSemimeasure (paddedEnumTM M₀ m i)) geomWeight x =
      (1 - (2 : ℝ)⁻¹ ^ m) * solomonoffSemimeasure M₀ x +
        (2 : ℝ)⁻¹ ^ m *
          semimeasureMixture (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight x := by
  have hsum := summable_semimeasureMixture
    (fun i ↦ isSemimeasure_solomonoffSemimeasure (paddedEnumTM M₀ m i))
    isMixtureWeight_geomWeight x
  rw [semimeasureMixture_def, ← hsum.sum_add_tsum_nat_add m]
  have hhead : (∑ i ∈ Finset.range m,
      geomWeight i * solomonoffSemimeasure (paddedEnumTM M₀ m i) x) =
      (1 - (2 : ℝ)⁻¹ ^ m) * solomonoffSemimeasure M₀ x := by
    have hcongr : (∑ i ∈ Finset.range m,
        geomWeight i * solomonoffSemimeasure (paddedEnumTM M₀ m i) x) =
        ∑ i ∈ Finset.range m, geomWeight i * solomonoffSemimeasure M₀ x :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [paddedEnumTM_of_lt M₀ (Finset.mem_range.mp hi)]
    rw [hcongr, ← Finset.sum_mul, sum_geomWeight_range]
  have htail : (∑' i : ℕ,
      geomWeight (i + m) * solomonoffSemimeasure (paddedEnumTM M₀ m (i + m)) x) =
      (2 : ℝ)⁻¹ ^ m *
        semimeasureMixture (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight x := by
    rw [semimeasureMixture_def, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have hnot : ¬ i + m < m := by omega
    rw [paddedEnumTM_of_not_lt M₀ hnot, Nat.add_sub_cancel, geomWeight_def,
      show i + m + 1 = m + (i + 1) by omega, pow_add, mul_assoc, ← geomWeight_def]
  rw [hhead, htail]

private noncomputable def residualWeight (w : ℕ → ℝ) (i₀ : ℕ) (δ : ℚ) (i : ℕ) : ℝ :=
  ((1 - δ : ℚ) : ℝ)⁻¹ * (if i = i₀ then w i - (δ : ℝ) else w i)

private lemma isMixtureWeight_residualWeight {w : ℕ → ℝ} (hw : IsMixtureWeight w)
    (i₀ : ℕ) {δ : ℚ} (hδ_lt : (δ : ℝ) < w i₀) :
    IsMixtureWeight (residualWeight w i₀ δ) := by
  have hδ_lt_one : δ < 1 := by exact_mod_cast hδ_lt.trans_le (hw.le_one i₀)
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have h1δR_pos : (0 : ℝ) < ((1 - δ : ℚ) : ℝ) := Rat.cast_pos.mpr h1δ_pos
  have hsub_sum : Summable (fun i : ℕ ↦ if i = i₀ then w i - (δ : ℝ) else w i) := by
    refine (hw.summable.sub (hasSum_ite_eq i₀ (δ : ℝ)).summable).congr fun i ↦ ?_
    by_cases h : i = i₀ <;> simp [h]
  refine ⟨?_, fun i ↦ ?_, hsub_sum.mul_left ((1 - δ : ℚ) : ℝ)⁻¹, ?_⟩
  · have hneg : Computability.IsLeftCE
        (fun i : ℕ ↦ if i = i₀ then -((δ : ℚ) : ℝ) else (0 : ℝ)) := by
      have hc : Computable (fun i : ℕ ↦ if i = i₀ then -δ else 0) :=
        Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const i₀))
          (Primrec.const (-δ)) (Primrec.const (0 : ℚ)) |>.to_comp
      refine (Computability.isLeftCE_ratCast.comp hc).of_eq fun ⟨i, q⟩ ↦ ?_
      dsimp only; split_ifs <;> simp
    have hite : Computability.IsLeftCE (fun i : ℕ ↦ if i = i₀ then w i - (δ : ℝ) else w i) := by
      refine (hw.isLeftCE.add hneg).of_eq fun ⟨i, q⟩ ↦ ?_
      dsimp only; split_ifs <;> simp [sub_eq_add_neg]
    exact (hite.rat_mul_of_pos (inv_pos.mpr h1δ_pos)).of_eq fun ⟨i, q⟩ ↦ by
      dsimp only [residualWeight]; rw [Rat.cast_inv]
  · dsimp only [residualWeight]
    refine mul_pos (inv_pos.mpr h1δR_pos) ?_
    split_ifs with h
    · subst h; exact sub_pos.mpr hδ_lt
    · exact hw.pos i
  · dsimp only [residualWeight]
    rw [tsum_mul_left, inv_mul_le_iff₀ h1δR_pos, mul_one]
    have hEq : (fun i : ℕ ↦ if i = i₀ then w i - (δ : ℝ) else w i) =
        fun i : ℕ ↦ w i - if i = i₀ then (δ : ℝ) else 0 := by
      funext i; by_cases h : i = i₀ <;> simp [h]
    rw [hEq, hw.summable.tsum_sub (hasSum_ite_eq i₀ (δ : ℝ)).summable,
      (hasSum_ite_eq i₀ (δ : ℝ)).tsum_eq, Rat.cast_sub, Rat.cast_one]
    exact sub_le_sub_right hw.tsum_le_one (δ : ℝ)

private lemma semimeasureMixture_residualWeight_decomp {ν : ℕ → List Bool → ℝ} {w : ℕ → ℝ}
    (hν : IsSemimeasureEnum ν) (hw : IsMixtureWeight w) (i₀ : ℕ) {δ : ℚ} (hδ_lt : (δ : ℝ) < w i₀)
    (x : List Bool) :
    semimeasureMixture ν w x =
      ((1 - δ : ℚ) : ℝ) * semimeasureMixture ν (residualWeight w i₀ δ) x +
        (δ : ℝ) * ν i₀ x := by
  have hδ_lt_one : δ < 1 := by exact_mod_cast hδ_lt.trans_le (hw.le_one i₀)
  have h1δ_ne : ((1 - δ : ℚ) : ℝ) ≠ 0 := (Rat.cast_pos.mpr (sub_pos.mpr hδ_lt_one)).ne'
  have hw' := isMixtureWeight_residualWeight hw i₀ hδ_lt
  have hsum' := summable_semimeasureMixture hν.isSemimeasure hw' x
  have hite : Summable (fun i : ℕ ↦ if i = i₀ then (δ : ℝ) * ν i₀ x else 0) :=
    (hasSum_ite_eq i₀ ((δ : ℝ) * ν i₀ x)).summable
  rw [semimeasureMixture_def, semimeasureMixture_def, ← tsum_mul_left,
    ← (hasSum_ite_eq i₀ ((δ : ℝ) * ν i₀ x)).tsum_eq, ← (hsum'.mul_left _).tsum_add hite]
  refine tsum_congr fun i ↦ ?_
  dsimp only [residualWeight]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1δ_ne, one_mul]
  by_cases h : i = i₀
  · subst h; simp; ring
  · simp [h]

/-- Every universal mixture `ξ ∈ universalMixtureClassNonempty` agrees on all nonempty strings with
the Solomonoff semimeasure of the padded strict Wood UTM
`utmOfEnum (paddedEnumTM (enumMonotoneTM e) (k + 1))` for some `e, k : ℕ`. -/
theorem exists_paddedEnumTM_eqOnNonempty_of_mem_universalMixtureClassNonempty {ξ : List Bool → ℝ}
    (hξ : ξ ∈ universalMixtureClassNonempty) :
    ∃ e k : ℕ, EqOnNonempty ξ (solomonoffSemimeasure
      (utmOfEnum (paddedEnumTM (enumMonotoneTM e) (k + 1))
        (computable_paddedEnumTM_stepOutput (enumMonotoneTM e) (k + 1)))) := by
  have hξ_enum := isEnumerableSemimeasure_of_mem_universalMixtureClassNonempty hξ
  rcases (mem_universalMixtureClassNonempty_iff_normalizeRoot hξ_enum).mp hξ with ⟨ξ₀, hξ₀, heq₀⟩
  rw [← mixtureClassOf_eq_universalMixtureClass
    isUniversalSemimeasureEnum_enumSemimeasure.containsAllUniversalMixtures] at hξ₀
  rcases hξ₀ with ⟨w, hw, rfl⟩
  let ξ_TM := semimeasureMixture (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight
  have hξ_TM : IsEnumerableSemimeasure ξ_TM :=
    isEnumerableSemimeasure_semimeasureMixture isSemimeasureEnum_enumMonotoneTM
      isMixtureWeight_geomWeight
  obtain ⟨i₀, hi₀⟩ := isUniversalSemimeasureEnum_enumSemimeasure.2 ξ_TM hξ_TM
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
      (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (hw.pos i₀))).exists
  let m := k + 1
  let δ : ℚ := (2 : ℚ)⁻¹ ^ m
  have hδ_lt : (δ : ℝ) < w i₀ := by
    dsimp only [δ, m]; rw [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]; exact hk
  have hw' := isMixtureWeight_residualWeight hw i₀ hδ_lt
  have hμ₀ : IsEnumerableSemimeasure
      (semimeasureMixture enumSemimeasure (residualWeight w i₀ δ)) :=
    isEnumerableSemimeasure_semimeasureMixture isSemimeasureEnum_enumSemimeasure hw'
  obtain ⟨e, he⟩ := isUniversalSemimeasureEnumNonempty_enumMonotoneTM.2 _ hμ₀
  refine ⟨e, k, fun x hx ↦ ?_⟩
  rw [heq₀ x hx, semimeasureMixture_residualWeight_decomp
    isSemimeasureEnum_enumSemimeasure hw i₀ hδ_lt x,
    congr_fun hi₀ x, ← he x hx,
    solomonoffSemimeasure_utmOfEnum_of_ne_nil (paddedEnumTM (enumMonotoneTM e) m)
      (computable_paddedEnumTM_stepOutput (enumMonotoneTM e) m) hx,
    semimeasureMixture_paddedEnumTM (enumMonotoneTM e) m x]
  dsimp only [δ, ξ_TM]
  push_cast
  rfl

/-- **Wood et al. (2013) Theorem 14 (strict Wood UTM form)**: The class of Solomonoff priors over
strict Wood et al. UTMs equals `universalMixtureClassNonempty`. -/
theorem strictWoodUTMPriorClass_eq_universalMixtureClassNonempty :
    strictWoodUTMPriorClass = universalMixtureClassNonempty := by
  refine Set.Subset.antisymm (fun μ ⟨hμ, U, hU, heq⟩ ↦ ?_) (fun ξ hξ ↦ ?_)
  · have hmem := solomonoffSemimeasure_mem_universalMixtureClassNonempty_of_isUniversalByAdjunction
      hU.isUniversalByAdjunction
    rcases (mem_universalMixtureClassNonempty_iff_normalizeRoot
      (isEnumerableSemimeasure_solomonoffSemimeasure U)).mp hmem with ⟨ξ₀, hξ₀, heq₀⟩
    exact (mem_universalMixtureClassNonempty_iff_normalizeRoot hμ).mpr ⟨ξ₀, hξ₀, heq.trans heq₀⟩
  · have hξ_enum := isEnumerableSemimeasure_of_mem_universalMixtureClassNonempty hξ
    obtain ⟨e, k, heq⟩ := exists_paddedEnumTM_eqOnNonempty_of_mem_universalMixtureClassNonempty hξ
    let U := utmOfEnum (paddedEnumTM (enumMonotoneTM e) (k + 1))
      (computable_paddedEnumTM_stepOutput (enumMonotoneTM e) (k + 1))
    have hU : IsStrictWoodUTM U :=
      isStrictWoodUTM_utmOfEnum (computable_paddedEnumTM_stepOutput (enumMonotoneTM e) (k + 1))
        (isTMEnumeration_paddedEnumTM (enumMonotoneTM e) (k + 1))
    exact ⟨hξ_enum, U, hU, heq⟩

/-- **Wood et al. (2013) Theorem 14**: The class $\mathcal{U}_M$ of Solomonoff priors over UTMs
equals the class $\mathcal{U}_\xi$ of universal mixtures of enumerable semimeasures (up to
nonempty-string equivalence). -/
theorem solomonoffPriorClass_eq_universalMixtureClassNonempty :
    solomonoffPriorClass = universalMixtureClassNonempty := by
  refine Set.Subset.antisymm (fun μ ⟨hμ, U, hU, heq⟩ ↦ ?_) ?_
  · have hmem := solomonoffSemimeasure_mem_universalMixtureClassNonempty_of_isUniversalByAdjunction
      hU
    rcases (mem_universalMixtureClassNonempty_iff_normalizeRoot
      (isEnumerableSemimeasure_solomonoffSemimeasure U)).mp hmem with ⟨ξ₀, hξ₀, heq₀⟩
    exact (mem_universalMixtureClassNonempty_iff_normalizeRoot hμ).mpr ⟨ξ₀, hξ₀, heq.trans heq₀⟩
  · rw [← strictWoodUTMPriorClass_eq_universalMixtureClassNonempty]
    rintro μ ⟨hμ, U, hU, heq⟩
    exact ⟨hμ, U, hU.isUniversalByAdjunction, heq⟩

end Papers.arxiv_2608_01005
