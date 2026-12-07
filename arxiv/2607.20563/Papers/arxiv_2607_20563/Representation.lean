module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Hasan Haddadzadeh, "A
   Parametric Theory of Vector Spaces with Applications to Fuzzy Vector Spaces",
   arXiv:2607.20563 (v1), https://arxiv.org/abs/2607.20563. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2607_20563.DimensionProfile
public import Papers.arxiv_2607_20563.Lubczonok

/-!
# Representation Theorems for Lubczonok Fuzzy Vector Spaces (`arXiv:2607.20563`)

This module formalizes Section 5 of Daraby and Haddadzadeh (`arXiv:2607.20563v1`), establishing
the correspondence between parametric fuzzy labelings and Lubczonok fuzzy vector spaces:

1. **Canonical induction (`Theorem 5.1`)**:
   - `FuzzyLabeling.isLubczonokFuzzySubspace_inducedLubczonok` and
     `FuzzyLabeling.toLubczonokFuzzyVectorSpace`: for every fuzzy labeling $\mu : (0, 1] \times X
     \to V$, the persistence membership function
     $\nu(v) = \sup\{\alpha \in (0, 1] : v \in \widetilde{X}_\alpha\}$ equips $V$ with the
     structure of a Lubczonok fuzzy vector space $(V, \nu)$.
   - `FuzzyLabeling.inducedLubczonok_pos_of_exhaustive` and
     `FuzzyLabeling.canonicalInductionLubczonok`: when the tail-space filtration is exhaustive
     ($\bigcup_{\alpha \in (0, 1]} \widetilde{X}_\alpha = V$), every vector $v \in V$ attains a
     strictly positive membership grade $\nu(v) > 0$.
2. **Repaired basis representation & non-uniqueness (`Theorem 5.2`)**:
   - `reprLabelingOfBasis` and `reprLabelingOfBasis_inducedLubczonok`: given a Lubczonok fuzzy
     vector space $(V, \nu)$ with $\nu(0) = 1$, a basis $\{e_0, \ldots, e_m\}$ with strictly
     decreasing grades $1 > \nu(e_0) > \cdots > \nu(e_m) > 0$, and any bijection
     $f : (0, \nu(e_m)) \simeq (0, \nu(e_m))$, the labeling $\mu : (0, 1] \times \{0\} \to V$
     mapping $\nu(e_i) \mapsto e_i$ and $\alpha \in (0, \nu(e_m))$ via $f$ satisfies
     $\nu_\mu = \nu$ everywhere on $V$.
   - `exists_ne_reprLabelingOfBasis_inducedLubczonok_eq`: two distinct bijections
     $f_1 \ne f_2$ on $(0, \nu(e_m))$ yield distinct fuzzy labelings $\mu_1 \ne \mu_2$ inducing
     the exact same Lubczonok fuzzy vector space $(V, \nu)$.
3. **Counterexamples to literal `Theorem 5.2`**:
   - `exists_counterexample_theorem52_general` and `exists_counterexample_example51_finTwo`:
     when $X = \mathrm{span}\{x\}$ for $x = \sum_{i=1}^n c_i e_i$ ($c_i \ne 0$), the
     normalization condition $\mu(1, x) = x$ forces $\nu_\mu(x) = 1 \ne \nu(e_n) = \nu(x)$.

## Main declarations

- `FuzzyLabeling.isLubczonokFuzzySubspace_inducedLubczonok`,
  `FuzzyLabeling.toLubczonokFuzzyVectorSpace`,
  `FuzzyLabeling.inducedLubczonok_pos_of_exhaustive`,
  `FuzzyLabeling.canonicalInductionLubczonok`.
- `reprLabelingOfBasis`, `reprLabelingOfBasis_inducedLubczonok`,
  `exists_ne_reprLabelingOfBasis_inducedLubczonok_eq`,
  `infinite_reprLabelingOfBasis_inducedLubczonok_eq`.
- `exists_counterexample_theorem52_general`, `exists_counterexample_example51_finTwo`,
  `exists_counterexample_theorem52_not_normal`.

## Source correspondence

Corresponds to `FUZZY_VECTOR.tex`:
- Section 5 (`Theorem 5.1`, `Theorem 5.2`, `Remarks 5.2–5.3`, lines 1267--1635).

## Formalization Notes

See `README.md#formalization-notes` (Section 2) regarding `Theorem 5.2` and `Example 5.3`:
setting $\mu(1, x) = x$ for $x = \sum_{i=1}^n c_i e_i$ ($c_i \ne 0$) forces $\nu_\mu(x) = 1$,
whereas $\nu(x) = \nu(e_n) < 1$ (`exists_counterexample_theorem52_general`,
`exists_counterexample_example51_finTwo`), and `E 0 = 1` is required since $\nu_\mu(0) = 1$
(`exists_counterexample_theorem52_not_normal`); furthermore, $f : (0, \nu(e_n)) \to (0, \nu(e_n))$
is not defined on $[\nu(e_n), 1) \setminus \{\nu(e_1), \ldots, \nu(e_n)\}$. Anchoring the
labeling at $X = \{0\}$ (with $\mu(1, 0) = 0$) repairs `Theorem 5.2` in full generality.
-/

public section

namespace Papers.arxiv_2607_20563

open unitInterval

section CanonicalInduction

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {X : Submodule 𝕜 V}

/-- **Theorem 5.1 (core inequality)**: For any fuzzy labeling `μ : FuzzyLabeling X`, the induced
persistence membership function `μ.inducedLubczonok` satisfies
`min (ν x) (ν y) ≤ ν (a • x + b • y)` for all `a, b : 𝕜` and `x, y : V`. -/
theorem FuzzyLabeling.isLubczonokFuzzySubspace_inducedLubczonok (μ : FuzzyLabeling X) :
    IsLubczonokFuzzySubspace 𝕜 μ.inducedLubczonok := by
  intro a b x y
  change min (μ.inducedLubczonok x : ℝ) (μ.inducedLubczonok y : ℝ) ≤
    (μ.inducedLubczonok (a • x + b • y) : ℝ)
  set γ : ℝ := min (μ.inducedLubczonok x : ℝ) (μ.inducedLubczonok y : ℝ)
  refine le_of_forall_sub_le fun ε hε ↦ ?_
  by_cases hγε : γ ≤ ε
  · exact (sub_nonpos.mpr hγε).trans (unitInterval.nonneg _)
  · push Not at hγε
    have hsub_pos : 0 < γ - ε := sub_pos.mpr hγε
    have hlt_x : γ - ε < (μ.inducedLubczonok x : ℝ) :=
      lt_of_lt_of_le (sub_lt_self γ hε) (min_le_left _ _)
    have hlt_y : γ - ε < (μ.inducedLubczonok y : ℝ) :=
      lt_of_lt_of_le (sub_lt_self γ hε) (min_le_right _ _)
    let Sx : Set (Set.Ioc (0 : ℝ) 1) := {α : Set.Ioc (0 : ℝ) 1 | x ∈ μ.tailSubspace α}
    let Sy : Set (Set.Ioc (0 : ℝ) 1) := {α : Set.Ioc (0 : ℝ) 1 | y ∈ μ.tailSubspace α}
    have hSx_ne : ((Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) '' Sx).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hx0 : (μ.inducedLubczonok x : ℝ) = 0 := by
        rw [FuzzyLabeling.inducedLubczonok_apply, val_sSupPosUnit]
        change sSup ((Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) '' Sx) = 0
        rw [hempty, Real.sSup_empty]
      linarith
    have hSy_ne : ((Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) '' Sy).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hy0 : (μ.inducedLubczonok y : ℝ) = 0 := by
        rw [FuzzyLabeling.inducedLubczonok_apply, val_sSupPosUnit]
        change sSup ((Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) '' Sy) = 0
        rw [hempty, Real.sSup_empty]
      linarith
    rw [FuzzyLabeling.inducedLubczonok_apply, val_sSupPosUnit] at hlt_x hlt_y
    obtain ⟨_, ⟨α₁, hxα₁, rfl⟩, hα₁⟩ := exists_lt_of_lt_csSup hSx_ne hlt_x
    obtain ⟨_, ⟨α₂, hyα₂, rfl⟩, hα₂⟩ := exists_lt_of_lt_csSup hSy_ne hlt_y
    have hγ_le1 : γ ≤ 1 := (min_le_left _ _).trans (unitInterval.le_one _)
    let α : Set.Ioc (0 : ℝ) 1 := ⟨γ - ε, hsub_pos, by linarith⟩
    have hα_le₁ : α ≤ α₁ := le_of_lt hα₁
    have hα_le₂ : α ≤ α₂ := le_of_lt hα₂
    have hxα : x ∈ μ.tailSubspace α := μ.tailSubspace_antitone hα_le₁ hxα₁
    have hyα : y ∈ μ.tailSubspace α := μ.tailSubspace_antitone hα_le₂ hyα₂
    have hcomb : a • x + b • y ∈ μ.tailSubspace α :=
      (μ.tailSubspace α).add_mem
        ((μ.tailSubspace α).smul_mem a hxα)
        ((μ.tailSubspace α).smul_mem b hyα)
    exact posUnitToUnit_le_sSupPosUnit
      (show α ∈ {β : Set.Ioc (0 : ℝ) 1 | a • x + b • y ∈ μ.tailSubspace β} from hcomb)

/-- The Lubczonok fuzzy vector space `(V, μ.inducedLubczonok)` canonically induced by a fuzzy
labeling `μ`. -/
@[expose] noncomputable def FuzzyLabeling.toLubczonokFuzzyVectorSpace (μ : FuzzyLabeling X) :
    LubczonokFuzzyVectorSpace 𝕜 V where
  toLFuzzySet := μ.inducedLubczonok
  min_le_linearComb' := μ.isLubczonokFuzzySubspace_inducedLubczonok

/-- Evaluation of `μ.toLubczonokFuzzyVectorSpace` agrees with `μ.inducedLubczonok`. -/
@[simp, grind =] lemma FuzzyLabeling.toLubczonokFuzzyVectorSpace_apply (μ : FuzzyLabeling X)
    (v : V) :
    μ.toLubczonokFuzzyVectorSpace v = μ.inducedLubczonok v := rfl

/-- When the tail-space filtration `{X̃_α}_{α ∈ (0, 1]}` is exhaustive (`⨆ α, X̃_α = ⊤`), every
vector `v : V` has strictly positive persistence membership `0 < μ.inducedLubczonok v`. -/
theorem FuzzyLabeling.inducedLubczonok_pos_of_exhaustive (μ : FuzzyLabeling X)
    (hexh : (⨆ α : Set.Ioc (0 : ℝ) 1, μ.tailSubspace α) = ⊤) (v : V) :
    0 < μ.inducedLubczonok v := by
  have hv : v ∈ ⨆ α : Set.Ioc (0 : ℝ) 1, μ.tailSubspace α := by
    rw [hexh]; exact Submodule.mem_top
  obtain ⟨α, hα⟩ := (mem_iSup_iff_exists_mem_of_antitone μ.tailSubspace_antitone).mp hv
  exact lt_of_lt_of_le (pos_val_posUnit α) (posUnitToUnit_le_sSupPosUnit hα)

/-- **Theorem 5.1 (Canonical Induction of a Lubczonok Fuzzy Vector Space)**: Given a fuzzy
labeling `μ` whose tail spaces exhaust `V`, `(V, μ.inducedLubczonok)` is a Lubczonok fuzzy vector
space with strictly positive membership grades everywhere on `V`. -/
theorem FuzzyLabeling.canonicalInductionLubczonok (μ : FuzzyLabeling X)
    (hexh : (⨆ α : Set.Ioc (0 : ℝ) 1, μ.tailSubspace α) = ⊤) :
    ∃ E : LubczonokFuzzyVectorSpace 𝕜 V,
      E.toLFuzzySet = μ.inducedLubczonok ∧ ∀ v : V, 0 < E v :=
  ⟨μ.toLubczonokFuzzyVectorSpace, rfl, μ.inducedLubczonok_pos_of_exhaustive hexh⟩

end CanonicalInduction

section BasisRepresentation

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Vector assignment at level `α ∈ (0, 1]` used in `reprLabelingOfBasis`: sends `E (b i) ↦ b i`,
maps `(0, E (b m))` via the bijection `f`, and returns `0` elsewhere. -/
noncomputable def basisRepVector {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (f : Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ) ≃
      Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ))
    (α : Set.Ioc (0 : ℝ) 1) : V := by
  classical
  exact if hi : ∃ i : Fin (m + 1), posUnitToUnit α = E (b i) then
    b (Classical.choose hi)
  else if hlt : α.1 < (E (b (Fin.last m)) : ℝ) then
    if (f ⟨α.1, α.2.1, hlt⟩).1 < (E (b (Fin.last m)) : ℝ) / 2 then b (Fin.last m) else 0
  else
    0

/-- Unfolding lemma for `basisRepVector`. -/
lemma basisRepVector_def {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (f : Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ) ≃
      Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ))
    (α : Set.Ioc (0 : ℝ) 1) :
    basisRepVector E b f α =
      if hi : ∃ i : Fin (m + 1), posUnitToUnit α = E (b i) then
        b (Classical.choose hi)
      else if hlt : α.1 < (E (b (Fin.last m)) : ℝ) then
        if (f ⟨α.1, α.2.1, hlt⟩).1 < (E (b (Fin.last m)) : ℝ) / 2 then b (Fin.last m) else 0
      else
        0 := by
  classical
  have h : basisRepVector E b f α =
      if hi : ∃ i : Fin (m + 1), posUnitToUnit α = E (b i) then
        b (Classical.choose hi)
      else if hlt : α.1 < (E (b (Fin.last m)) : ℝ) then
        if (f ⟨α.1, α.2.1, hlt⟩).1 < (E (b (Fin.last m)) : ℝ) / 2 then b (Fin.last m) else 0
      else
        0 := by
    unfold basisRepVector
    congr 1
  exact h

private lemma basisRepVector_posUnitOne {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (hb_lt_one : ∀ i : Fin (m + 1), E (b i) < 1)
    (f : Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ) ≃
      Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ)) :
    basisRepVector E b f posUnitOne = 0 := by
  classical
  unfold basisRepVector
  have h1 : ¬ ∃ i : Fin (m + 1), posUnitToUnit posUnitOne = E (b i) := by
    rintro ⟨i, hi⟩
    rw [posUnitToUnit_posUnitOne] at hi
    exact (hb_lt_one i).ne hi.symm
  have h2 : ¬ posUnitOne.1 < (E (b (Fin.last m)) : ℝ) :=
    not_lt.mpr (hb_lt_one (Fin.last m)).le
  simp only [h1, h2, ↓reduceDIte]

/-- **Repaired `Theorem 5.2` construction**: Given a Lubczonok fuzzy vector space `(V, E)`, a
basis `b : Module.Basis (Fin (m + 1)) 𝕜 V` with strictly decreasing grades
`1 > E (b 0) > ⋯ > E (b m) > 0`, and any bijection `f : (0, E (b m)) ≃ (0, E (b m))`,
constructs a fuzzy labeling `μ : FuzzyLabeling (⊥ : Submodule 𝕜 V)` sending `E (b i) ↦ b i` and
parameterizing `(0, E (b m))` via `f`. -/
@[expose] noncomputable def reprLabelingOfBasis {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (hb_lt_one : ∀ i : Fin (m + 1), E (b i) < 1)
    (f : Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ) ≃
      Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ)) :
    FuzzyLabeling (⊥ : Submodule 𝕜 V) where
  label α _ := basisRepVector E b f α
  label_one x := by
    rw [basisRepVector_posUnitOne E b hb_lt_one f]
    exact ((Submodule.mem_bot 𝕜).mp x.2).symm

private lemma reprLabelingOfBasis_apply_grade {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (hb_lt_one : ∀ i : Fin (m + 1), E (b i) < 1)
    (hb_pos : ∀ i : Fin (m + 1), 0 < E (b i))
    (hb_strictAnti : StrictAnti (fun i : Fin (m + 1) ↦ E (b i)))
    (f : Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ) ≃
      Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ))
    (i : Fin (m + 1)) :
    reprLabelingOfBasis E b hb_lt_one f
      ⟨(E (b i) : ℝ), hb_pos i, unitInterval.le_one _⟩ 0 = b i := by
  classical
  change basisRepVector E b f ⟨(E (b i) : ℝ), hb_pos i, unitInterval.le_one _⟩ = b i
  unfold basisRepVector
  have hex : ∃ j : Fin (m + 1),
      posUnitToUnit ⟨(E (b i) : ℝ), hb_pos i, unitInterval.le_one _⟩ = E (b j) :=
    ⟨i, Subtype.ext rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have h1 : posUnitToUnit ⟨(E (b i) : ℝ), hb_pos i, unitInterval.le_one _⟩ = E (b i) :=
    Subtype.ext rfl
  exact congr_arg b (hb_strictAnti.injective (hspec.symm.trans h1))

private lemma reprLabelingOfBasis_tailSubspace_eq {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (h0 : E 0 = 1)
    (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (hb_lt_one : ∀ i : Fin (m + 1), E (b i) < 1)
    (hb_pos : ∀ i : Fin (m + 1), 0 < E (b i))
    (hb_strictAnti : StrictAnti (fun i : Fin (m + 1) ↦ E (b i)))
    (f : Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ) ≃
      Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ))
    (α : Set.Ioc (0 : ℝ) 1) :
    (reprLabelingOfBasis E b hb_lt_one f).tailSubspace α =
      E.posLevelSubspace α (le_trans unitInterval.le_one' h0.symm.le) := by
  classical
  have h0_ge : posUnitToUnit α ≤ E 0 := le_trans unitInterval.le_one' h0.symm.le
  apply le_antisymm
  · rw [FuzzyLabeling.tailSubspace_def, Submodule.span_le]
    rintro _ ⟨β, x, hαβ, rfl⟩
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot 𝕜).mp x.2)
    subst hx0
    change basisRepVector E b f β ∈ E.posLevelSubspace α h0_ge
    unfold basisRepVector
    split_ifs with hi hlt hhalf
    · have hspec := Classical.choose_spec hi
      rw [LubczonokFuzzyVectorSpace.mem_posLevelSubspace, ← hspec]
      exact posUnitToUnit_strictMono.monotone hαβ
    · rw [LubczonokFuzzyVectorSpace.mem_posLevelSubspace]
      exact le_trans (posUnitToUnit_strictMono.monotone hαβ) (le_of_lt hlt)
    · exact (E.posLevelSubspace α h0_ge).zero_mem
    · exact (E.posLevelSubspace α h0_ge).zero_mem
  · intro v hv
    rw [LubczonokFuzzyVectorSpace.mem_posLevelSubspace] at hv
    rw [← b.sum_repr v]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hci : b.repr v i = 0
    · simp [hci]
    · refine Submodule.smul_mem _ _ ?_
      let supp := Finset.univ.filter (fun j : Fin (m + 1) ↦ b.repr v j ≠ 0)
      have hs : supp.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
      have hEv : E v = supp.inf' hs (fun j ↦ E (b j)) := by
        rw [← b.sum_repr v]
        exact E.isLubczonokFuzzySubspace.apply_sum_smul_eq_inf_support
          (fun j₁ j₂ hj ↦ hb_strictAnti.injective.ne hj) hs
      have hα_le_bi : posUnitToUnit α ≤ E (b i) := by
        refine hv.trans ?_
        rw [hEv]
        exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
      let βi : Set.Ioc (0 : ℝ) 1 := ⟨(E (b i) : ℝ), hb_pos i, unitInterval.le_one _⟩
      refine Submodule.subset_span ?_
      refine ⟨βi, 0, hα_le_bi, ?_⟩
      exact reprLabelingOfBasis_apply_grade E b hb_lt_one hb_pos hb_strictAnti f i

/-- **Repaired `Theorem 5.2` (Representation of a Lubczonok Fuzzy Vector Space)**:
With `μ = reprLabelingOfBasis E b hb_lt_one f` anchored at `X = ⊥` (and `E 0 = 1`), the induced
Lubczonok membership function coincides with `E` at every vector `y : V`:
`μ.inducedLubczonok = E.toLFuzzySet`. -/
theorem reprLabelingOfBasis_inducedLubczonok {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (h0 : E 0 = 1)
    (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (hb_lt_one : ∀ i : Fin (m + 1), E (b i) < 1)
    (hb_pos : ∀ i : Fin (m + 1), 0 < E (b i))
    (hb_strictAnti : StrictAnti (fun i : Fin (m + 1) ↦ E (b i)))
    (f : Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ) ≃
      Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ)) :
    (reprLabelingOfBasis E b hb_lt_one f).inducedLubczonok = E.toLFuzzySet := by
  ext y
  rw [FuzzyLabeling.inducedLubczonok_apply]
  by_cases hy0 : (E y : ℝ) = 0
  · have hemp : {α : Set.Ioc (0 : ℝ) 1 |
        y ∈ (reprLabelingOfBasis E b hb_lt_one f).tailSubspace α} = ∅ := by
      ext α
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        reprLabelingOfBasis_tailSubspace_eq E h0 b hb_lt_one hb_pos hb_strictAnti f α,
        LubczonokFuzzyVectorSpace.mem_posLevelSubspace]
      intro hle
      have hpos : (0 : ℝ) < (E y : ℝ) := lt_of_lt_of_le (pos_val_posUnit α) hle
      linarith
    simp [hemp, hy0]
  · have hpos : (0 : ℝ) < (E y : ℝ) :=
      lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hy0)
    let αy : Set.Ioc (0 : ℝ) 1 := ⟨(E y : ℝ), hpos, unitInterval.le_one _⟩
    have hmem_αy : αy ∈ {α : Set.Ioc (0 : ℝ) 1 |
        y ∈ (reprLabelingOfBasis E b hb_lt_one f).tailSubspace α} := by
      rw [Set.mem_ofPred_eq,
        reprLabelingOfBasis_tailSubspace_eq E h0 b hb_lt_one hb_pos hb_strictAnti f αy,
        LubczonokFuzzyVectorSpace.mem_posLevelSubspace]
      exact le_rfl
    refine le_antisymm ?_ ?_
    · exact val_sSupPosUnit_le ⟨αy, hmem_αy⟩ fun α hα ↦ by
        rw [Set.mem_ofPred_eq,
          reprLabelingOfBasis_tailSubspace_eq E h0 b hb_lt_one hb_pos hb_strictAnti f α,
          LubczonokFuzzyVectorSpace.mem_posLevelSubspace] at hα
        exact hα
    · exact posUnitToUnit_le_sSupPosUnit hmem_αy

/-- **Non-uniqueness of representing fuzzy labelings (`Example 5.3` principle)**: For any
Lubczonok fuzzy vector space `(V, E)` with `E 0 = 1` admitting a basis
`b : Module.Basis (Fin (m + 1)) 𝕜 V` with `1 > E (b 0) > ⋯ > E (b m) > 0`, there exist two
distinct bijections `f₁ ≠ f₂ : (0, E (b m)) ≃ (0, E (b m))` whose associated fuzzy labelings
`μ₁ ≠ μ₂` induce the exact same Lubczonok membership function `E`. -/
theorem exists_ne_reprLabelingOfBasis_inducedLubczonok_eq {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (h0 : E 0 = 1)
    (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (hb_lt_one : ∀ i : Fin (m + 1), E (b i) < 1)
    (hb_pos : ∀ i : Fin (m + 1), 0 < E (b i))
    (hb_strictAnti : StrictAnti (fun i : Fin (m + 1) ↦ E (b i))) :
    ∃ (f₁ f₂ : Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ) ≃
      Set.Ioo (0 : ℝ) (E (b (Fin.last m)) : ℝ)),
      f₁ ≠ f₂ ∧
      reprLabelingOfBasis E b hb_lt_one f₁ ≠ reprLabelingOfBasis E b hb_lt_one f₂ ∧
      (reprLabelingOfBasis E b hb_lt_one f₁).inducedLubczonok = E.toLFuzzySet ∧
      (reprLabelingOfBasis E b hb_lt_one f₂).inducedLubczonok = E.toLFuzzySet := by
  classical
  let αm : ℝ := (E (b (Fin.last m)) : ℝ)
  have hαm_pos : 0 < αm := hb_pos (Fin.last m)
  have hαm_lt1 : αm < 1 := hb_lt_one (Fin.last m)
  let t₁ : Set.Ioo (0 : ℝ) αm := ⟨αm / 4, by linarith, by linarith⟩
  let t₂ : Set.Ioo (0 : ℝ) αm := ⟨3 * αm / 4, by linarith, by linarith⟩
  have ht12 : t₁ ≠ t₂ := by
    intro h
    have hv := congr_arg Subtype.val h
    dsimp [t₁, t₂] at hv
    linarith
  let f₁ : Set.Ioo (0 : ℝ) αm ≃ Set.Ioo (0 : ℝ) αm := Equiv.refl _
  let f₂ : Set.Ioo (0 : ℝ) αm ≃ Set.Ioo (0 : ℝ) αm := Equiv.swap t₁ t₂
  refine ⟨f₁, f₂, ?_, ?_,
    reprLabelingOfBasis_inducedLubczonok E h0 b hb_lt_one hb_pos hb_strictAnti f₁,
    reprLabelingOfBasis_inducedLubczonok E h0 b hb_lt_one hb_pos hb_strictAnti f₂⟩
  · intro hf
    have h1 := congr_arg (fun g ↦ g t₁) hf
    simp only [f₁, f₂, Equiv.swap_apply_left] at h1
    exact ht12 h1
  · intro hμ
    let β₁ : Set.Ioc (0 : ℝ) 1 := ⟨αm / 4, by linarith, by linarith⟩
    have hnot_grade : ¬ ∃ i : Fin (m + 1), posUnitToUnit β₁ = E (b i) := by
      rintro ⟨i, hi⟩
      have hval : (β₁ : ℝ) = (E (b i) : ℝ) := congr_arg Subtype.val hi
      have hmin_le : αm ≤ (E (b i) : ℝ) := hb_strictAnti.antitone (Fin.le_last i)
      dsimp [β₁] at hval
      linarith
    have hlt_β₁ : β₁.1 < (E (b (Fin.last m)) : ℝ) := by dsimp [β₁]; linarith
    have hev := congr_arg (fun μ ↦ μ β₁ 0) hμ
    change basisRepVector E b f₁ β₁ = basisRepVector E b f₂ β₁ at hev
    have hv1 : basisRepVector E b f₁ β₁ = b (Fin.last m) := by
      unfold basisRepVector
      simp only [hnot_grade, hlt_β₁, ↓reduceDIte]
      rw [ite_eq_left_iff]
      intro hnot
      exfalso
      apply hnot
      change αm / 4 < αm / 2
      linarith
    have hv2 : basisRepVector E b f₂ β₁ = 0 := by
      unfold basisRepVector
      simp only [hnot_grade, hlt_β₁, ↓reduceDIte]
      rw [ite_eq_right_iff]
      intro hlt2
      exfalso
      have ht_eq : (⟨β₁.1, β₁.2.1, hlt_β₁⟩ : Set.Ioo (0 : ℝ) αm) = t₁ := rfl
      rw [ht_eq] at hlt2
      change (Equiv.swap t₁ t₂ t₁).1 < αm / 2 at hlt2
      rw [Equiv.swap_apply_left] at hlt2
      change 3 * αm / 4 < αm / 2 at hlt2
      linarith
    rw [hv1, hv2] at hev
    exact b.ne_zero (Fin.last m) hev

/-- **Infinitely many representing fuzzy labelings (`Example 5.3` general principle)**:
For any Lubczonok fuzzy vector space `(V, E)` with `E 0 = 1` admitting a basis
`b : Module.Basis (Fin (m + 1)) 𝕜 V` with `1 > E (b 0) > ⋯ > E (b m) > 0`, there are
infinitely many distinct fuzzy labelings on `⊥ : Submodule 𝕜 V` inducing `E.toLFuzzySet`. -/
theorem infinite_reprLabelingOfBasis_inducedLubczonok_eq {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (h0 : E 0 = 1)
    (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (hb_lt_one : ∀ i : Fin (m + 1), E (b i) < 1)
    (hb_pos : ∀ i : Fin (m + 1), 0 < E (b i))
    (hb_strictAnti : StrictAnti (fun i : Fin (m + 1) ↦ E (b i))) :
    Set.Infinite
      {μ : FuzzyLabeling (⊥ : Submodule 𝕜 V) | μ.inducedLubczonok = E.toLFuzzySet} := by
  classical
  let αm : ℝ := (E (b (Fin.last m)) : ℝ)
  have hαm_pos : 0 < αm := hb_pos (Fin.last m)
  have hαm_lt1 : αm < 1 := hb_lt_one (Fin.last m)
  let s : ℕ → Set.Ioo (0 : ℝ) αm := fun n ↦
    ⟨αm / ((n : ℝ) + 4), by positivity,
      div_lt_self hαm_pos (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])⟩
  let t₀ : Set.Ioo (0 : ℝ) αm := ⟨3 * αm / 4, by linarith, by linarith⟩
  let f : ℕ → Set.Ioo (0 : ℝ) αm ≃ Set.Ioo (0 : ℝ) αm := fun n ↦ Equiv.swap (s n) t₀
  let μs : ℕ → FuzzyLabeling (⊥ : Submodule 𝕜 V) :=
    fun n ↦ reprLabelingOfBasis E b hb_lt_one (f n)
  refine Set.infinite_of_injective_forall_mem (f := μs) ?_ fun n ↦
    reprLabelingOfBasis_inducedLubczonok E h0 b hb_lt_one hb_pos hb_strictAnti (f n)
  intro n₁ n₂ hμ
  by_contra hne
  have hs_ne : s n₁ ≠ s n₂ := by
    intro h
    have hv : (s n₁).1 = (s n₂).1 := congr_arg Subtype.val h
    dsimp [s] at hv
    rw [div_eq_div_iff (by positivity) (by positivity)] at hv
    have hinv : (n₂ : ℝ) + 4 = (n₁ : ℝ) + 4 := mul_left_cancel₀ hαm_pos.ne' hv
    exact hne (Nat.cast_injective (R := ℝ) (by linarith)).symm
  have hs_ne_t₀ : s n₁ ≠ t₀ := by
    intro h
    have hv : (s n₁).1 = t₀.1 := congr_arg Subtype.val h
    dsimp [s, t₀] at hv
    have hlt : αm / ((n₁ : ℝ) + 4) < αm / 2 := by
      rw [div_lt_div_iff_of_pos_left hαm_pos (by positivity) (by norm_num)]
      linarith [show (0 : ℝ) ≤ n₁ from Nat.cast_nonneg n₁]
    linarith
  let β : Set.Ioc (0 : ℝ) 1 :=
    ⟨(s n₁).1, (s n₁).2.1, (s n₁).2.2.le.trans (hb_lt_one (Fin.last m)).le⟩
  have hnot_grade : ¬ ∃ i : Fin (m + 1), posUnitToUnit β = E (b i) := by
    rintro ⟨i, hi⟩
    have hval : (β : ℝ) = (E (b i) : ℝ) := congr_arg Subtype.val hi
    have hmin_le : αm ≤ (E (b i) : ℝ) := hb_strictAnti.antitone (Fin.le_last i)
    have hlt_αm : (β : ℝ) < αm := (s n₁).2.2
    linarith
  have hlt_β : β.1 < (E (b (Fin.last m)) : ℝ) := (s n₁).2.2
  have hev := congr_arg (fun μ ↦ μ β 0) hμ
  change basisRepVector E b (f n₁) β = basisRepVector E b (f n₂) β at hev
  have hv1 : basisRepVector E b (f n₁) β = 0 := by
    unfold basisRepVector
    simp only [hnot_grade, hlt_β, ↓reduceDIte]
    rw [ite_eq_right_iff]
    intro hlt2
    exfalso
    have hsub : (⟨β.1, β.2.1, hlt_β⟩ : Set.Ioo (0 : ℝ) αm) = s n₁ := rfl
    rw [hsub] at hlt2
    change (Equiv.swap (s n₁) t₀ (s n₁)).1 < αm / 2 at hlt2
    rw [Equiv.swap_apply_left] at hlt2
    change 3 * αm / 4 < αm / 2 at hlt2
    linarith
  have hv2 : basisRepVector E b (f n₂) β = b (Fin.last m) := by
    unfold basisRepVector
    simp only [hnot_grade, hlt_β, ↓reduceDIte]
    rw [ite_eq_left_iff]
    intro hnot
    exfalso
    apply hnot
    have hsub : (⟨β.1, β.2.1, hlt_β⟩ : Set.Ioo (0 : ℝ) αm) = s n₁ := rfl
    rw [hsub]
    change (Equiv.swap (s n₂) t₀ (s n₁)).1 < αm / 2
    rw [Equiv.swap_apply_of_ne_of_ne hs_ne hs_ne_t₀]
    dsimp [s]
    rw [div_lt_div_iff_of_pos_left hαm_pos (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ n₁ from Nat.cast_nonneg n₁]
  rw [hv1, hv2] at hev
  exact b.ne_zero (Fin.last m) hev.symm

end BasisRepresentation

section Theorem52Counterexamples

open scoped BigOperators

/-- **Counterexample 1 to literal `Theorem 5.2`**: For any Lubczonok fuzzy vector space `(V, E)`
with a basis `b : Module.Basis (Fin (m + 1)) 𝕜 V` satisfying `1 > E (b 0) > ⋯ > E (b m) > 0` and
any vector `x = ∑ i, c i • b i` with all `c i ≠ 0`, every fuzzy labeling `μ` on
`X = Submodule.span 𝕜 {x}` satisfies `μ.inducedLubczonok x = 1`, whereas `E x = E (b (Fin.last m))
< 1`, so `μ.inducedLubczonok ≠ E.toLFuzzySet`. -/
theorem exists_counterexample_theorem52_general {𝕜 V : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {m : ℕ}
    (E : LubczonokFuzzyVectorSpace 𝕜 V) (b : Module.Basis (Fin (m + 1)) 𝕜 V)
    (hb_lt_one : ∀ i : Fin (m + 1), E (b i) < 1)
    (hb_strictAnti : StrictAnti (fun i : Fin (m + 1) ↦ E (b i)))
    (c : Fin (m + 1) → 𝕜) (hc : ∀ i : Fin (m + 1), c i ≠ 0) :
    let x : V := ∑ i : Fin (m + 1), c i • b i
    let X : Submodule 𝕜 V := Submodule.span 𝕜 {x}
    ∀ μ : FuzzyLabeling X,
      μ.inducedLubczonok x = 1 ∧ E x = E (b (Fin.last m)) ∧ μ.inducedLubczonok x ≠ E x := by
  classical
  intro x X μ
  have hx_mem : x ∈ X := Submodule.subset_span (Set.mem_singleton x)
  have h1_mem : posUnitOne ∈ {α : Set.Ioc (0 : ℝ) 1 | x ∈ μ.tailSubspace α} := by
    rw [Set.mem_ofPred_eq, μ.tailSubspace_one_eq]
    exact hx_mem
  have hμx : μ.inducedLubczonok x = 1 :=
    sSupPosUnit_eq_one_of_posUnitOne_mem h1_mem
  have hsupp : Finset.univ.filter (fun i : Fin (m + 1) ↦ c i ≠ 0) = Finset.univ := by
    ext i
    simp [hc i]
  have hs : (Finset.univ.filter (fun i : Fin (m + 1) ↦ c i ≠ 0)).Nonempty :=
    ⟨0, by simp [hc 0]⟩
  have hEx : E x = E (b (Fin.last m)) := by
    rw [show x = ∑ i : Fin (m + 1), c i • b i from rfl,
      E.isLubczonokFuzzySubspace.apply_sum_smul_eq_inf_support
        (fun i j hij ↦ hb_strictAnti.injective.ne hij) hs]
    refine le_antisymm ?_ ?_
    · exact Finset.inf'_le _ (by simp [hc (Fin.last m)])
    · refine Finset.le_inf' hs _ fun i _ ↦ ?_
      exact hb_strictAnti.antitone (Fin.le_last i)
  refine ⟨hμx, hEx, ?_⟩
  rw [hμx, hEx]
  exact (hb_lt_one (Fin.last m)).ne.symm

/-- **Counterexample 2 to literal `Theorem 5.2` (concrete `Example 5.3` setting in `ℝ²`)**:
In `V = EuclideanSpace ℝ (Fin 2)` with `E(e₁) = 4/5`, `E(e₂) = 2/5`, and `x = e₁ + e₂`, we have
`E x = 2/5`, whereas every fuzzy labeling `μ` on `Submodule.span ℝ {x}` satisfies
`μ.inducedLubczonok x = 1 ≠ E x`. -/
theorem exists_counterexample_example51_finTwo :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let x : EuclideanSpace ℝ (Fin 2) := e₁ + e₂
    let X : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {x}
    witnessLubczonokFinTwo e₁ = ⟨4 / 5, by norm_num, by norm_num⟩ ∧
    witnessLubczonokFinTwo e₂ = ⟨2 / 5, by norm_num, by norm_num⟩ ∧
    witnessLubczonokFinTwo x = ⟨2 / 5, by norm_num, by norm_num⟩ ∧
    ∀ μ : FuzzyLabeling X,
      μ.inducedLubczonok x = 1 ∧ μ.inducedLubczonok x ≠ witnessLubczonokFinTwo x := by
  intro e₁ e₂ x X
  have he₁0 : e₁ ≠ 0 := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp (0 : Fin 2)) h
    simp [e₁] at h0
  have he₁1 : e₁.ofLp 1 = 0 := by simp [e₁]
  have he₂1 : e₂.ofLp 1 ≠ 0 := by simp [e₂]
  have hx1 : x.ofLp 1 ≠ 0 := by simp [x, e₁, e₂]
  have hEe₁ : witnessLubczonokFinTwo e₁ = ⟨4 / 5, by norm_num, by norm_num⟩ :=
    witnessGradeFinTwo_axis he₁0 he₁1
  have hEe₂ : witnessLubczonokFinTwo e₂ = ⟨2 / 5, by norm_num, by norm_num⟩ :=
    witnessGradeFinTwo_off he₂1
  have hEx : witnessLubczonokFinTwo x = ⟨2 / 5, by norm_num, by norm_num⟩ :=
    witnessGradeFinTwo_off hx1
  refine ⟨hEe₁, hEe₂, hEx, fun μ ↦ ?_⟩
  have hx_mem : x ∈ X := Submodule.subset_span (Set.mem_singleton x)
  have h1_mem : posUnitOne ∈ {α : Set.Ioc (0 : ℝ) 1 | x ∈ μ.tailSubspace α} := by
    rw [Set.mem_ofPred_eq, μ.tailSubspace_one_eq]
    exact hx_mem
  have hμx : μ.inducedLubczonok x = 1 :=
    sSupPosUnit_eq_one_of_posUnitOne_mem h1_mem
  refine ⟨hμx, ?_⟩
  rw [hμx, hEx]
  intro h
  have hv : (1 : ℝ) = 2 / 5 := congr_arg Subtype.val h
  norm_num at hv

/-- **Counterexample 3 to literal `Theorem 5.2` (necessity of `E 0 = 1`)**:
There exists a Lubczonok fuzzy vector space `(ℝ², E)` admitting a basis `{e₀, e₁}` with
`1 > E e₀ > E e₁ > 0` and `E 0 = 4/5 < 1`, for which no fuzzy labeling `μ` on any subspace
`X ≤ ℝ²` satisfies `μ.inducedLubczonok = E.toLFuzzySet`
(since `μ.inducedLubczonok 0 = 1`). -/
theorem exists_counterexample_theorem52_not_normal :
    ∃ (E : LubczonokFuzzyVectorSpace ℝ (EuclideanSpace ℝ (Fin 2)))
      (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i : Fin 2, E (b i) < 1) ∧
      (∀ i : Fin 2, 0 < E (b i)) ∧
      StrictAnti (fun i : Fin 2 ↦ E (b i)) ∧
      E 0 < 1 ∧
      ∀ (X : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (μ : FuzzyLabeling X),
        μ.inducedLubczonok ≠ E.toLFuzzySet := by
  let g : EuclideanSpace ℝ (Fin 2) → unitInterval := fun v ↦
    if v = 0 then ⟨4 / 5, by norm_num, by norm_num⟩
    else if v.ofLp 1 = 0 then ⟨3 / 5, by norm_num, by norm_num⟩
    else ⟨2 / 5, by norm_num, by norm_num⟩
  let E : LubczonokFuzzyVectorSpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { toLFuzzySet := { memGrade := g }
      min_le_linearComb' := fun a b x y ↦ by
        dsimp only [g]
        by_cases hcomb : a • x + b • y = 0
        · simp only [hcomb, ↓reduceIte]
          split_ifs <;> exact min_le_of_left_le (Subtype.mk_le_mk.mpr (by norm_num))
        · by_cases h1 : (a • x + b • y).ofLp 1 = 0
          · simp only [hcomb, h1, ↓reduceIte]
            by_cases hx1 : x.ofLp 1 = 0
            · by_cases hy1 : y.ofLp 1 = 0
              · by_cases hx0 : x = 0
                · subst hx0
                  have hy0 : y ≠ 0 := fun h ↦ hcomb (by simp [h])
                  simp only [hy0, hy1, ↓reduceIte]
                  exact min_le_right _ _
                · simp only [hx0, hx1, ↓reduceIte]
                  exact min_le_left _ _
              · have hy0 : y ≠ 0 := fun h ↦ hy1 (by simp [h])
                simp only [hy0, hy1, ↓reduceIte]
                exact min_le_of_right_le (Subtype.mk_le_mk.mpr (by norm_num))
            · have hx0 : x ≠ 0 := fun h ↦ hx1 (by simp [h])
              simp only [hx0, hx1, ↓reduceIte]
              exact min_le_of_left_le (Subtype.mk_le_mk.mpr (by norm_num))
          · simp only [hcomb, h1, ↓reduceIte]
            by_cases hx1 : x.ofLp 1 = 0
            · have hy1 : y.ofLp 1 ≠ 0 := fun hy1 ↦ h1 (by simp [hx1, hy1])
              have hy0 : y ≠ 0 := fun h ↦ hy1 (by simp [h])
              simp only [hy0, hy1, ↓reduceIte]
              exact min_le_right _ _
            · have hx0 : x ≠ 0 := fun h ↦ hx1 (by simp [h])
              simp only [hx0, hx1, ↓reduceIte]
              exact min_le_left _ _ }
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : E (b 0) = ⟨3 / 5, by norm_num, by norm_num⟩ := by
    have hne : b 0 ≠ 0 := b.ne_zero 0
    have h1 : (b 0).ofLp 1 = 0 := by simp [b]
    change g (b 0) = _
    simp [g, hne, h1]
  have hb1 : E (b 1) = ⟨2 / 5, by norm_num, by norm_num⟩ := by
    have h1 : (b 1).ofLp 1 ≠ 0 := by simp [b]
    have hne : b 1 ≠ 0 := b.ne_zero 1
    change g (b 1) = _
    simp [g, hne, h1]
  refine ⟨E, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change E (b 0) < 1; rw [hb0]; exact Subtype.mk_lt_mk.mpr (by norm_num)
    · change E (b 1) < 1; rw [hb1]; exact Subtype.mk_lt_mk.mpr (by norm_num)
  · intro i
    fin_cases i
    · change 0 < E (b 0); rw [hb0]; exact Subtype.mk_lt_mk.mpr (by norm_num)
    · change 0 < E (b 1); rw [hb1]; exact Subtype.mk_lt_mk.mpr (by norm_num)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    change E (b 1) < E (b 0)
    rw [hb0, hb1]
    exact Subtype.mk_lt_mk.mpr (by norm_num)
  · have hg0 : g 0 = ⟨4 / 5, by norm_num, by norm_num⟩ := by simp [g]
    change g 0 < 1
    rw [hg0]
    exact Subtype.mk_lt_mk.mpr (by norm_num)
  · intro X μ heq
    have h0 := congr_arg
      (fun u : FuzzySet.LFuzzySet unitInterval (EuclideanSpace ℝ (Fin 2)) ↦ u 0) heq
    rw [μ.inducedLubczonok_zero] at h0
    change (1 : unitInterval) = g 0 at h0
    have hv : (1 : ℝ) = 4 / 5 := by simpa [g] using congr_arg Subtype.val h0
    norm_num at hv

end Theorem52Counterexamples

end Papers.arxiv_2607_20563
