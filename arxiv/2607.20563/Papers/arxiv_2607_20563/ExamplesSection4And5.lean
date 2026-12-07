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

public import Papers.arxiv_2607_20563.ExamplesSection3
public import Papers.arxiv_2607_20563.Representation

/-!
# Worked Examples and Diagram for Sections 4–5 (`arXiv:2607.20563`)

This module formalizes the worked examples, nested filtration diagram, and computational remarks
from Sections 4 and 5 of Daraby and Haddadzadeh (`arXiv:2607.20563v1`):

1. **`Example 4.3` and `Figure 1` (lines 1222--1259)**:
   - `example41Labeling` on $V = \mathbb{R}^4$: proves the exact piecewise tail-space filtration
     $\widetilde{X}_1 = \mathrm{span}\{e_1, e_2\} \subsetneq
      \widetilde{X}_{1/2} = \mathrm{span}\{e_1, e_2, e_3\} \subsetneq
      \widetilde{X}_{1/4} = \mathbb{R}^4$
     with dimension profile jumps $2 \to 3 \to 4$ at $\alpha = \tfrac{1}{2}$ and
     $\alpha = \tfrac{1}{4}$.
2. **`Remark 5.1` (lines 1385--1436)**:
   - `remark51Labeling` on $\mathbb{R}^2$ given by $\mu(\alpha, (x_1, x_2)) = (\alpha x_1,
     \alpha^2 x_2)$: proves $\dim \mathrm{span}(\widetilde{x}) = 1$ for $x = (1, 0)$ while
     $\dim \mathrm{span}(\widetilde{y}) = 2$ for $y = (1, 1)$.
3. **`Example 5.3` (lines 1546--1632)**:
   - `example51QuadBijection` ($f_2(t) = t^2 / 0.4$ on $(0, 0.4)$) vs. identity $f_1(t) = t$:
     yields distinct fuzzy labelings $\mu_1 \ne \mu_2$ inducing the exact same Lubczonok fuzzy
     vector space on $\mathbb{R}^2$ with $\nu(e_1) = 0.8$ and $\nu(e_2) = 0.4$, and
     `example53_infinite_distinct_labelings_same_lubczonok` proves there are infinitely many
     (`Set.Infinite`) distinct fuzzy labelings inducing `witnessLubczonokFinTwo`.

## Main declarations

- `example41Labeling`, `example41_dimensionProfile_cases`, `example41_figure1_filtration`.
- `remark51Labeling`, `remark51_finrank_span_e0`, `remark51_finrank_span_diag`.
- `example51QuadBijection`, `example51_distinct_labelings_same_lubczonok`,
  `example53_infinite_distinct_labelings_same_lubczonok`.

## Source correspondence

Corresponds to `FUZZY_VECTOR.tex`:
- Section 4 (`Example 4.3` and `Figure 1` inline TikZ diagram, lines 1222--1259).
- Section 5 (`Remark 5.1` lines 1385--1436, `Example 5.3` lines 1546--1632).
-/

public section

namespace Papers.arxiv_2607_20563

open unitInterval

section Example41AndFigure1

/-- Explicit fuzzy labeling on `span {e₁, e₂} ≤ ℝ⁴` realizing the tail-space filtration of
`Example 4.3` and `Figure 1`:
`μ(α, x) = x` for `1/2 < α ≤ 1`, `x + x₁ e₃` for `1/4 < α ≤ 1/2`, and `x + x₁ e₄` for
`0 < α ≤ 1/4`. -/
@[expose] noncomputable def example41Labeling : FuzzyLabeling example31Subspace where
  label α x := by
    classical
    exact if (1 / 2 : ℝ) < α.1 then x.1
      else if (1 / 4 : ℝ) < α.1 then x.1 + (x.1.ofLp 0) • stdBasisFour 2
      else x.1 + (x.1.ofLp 0) • stdBasisFour 3
  label_one x := by
    classical
    dsimp only
    have hgt : (1 / 2 : ℝ) < posUnitOne.1 := by norm_num [val_posUnitOne]
    simp only [hgt, ↓reduceIte]

/-- Pointwise evaluation formula for `example41Labeling`. -/
lemma example41Labeling_apply (α : Set.Ioc (0 : ℝ) 1) (x : example31Subspace) :
    example41Labeling α x =
      if (1 / 2 : ℝ) < α.1 then x.1
      else if (1 / 4 : ℝ) < α.1 then x.1 + (x.1.ofLp 0) • stdBasisFour 2
      else x.1 + (x.1.ofLp 0) • stdBasisFour 3 := by
  classical
  unfold example41Labeling
  dsimp only [FuzzyLabeling.coe_mk]

/-- **Example 4.3 (all three piecewise regimes of tail spaces and dimension profile)**:
- For `1/2 < α ≤ 1`: `X̃_α = span {e₁, e₂}` and `δ(α) = 2`.
- For `1/4 < α ≤ 1/2`: `X̃_α = span {e₁, e₂, e₃}` and `δ(α) = 3`.
- For `0 < α ≤ 1/4`: `X̃_α = ℝ⁴` and `δ(α) = 4`. -/
theorem example41_dimensionProfile_cases :
    (∀ α : Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) < α.1 →
      example41Labeling.tailSubspace α = Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1} ∧
        example41Labeling.dimensionProfile α = 2) ∧
    (∀ α : Set.Ioc (0 : ℝ) 1, (1 / 4 : ℝ) < α.1 → α.1 ≤ (1 / 2 : ℝ) →
      example41Labeling.tailSubspace α =
          Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1, stdBasisFour 2} ∧
        example41Labeling.dimensionProfile α = 3) ∧
    (∀ α : Set.Ioc (0 : ℝ) 1, α.1 ≤ (1 / 4 : ℝ) →
      example41Labeling.tailSubspace α = ⊤ ∧
        example41Labeling.dimensionProfile α = 4) := by
  have he0 : stdBasisFour 0 ∈ example31Subspace := Submodule.subset_span (by simp)
  have he1 : stdBasisFour 1 ∈ example31Subspace := Submodule.subset_span (by simp)
  have hgt_half : ∀ α : Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) < α.1 →
      example41Labeling.tailSubspace α = Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1} := by
    intro α hα
    apply le_antisymm
    · rw [FuzzyLabeling.tailSubspace_def, Submodule.span_le]
      rintro _ ⟨β, x, hαβ, rfl⟩
      have hβ : (1 / 2 : ℝ) < β.1 := lt_of_lt_of_le hα hαβ
      classical
      dsimp only [example41Labeling]
      simp only [hβ, ↓reduceIte]
      exact x.2
    · exact le_trans (le_of_eq example41Labeling.tailSubspace_one_eq.symm)
        (example41Labeling.tailSubspace_antitone (le_posUnitOne α))
  have hmid : ∀ α : Set.Ioc (0 : ℝ) 1, (1 / 4 : ℝ) < α.1 → α.1 ≤ (1 / 2 : ℝ) →
      example41Labeling.tailSubspace α =
        Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1, stdBasisFour 2} := by
    intro α hα_gt hα_le
    apply le_antisymm
    · rw [FuzzyLabeling.tailSubspace_def, Submodule.span_le]
      rintro _ ⟨β, x, hαβ, rfl⟩
      have hβ_gt : (1 / 4 : ℝ) < β.1 := lt_of_lt_of_le hα_gt hαβ
      have hsub12 : example31Subspace ≤
          Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1, stdBasisFour 2} :=
        Submodule.span_mono (by intro z hz; simp at hz ⊢; tauto)
      classical
      dsimp only [example41Labeling]
      split_ifs with hβ_half
      · exact hsub12 x.2
      · refine Submodule.add_mem _ (hsub12 x.2) ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      have he0_mem : stdBasisFour 0 ∈ example41Labeling.tailSubspace α :=
        Submodule.subset_span ⟨posUnitOne, ⟨stdBasisFour 0, he0⟩, le_posUnitOne α,
          example41Labeling.apply_posUnitOne ⟨stdBasisFour 0, he0⟩⟩
      have he1_mem : stdBasisFour 1 ∈ example41Labeling.tailSubspace α :=
        Submodule.subset_span ⟨posUnitOne, ⟨stdBasisFour 1, he1⟩, le_posUnitOne α,
          example41Labeling.apply_posUnitOne ⟨stdBasisFour 1, he1⟩⟩
      have hgen2 : stdBasisFour 0 + stdBasisFour 2 ∈ example41Labeling.tailSubspace α := by
        refine Submodule.subset_span ⟨α, ⟨stdBasisFour 0, he0⟩, le_rfl, ?_⟩
        classical
        dsimp only [example41Labeling]
        have hnlt : ¬ (1 / 2 : ℝ) < α.1 := not_lt.mpr hα_le
        simp only [hnlt, hα_gt, stdBasisFour_apply, ↓reduceIte, one_smul]
      have he2_mem : stdBasisFour 2 ∈ example41Labeling.tailSubspace α := by
        simpa using (example41Labeling.tailSubspace α).sub_mem hgen2 he0_mem
      rintro z (rfl | hmem)
      · exact he0_mem
      · rcases hmem with rfl | hmem2
        · exact he1_mem
        · rw [Set.mem_singleton_iff] at hmem2
          subst hmem2
          exact he2_mem
  have hbot : ∀ α : Set.Ioc (0 : ℝ) 1, α.1 ≤ (1 / 4 : ℝ) →
      example41Labeling.tailSubspace α = ⊤ := by
    intro α hα
    rw [eq_top_iff]
    intro v _
    have he0_mem : stdBasisFour 0 ∈ example41Labeling.tailSubspace α :=
      Submodule.subset_span ⟨posUnitOne, ⟨stdBasisFour 0, he0⟩, le_posUnitOne α,
        example41Labeling.apply_posUnitOne ⟨stdBasisFour 0, he0⟩⟩
    have he1_mem : stdBasisFour 1 ∈ example41Labeling.tailSubspace α :=
      Submodule.subset_span ⟨posUnitOne, ⟨stdBasisFour 1, he1⟩, le_posUnitOne α,
        example41Labeling.apply_posUnitOne ⟨stdBasisFour 1, he1⟩⟩
    let half : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have hα_half : α ≤ half := Subtype.mk_le_mk.mpr (by linarith)
    have hgen2 : stdBasisFour 0 + stdBasisFour 2 ∈ example41Labeling.tailSubspace α := by
      refine Submodule.subset_span ⟨half, ⟨stdBasisFour 0, he0⟩, hα_half, ?_⟩
      classical
      dsimp only [example41Labeling]
      have hn1 : ¬ (1 / 2 : ℝ) < half.1 := by norm_num [half]
      have hgt2 : (1 / 4 : ℝ) < half.1 := by norm_num [half]
      simp only [hn1, hgt2, stdBasisFour_apply, ↓reduceIte, one_smul]
    have he2_mem : stdBasisFour 2 ∈ example41Labeling.tailSubspace α := by
      simpa using (example41Labeling.tailSubspace α).sub_mem hgen2 he0_mem
    have hgen3 : stdBasisFour 0 + stdBasisFour 3 ∈ example41Labeling.tailSubspace α := by
      refine Submodule.subset_span ⟨α, ⟨stdBasisFour 0, he0⟩, le_rfl, ?_⟩
      classical
      dsimp only [example41Labeling]
      have hn1 : ¬ (1 / 2 : ℝ) < α.1 := by linarith
      have hn2 : ¬ (1 / 4 : ℝ) < α.1 := not_lt.mpr hα
      simp only [hn1, hn2, stdBasisFour_apply, ↓reduceIte, one_smul]
    have he3_mem : stdBasisFour 3 ∈ example41Labeling.tailSubspace α := by
      simpa using (example41Labeling.tailSubspace α).sub_mem hgen3 he0_mem
    have hv : v = (v.ofLp 0) • stdBasisFour 0 + (v.ofLp 1) • stdBasisFour 1 +
        (v.ofLp 2) • stdBasisFour 2 + (v.ofLp 3) • stdBasisFour 3 := by
      ext i; fin_cases i <;> simp [stdBasisFour_apply]
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact (example41Labeling.tailSubspace α).smul_mem _ he0_mem
    · exact (example41Labeling.tailSubspace α).smul_mem _ he1_mem
    · exact (example41Labeling.tailSubspace α).smul_mem _ he2_mem
    · exact (example41Labeling.tailSubspace α).smul_mem _ he3_mem
  refine ⟨fun α hα ↦ ⟨hgt_half α hα, ?_⟩,
    fun α h1 h2 ↦ ⟨hmid α h1 h2, ?_⟩,
    fun α hα ↦ ⟨hbot α hα, ?_⟩⟩
  · rw [FuzzyLabeling.dimensionProfile_def, hgt_half α hα]
    have hcomp : stdBasisFour ∘ (![0, 1] : Fin 2 → Fin 4) =
        ![stdBasisFour 0, stdBasisFour 1] := by
      ext i; fin_cases i <;> rfl
    have hli : LinearIndependent ℝ ![stdBasisFour 0, stdBasisFour 1] := by
      rw [← hcomp]
      exact linearIndependent_stdBasisFour.comp (![0, 1] : Fin 2 → Fin 4) (by decide)
    have hrange : Set.range ![stdBasisFour 0, stdBasisFour 1] =
        {stdBasisFour 0, stdBasisFour 1} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  · rw [FuzzyLabeling.dimensionProfile_def, hmid α h1 h2]
    have hcomp : stdBasisFour ∘ (![0, 1, 2] : Fin 3 → Fin 4) =
        ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 2] := by
      ext i; fin_cases i <;> rfl
    have hli : LinearIndependent ℝ ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 2] := by
      rw [← hcomp]
      exact linearIndependent_stdBasisFour.comp (![0, 1, 2] : Fin 3 → Fin 4) (by decide)
    have hrange : Set.range ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 2] =
        {stdBasisFour 0, stdBasisFour 1, stdBasisFour 2} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff, or_false]
      tauto
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  · rw [FuzzyLabeling.dimensionProfile_def, hbot α hα, finrank_top]
    simp [EuclideanSpace]

/-- **Figure 1 (nested filtration diagram of `Example 4.3`)**:
`X̃_1 = span {e₁, e₂} (dim 2) < X̃_{1/2} = span {e₁, e₂, e₃} (dim 3) < X̃_{1/4} = V (dim 4)`. -/
theorem example41_figure1_filtration :
    let a1 : Set.Ioc (0 : ℝ) 1 := posUnitOne
    let a2 : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let a3 : Set.Ioc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
    example41Labeling.tailSubspace a1 < example41Labeling.tailSubspace a2 ∧
    example41Labeling.tailSubspace a2 < example41Labeling.tailSubspace a3 ∧
    example41Labeling.tailSubspace a3 = ⊤ ∧
    example41Labeling.dimensionProfile a1 = 2 ∧
    example41Labeling.dimensionProfile a2 = 3 ∧
    example41Labeling.dimensionProfile a3 = 4 := by
  intro a1 a2 a3
  obtain ⟨h1, h2, h3⟩ := example41_dimensionProfile_cases
  obtain ⟨_, h1_dim⟩ := h1 a1 (by norm_num [a1, val_posUnitOne])
  obtain ⟨_, h2_dim⟩ := h2 a2 (by norm_num [a2]) (by norm_num [a2])
  obtain ⟨h3_sp, h3_dim⟩ := h3 a3 (by norm_num [a3])
  have h12_le : example41Labeling.tailSubspace a1 ≤ example41Labeling.tailSubspace a2 :=
    example41Labeling.tailSubspace_antitone
      (Subtype.mk_le_mk.mpr (by norm_num [a1, a2, val_posUnitOne]))
  have h23_le : example41Labeling.tailSubspace a2 ≤ example41Labeling.tailSubspace a3 :=
    example41Labeling.tailSubspace_antitone (Subtype.mk_le_mk.mpr (by norm_num [a2, a3]))
  refine ⟨lt_of_le_of_ne h12_le ?_, lt_of_le_of_ne h23_le ?_, h3_sp, h1_dim, h2_dim, h3_dim⟩
  · intro heq
    have hd := congr_arg (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) ↦ Module.finrank ℝ W) heq
    change example41Labeling.dimensionProfile a1 = example41Labeling.dimensionProfile a2 at hd
    omega
  · intro heq
    have hd := congr_arg (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) ↦ Module.finrank ℝ W) heq
    change example41Labeling.dimensionProfile a2 = example41Labeling.dimensionProfile a3 at hd
    omega

end Example41AndFigure1

section Remark51AndExample51

/-- The polynomial labeling `μ(α, (x₁, x₂)) = (α x₁, α² x₂)` on `ℝ²` from `Remark 5.1`. -/
@[expose] noncomputable def remark51Labeling :
    FuzzyLabeling (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) where
  label α x := ((α : ℝ) * x.1.ofLp 0) • stdBasisTwo 0 +
    ((α : ℝ) ^ 2 * x.1.ofLp 1) • stdBasisTwo 1
  label_one x := by
    ext i
    fin_cases i <;> simp [val_posUnitOne, stdBasisTwo_apply]

/-- Pointwise evaluation formula for `remark51Labeling`. -/
lemma remark51Labeling_apply (α : Set.Ioc (0 : ℝ) 1)
    (x : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))) :
    remark51Labeling α x =
      ((α : ℝ) * x.1.ofLp 0) • stdBasisTwo 0 +
        ((α : ℝ) ^ 2 * x.1.ofLp 1) • stdBasisTwo 1 := rfl

/-- **Remark 5.1 (1)**: Starting from `x = (1, 0)`, `span(x̃) = span {(1, 0)}` is
1-dimensional. -/
theorem remark51_finrank_span_e0 :
    let x : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨stdBasisTwo 0, trivial⟩
    Submodule.span ℝ (remark51Labeling.fuzzyVectorOf x).supportSet =
      Submodule.span ℝ {stdBasisTwo 0} ∧
    Module.finrank ℝ (Submodule.span ℝ (remark51Labeling.fuzzyVectorOf x).supportSet) = 1 := by
  intro x
  have hsp : Submodule.span ℝ (remark51Labeling.fuzzyVectorOf x).supportSet =
      Submodule.span ℝ {stdBasisTwo 0} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      have hv : remark51Labeling.fuzzyVectorOf x α = (α : ℝ) • stdBasisTwo 0 := by
        ext i
        fin_cases i <;> simp [remark51Labeling, x, stdBasisTwo_apply]
      rw [hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.subset_span ⟨posUnitOne, ?_⟩
      simp [remark51Labeling.apply_posUnitOne, x]
  refine ⟨hsp, ?_⟩
  rw [hsp, finrank_span_singleton stdBasisTwo_zero_ne_zero]

/-- **Remark 5.1 (2)**: Starting from `y = (1, 1)`, `(1, 1)` and `(1/2, 1/4)` are linearly
independent and `span(ỹ) = ℝ²` has dimension `2`. -/
theorem remark51_finrank_span_diag :
    let y : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨stdBasisTwo 0 + stdBasisTwo 1, trivial⟩
    Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet = ⊤ ∧
    Module.finrank ℝ (Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet) = 2 := by
  intro y
  have h1_mem : stdBasisTwo 0 + stdBasisTwo 1 ∈
      Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet :=
    Submodule.subset_span ⟨posUnitOne, remark51Labeling.apply_posUnitOne y⟩
  let half : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf_val : remark51Labeling.fuzzyVectorOf y half =
      (1 / 2 : ℝ) • stdBasisTwo 0 + (1 / 4 : ℝ) • stdBasisTwo 1 := by
    ext i
    fin_cases i <;> simp [remark51Labeling, y, half, stdBasisTwo_apply]; norm_num
  have h2_mem : (1 / 2 : ℝ) • stdBasisTwo 0 + (1 / 4 : ℝ) • stdBasisTwo 1 ∈
      Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet := by
    rw [← hhalf_val]
    exact Submodule.subset_span ⟨half, rfl⟩
  have he0_mem :
      stdBasisTwo 0 ∈ Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet := by
    have h := (Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet).sub_mem
      h1_mem ((Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet).smul_mem
        (4 : ℝ) h2_mem)
    have heq : (stdBasisTwo 0 + stdBasisTwo 1) -
        (4 : ℝ) • ((1 / 2 : ℝ) • stdBasisTwo 0 + (1 / 4 : ℝ) • stdBasisTwo 1) =
        -stdBasisTwo 0 := by
      ext i
      fin_cases i <;> simp [PiLp.sub_apply, stdBasisTwo_apply]; norm_num
    rw [heq] at h
    simpa using (Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet).neg_mem h
  have he1_mem :
      stdBasisTwo 1 ∈ Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet := by
    simpa using (Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet).sub_mem
      h1_mem he0_mem
  have htop : Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (v.ofLp 0) • stdBasisTwo 0 + (v.ofLp 1) • stdBasisTwo 1 := by
      ext i; fin_cases i <;> simp [stdBasisTwo_apply]
    rw [hv]
    exact (Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet).add_mem
      ((Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet).smul_mem _ he0_mem)
      ((Submodule.span ℝ (remark51Labeling.fuzzyVectorOf y).supportSet).smul_mem _ he1_mem)
  refine ⟨htop, ?_⟩
  rw [htop, finrank_top]
  simp [EuclideanSpace]

/-- The quadratic bijection `f₂(t) = t² / (2 / 5)` on `(0, 2/5)` from `Example 5.3` (`0.4 = 2/5`,
`0.8 = 4/5`). -/
@[expose] noncomputable def example51QuadBijection :
    Set.Ioo (0 : ℝ) (2 / 5 : ℝ) ≃ Set.Ioo (0 : ℝ) (2 / 5 : ℝ) where
  toFun t := ⟨t.1 ^ 2 / (2 / 5),
    by have := t.2.1; positivity,
    by
      have ht0 : 0 < t.1 := t.2.1
      have ht1 : t.1 < 2 / 5 := t.2.2
      rw [div_lt_iff₀ (by norm_num)]
      nlinarith⟩
  invFun s := ⟨Real.sqrt ((2 / 5) * s.1),
    Real.sqrt_pos.mpr (by have := s.2.1; positivity),
    by
      have hs0 : 0 < s.1 := s.2.1
      have hs1 : s.1 < 2 / 5 := s.2.2
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith⟩
  left_inv t := by
    ext
    dsimp only
    have hmul : (2 / 5 : ℝ) * (t.1 ^ 2 / (2 / 5)) = t.1 ^ 2 := by ring
    rw [hmul, Real.sqrt_sq t.2.1.le]
  right_inv s := by
    ext
    dsimp only
    have hnonneg : 0 ≤ (2 / 5 : ℝ) * s.1 := by have := s.2.1; positivity
    rw [Real.sq_sqrt hnonneg]
    ring

/-- Forward evaluation formula for `example51QuadBijection`. -/
@[simp, grind =] lemma example51QuadBijection_apply (t : Set.Ioo (0 : ℝ) (2 / 5 : ℝ)) :
    (example51QuadBijection t : ℝ) = t.1 ^ 2 / (2 / 5) := rfl

/-- Inverse evaluation formula for `example51QuadBijection`. -/
@[simp, grind =] lemma example51QuadBijection_symm_apply (s : Set.Ioo (0 : ℝ) (2 / 5 : ℝ)) :
    (example51QuadBijection.symm s : ℝ) = Real.sqrt ((2 / 5) * s.1) := rfl

/-- **Example 5.3 (two explicit distinct labelings inducing the same Lubczonok space)**:
On `V = ℝ²` with `ν(e₁) = 4/5` (`0.8`) and `ν(e₂) = 2/5` (`0.4`), the identity bijection
`f₁(t) = t` and quadratic bijection `f₂(t) = t² / (2/5)` on `(0, 2/5)` are distinct (`f₁ ≠ f₂`),
produce distinct fuzzy labelings `μ₁ ≠ μ₂`, and both induce `witnessLubczonokFinTwo`. -/
theorem example51_distinct_labelings_same_lubczonok :
    let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hb_lt_one : ∀ i : Fin 2, witnessLubczonokFinTwo (b i) < 1 := by
      intro i
      fin_cases i
      · have h0 : witnessLubczonokFinTwo (b 0) = ⟨4 / 5, by norm_num, by norm_num⟩ :=
          witnessGradeFinTwo_axis (b.ne_zero 0) (by simp [b])
        change witnessLubczonokFinTwo (b 0) < 1
        rw [h0]; exact Subtype.mk_lt_mk.mpr (by norm_num)
      · have h1 : witnessLubczonokFinTwo (b 1) = ⟨2 / 5, by norm_num, by norm_num⟩ :=
          witnessGradeFinTwo_off (by simp [b])
        change witnessLubczonokFinTwo (b 1) < 1
        rw [h1]; exact Subtype.mk_lt_mk.mpr (by norm_num)
    have _hb_pos : ∀ i : Fin 2, 0 < witnessLubczonokFinTwo (b i) := by
      intro i
      fin_cases i
      · have h0 : witnessLubczonokFinTwo (b 0) = ⟨4 / 5, by norm_num, by norm_num⟩ :=
          witnessGradeFinTwo_axis (b.ne_zero 0) (by simp [b])
        change 0 < witnessLubczonokFinTwo (b 0)
        rw [h0]; exact Subtype.mk_lt_mk.mpr (by norm_num)
      · have h1 : witnessLubczonokFinTwo (b 1) = ⟨2 / 5, by norm_num, by norm_num⟩ :=
          witnessGradeFinTwo_off (by simp [b])
        change 0 < witnessLubczonokFinTwo (b 1)
        rw [h1]; exact Subtype.mk_lt_mk.mpr (by norm_num)
    have _hb_strictAnti : StrictAnti (fun i : Fin 2 ↦ witnessLubczonokFinTwo (b i)) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      have h0 : witnessLubczonokFinTwo (b 0) = ⟨4 / 5, by norm_num, by norm_num⟩ :=
        witnessGradeFinTwo_axis (b.ne_zero 0) (by simp [b])
      have h1 : witnessLubczonokFinTwo (b 1) = ⟨2 / 5, by norm_num, by norm_num⟩ :=
        witnessGradeFinTwo_off (by simp [b])
      change witnessLubczonokFinTwo (b 1) < witnessLubczonokFinTwo (b 0)
      rw [h0, h1]
      exact Subtype.mk_lt_mk.mpr (by norm_num)
    have hlast_eq : (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ) = 2 / 5 := by
      have h1 : witnessLubczonokFinTwo (b 1) = ⟨2 / 5, by norm_num, by norm_num⟩ :=
        witnessGradeFinTwo_off (by simp [b])
      exact congr_arg Subtype.val h1
    let eCast : Set.Ioo (0 : ℝ) (2 / 5 : ℝ) ≃o
        Set.Ioo (0 : ℝ) (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ) :=
      Set.orderIsoOfEq _ _ (by rw [hlast_eq])
    let f₁ : Set.Ioo (0 : ℝ) (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ) ≃
        Set.Ioo (0 : ℝ) (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ) :=
      Equiv.refl _
    let f₂ : Set.Ioo (0 : ℝ) (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ) ≃
        Set.Ioo (0 : ℝ) (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ) :=
      (eCast.toEquiv.symm.trans example51QuadBijection).trans eCast.toEquiv
    f₁ ≠ f₂ ∧
    reprLabelingOfBasis witnessLubczonokFinTwo b hb_lt_one f₁ ≠
      reprLabelingOfBasis witnessLubczonokFinTwo b hb_lt_one f₂ ∧
    (reprLabelingOfBasis witnessLubczonokFinTwo b hb_lt_one f₁).inducedLubczonok =
      witnessLubczonokFinTwo.toLFuzzySet ∧
    (reprLabelingOfBasis witnessLubczonokFinTwo b hb_lt_one f₂).inducedLubczonok =
      witnessLubczonokFinTwo.toLFuzzySet := by
  intro b hb_lt_one hb_pos hb_strictAnti hlast_eq eCast f₁ f₂
  let t₀ : Set.Ioo (0 : ℝ) (2 / 5 : ℝ) := ⟨1 / 10, by norm_num, by norm_num⟩
  let u₀ : Set.Ioo (0 : ℝ) (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ) := eCast t₀
  have hf_ne : f₁ ≠ f₂ := by
    intro h
    have hv := congr_arg (fun g ↦ (g u₀).1) h
    have h1 : (f₁ u₀).1 = 1 / 10 := rfl
    have h2 : (f₂ u₀).1 = (1 / 10 : ℝ) ^ 2 / (2 / 5) := by
      change ((example51QuadBijection t₀).1 : ℝ) = _
      simp [example51QuadBijection, t₀]
    rw [h1, h2] at hv
    norm_num at hv
  have h0 : witnessLubczonokFinTwo 0 = 1 := witnessGradeFinTwo_zero
  refine ⟨hf_ne, ?_,
    reprLabelingOfBasis_inducedLubczonok
      witnessLubczonokFinTwo h0 b hb_lt_one hb_pos hb_strictAnti f₁,
    reprLabelingOfBasis_inducedLubczonok
      witnessLubczonokFinTwo h0 b hb_lt_one hb_pos hb_strictAnti f₂⟩
  intro hμ
  let β : Set.Ioc (0 : ℝ) 1 := ⟨1 / 5, by norm_num, by norm_num⟩
  have hev := congr_arg (fun μ ↦ μ β 0) hμ
  change basisRepVector witnessLubczonokFinTwo b f₁ β =
    basisRepVector witnessLubczonokFinTwo b f₂ β at hev
  have hnot : ¬ ∃ i : Fin 2, posUnitToUnit β = witnessLubczonokFinTwo (b i) := by
    rintro ⟨i, hi⟩
    have hv : (β : ℝ) = (witnessLubczonokFinTwo (b i) : ℝ) := congr_arg Subtype.val hi
    have hge : 2 / 5 ≤ (witnessLubczonokFinTwo (b i) : ℝ) := by
      rw [← hlast_eq]
      exact hb_strictAnti.antitone (Fin.le_last i)
    dsimp [β] at hv
    linarith
  have hlt : β.1 < (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ) := by
    rw [hlast_eq]; norm_num [β]
  have h1 : basisRepVector witnessLubczonokFinTwo b f₁ β = 0 := by
    rw [basisRepVector_def]
    simp only [hnot, hlt, ↓reduceDIte]
    rw [ite_eq_right_iff]
    intro hlt1
    exfalso
    have hval1 : (f₁ ⟨β.1, β.2.1, hlt⟩).1 = 1 / 5 := rfl
    linarith [hlast_eq]
  have h2 : basisRepVector witnessLubczonokFinTwo b f₂ β = b (Fin.last 1) := by
    rw [basisRepVector_def]
    simp only [hnot, hlt, ↓reduceDIte]
    rw [ite_eq_left_iff]
    intro hnot2
    exfalso
    apply hnot2
    have hsub : (⟨β.1, β.2.1, hlt⟩ :
        Set.Ioo (0 : ℝ) (witnessLubczonokFinTwo (b (Fin.last 1)) : ℝ)) =
        eCast ⟨1 / 5, by norm_num, by norm_num⟩ := by
      ext; rfl
    have hf2_val : (f₂ ⟨β.1, β.2.1, hlt⟩).1 = (1 / 5 : ℝ) ^ 2 / (2 / 5) := by
      rw [hsub]
      change ((example51QuadBijection ⟨1 / 5, by norm_num, by norm_num⟩).1 : ℝ) = _
      simp [example51QuadBijection]
    linarith [hlast_eq]
  rw [h1, h2] at hev
  exact b.ne_zero (Fin.last 1) hev.symm

/-- **Example 5.3 (Infinitely many distinct fuzzy labelings)**:
The Lubczonok fuzzy vector space `witnessLubczonokFinTwo` on `ℝ²` admits infinitely many
distinct fuzzy labelings on `⊥ ≤ ℝ²` inducing it. -/
theorem example53_infinite_distinct_labelings_same_lubczonok :
    Set.Infinite
      {μ : FuzzyLabeling (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) |
        μ.inducedLubczonok = witnessLubczonokFinTwo.toLFuzzySet} := by
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h0 : witnessLubczonokFinTwo 0 = 1 := witnessGradeFinTwo_zero
  have hb_lt_one : ∀ i : Fin 2, witnessLubczonokFinTwo (b i) < 1 := by
    intro i
    fin_cases i
    · have hw0 : witnessLubczonokFinTwo (b 0) = ⟨4 / 5, by norm_num, by norm_num⟩ :=
        witnessGradeFinTwo_axis (b.ne_zero 0) (by simp [b])
      change witnessLubczonokFinTwo (b 0) < 1
      rw [hw0]; exact Subtype.mk_lt_mk.mpr (by norm_num)
    · have hw1 : witnessLubczonokFinTwo (b 1) = ⟨2 / 5, by norm_num, by norm_num⟩ :=
        witnessGradeFinTwo_off (by simp [b])
      change witnessLubczonokFinTwo (b 1) < 1
      rw [hw1]; exact Subtype.mk_lt_mk.mpr (by norm_num)
  have hb_pos : ∀ i : Fin 2, 0 < witnessLubczonokFinTwo (b i) := by
    intro i
    fin_cases i
    · have hw0 : witnessLubczonokFinTwo (b 0) = ⟨4 / 5, by norm_num, by norm_num⟩ :=
        witnessGradeFinTwo_axis (b.ne_zero 0) (by simp [b])
      change 0 < witnessLubczonokFinTwo (b 0)
      rw [hw0]; exact Subtype.mk_lt_mk.mpr (by norm_num)
    · have hw1 : witnessLubczonokFinTwo (b 1) = ⟨2 / 5, by norm_num, by norm_num⟩ :=
        witnessGradeFinTwo_off (by simp [b])
      change 0 < witnessLubczonokFinTwo (b 1)
      rw [hw1]; exact Subtype.mk_lt_mk.mpr (by norm_num)
  have hb_strictAnti : StrictAnti (fun i : Fin 2 ↦ witnessLubczonokFinTwo (b i)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    have hw0 : witnessLubczonokFinTwo (b 0) = ⟨4 / 5, by norm_num, by norm_num⟩ :=
      witnessGradeFinTwo_axis (b.ne_zero 0) (by simp [b])
    have hw1 : witnessLubczonokFinTwo (b 1) = ⟨2 / 5, by norm_num, by norm_num⟩ :=
      witnessGradeFinTwo_off (by simp [b])
    change witnessLubczonokFinTwo (b 1) < witnessLubczonokFinTwo (b 0)
    rw [hw0, hw1]
    exact Subtype.mk_lt_mk.mpr (by norm_num)
  exact infinite_reprLabelingOfBasis_inducedLubczonok_eq
    witnessLubczonokFinTwo h0 b hb_lt_one hb_pos hb_strictAnti

end Remark51AndExample51

end Papers.arxiv_2607_20563
