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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_20563.ParametricVector

/-!
# Worked Examples for Parametric Vectors (`arXiv:2607.20563`, Section 3)

This module formalizes all three worked examples from Section 3 of Daraby and Haddadzadeh
(`arXiv:2607.20563v1`) on concrete Euclidean spaces `EuclideanSpace ℝ (Fin n)`:

1. **`Example 3.1` (lines 191--193)**:
   - `example31Labeling` on the 2-dimensional subspace
     $X = \mathrm{span}\{e_1, e_2\} \le \mathbb{R}^4$: proves $x_1 = x$,
     $\dim(X_\alpha) = 2$ for all $\alpha \in (0, 1]$,
     $\widetilde{X}_1 = X$ ($\dim = 2$, witnessing that the literal $\alpha > \tfrac{1}{2}$
     claim $\dim = 3$ fails at $\alpha = 1$),
     $\widetilde{X}_\alpha = \mathrm{span}\{e_1, e_2, e_4\}$ ($\dim = 3$) for
     $\tfrac{1}{2} < \alpha < 1$, and $\widetilde{X}_\alpha = \mathbb{R}^4$ ($\dim = 4$) for
     $0 < \alpha \le \tfrac{1}{2}$.
2. **`Example 3.3` (lines 449--493)**:
   - `example32FuzzyVector` on $\mathbb{R}^2$ given by $x_\alpha = (\alpha, 1 - \alpha)$: proves
     injectivity, $\mu_{\widetilde{x}}(x_\alpha) = \alpha$, explicit $\alpha$-cuts
     $[\mu_{\widetilde{x}}]_\alpha = \{(t, 1 - t) : t \in [\alpha, 1]\}$, pointwise membership
     formula, and $\alpha$-cut indicator reconstruction.
3. **`Example 3.5` (lines 601--709)**:
   - `example33FuzzyVector` on $\mathbb{R}^2$ given by $x_\alpha = (1, 1 - \alpha)$ under the
     logarithmic reparameterization $f(\alpha) = -\ln(\alpha) : (0, 1] \simeq [0, \infty)$: proves
     injectivity, strict antitonicity of $f$ (and failure of strict monotonicity, recorded in
     `README.md#formalization-notes`), reparameterized support $\{x_{e^{-p}} : p \ge 0\}$,
     membership reconstruction
     $\mu_{\widetilde{x}}(x_{e^{-p}}) = e^{-p}$, and explicit evaluations at $p = 0$ and
     $p = \ln 2$.

## Main declarations

- `stdBasisFour`, `stdBasisTwo`.
- `example31Subspace`, `example31Weight`, `example31Labeling`,
  `example31_finrank_levelSubspace`, `example31_tailSubspace_Ioo_half_one`,
  `example31_tailSubspace_one`, `example31_tailSubspace_le_half`.
- `example32FuzzyVector`, `example32FuzzyVector_injective`, `example32_inducedMembership_apply`,
  `example32_zadehAlphaCut`, `example32_inducedMembership_formula`.
- `example33FuzzyVector`, `example33FuzzyVector_injective`, `example33LogEquiv`,
  `example33LogEquiv_strictAnti`, `example33LogEquiv_not_strictMono`,
  `example33_reparam_and_evaluations`.

## Source correspondence

Corresponds to `FUZZY_VECTOR.tex`:
- Section 3 (`Example 3.1` lines 191--193, `Example 3.3` lines 449--493, `Example 3.5` lines
  601--709).

## Formalization Notes

See `README.md#formalization-notes` (Sections 3 and 4):
- For `Example 3.5` (line 650), $f(\alpha) = -\ln(\alpha)$ on $(0, 1] \to [0, \infty)$ is
  strictly decreasing (`StrictAnti`) rather than strictly increasing (`StrictMono`), witnessed by
  `example33LogEquiv_strictAnti` and `example33LogEquiv_not_strictMono`.
- For `Example 3.1` (line 192), the condition $\alpha > \tfrac{1}{2}$ for
  $\widetilde{X}_\alpha = \mathrm{span}\{e_1, e_2, e_4\}$ ($\dim = 3$) requires $\alpha < 1$,
  because at $\alpha = 1$ one has $[\alpha, 1] = \{1\}$ and $(1 - 1)a_2 = 0$, giving
  $\widetilde{X}_1 = X$ ($\dim = 2$), witnessed by `example31_tailSubspace_one`.
-/

public section

namespace Papers.arxiv_2607_20563

open unitInterval

section StandardBases

/-- Standard basis vector `e_i` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def stdBasisFour (i : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Coordinate evaluation of `stdBasisFour`. -/
lemma stdBasisFour_apply (i j : Fin 4) :
    (stdBasisFour i).ofLp j = if i = j then 1 else 0 := by
  simp [stdBasisFour, EuclideanSpace.single, eq_comm]

/-- Linear independence of `stdBasisFour`. -/
lemma linearIndependent_stdBasisFour : LinearIndependent ℝ stdBasisFour := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i) hc
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    stdBasisFour_apply, PiLp.zero_apply] at hi
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi ⊢ <;>
    norm_num at hi <;> exact hi

/-- Standard basis vector `e_i` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdBasisTwo (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Coordinate evaluation of `stdBasisTwo`. -/
lemma stdBasisTwo_apply (i j : Fin 2) :
    (stdBasisTwo i).ofLp j = if i = j then 1 else 0 := by
  simp [stdBasisTwo, EuclideanSpace.single, eq_comm]

/-- `stdBasisTwo 0` is nonzero. -/
lemma stdBasisTwo_zero_ne_zero : stdBasisTwo 0 ≠ 0 := by
  intro h
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
  simp [stdBasisTwo_apply] at h0

end StandardBases

section Example31

/-- The 2-dimensional subspace `X = span {e₁, e₂}` in `ℝ⁴` from `Example 3.1`. -/
@[expose] noncomputable def example31Subspace : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1}

/-- The piecewise weight function `p(α) = 0` for `α > 1/2` and `p(α) = α` for `α ≤ 1/2` from
`Example 3.1`. -/
@[expose] noncomputable def example31Weight (α : Set.Ioc (0 : ℝ) 1) : ℝ :=
  by classical exact if (1 / 2 : ℝ) < α.1 then 0 else α.1

/-- Evaluation formula for `example31Weight`. -/
lemma example31Weight_def (α : Set.Ioc (0 : ℝ) 1) :
    example31Weight α = if (1 / 2 : ℝ) < α.1 then 0 else α.1 := by
  classical
  unfold example31Weight
  congr 1

/-- The fuzzy labeling `x_α = (a₁, a₂, p(α) a₁, (1 - α) a₂)` on `example31Subspace` from
`Example 3.1`. -/
@[expose] noncomputable def example31Labeling : FuzzyLabeling example31Subspace where
  label α x :=
    (x.1.ofLp 0) • stdBasisFour 0 + (x.1.ofLp 1) • stdBasisFour 1 +
      (example31Weight α * x.1.ofLp 0) • stdBasisFour 2 +
      ((1 - α.1) * x.1.ofLp 1) • stdBasisFour 3
  label_one x := by
    have hp1 : example31Weight posUnitOne = 0 := by
      classical
      unfold example31Weight
      simp only [val_posUnitOne, one_div, inv_lt_one_iff₀, Nat.one_lt_ofNat, or_true, ↓reduceIte]
    have hx_mem : x.1 ∈ Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1} := x.2
    rw [Submodule.mem_span_pair] at hx_mem
    obtain ⟨a₁, a₂, ha⟩ := hx_mem
    have h0 : x.1.ofLp 0 = a₁ := by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 0) ha
      simp [stdBasisFour_apply] at this
      exact this.symm
    have h1 : x.1.ofLp 1 = a₂ := by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 1) ha
      simp [stdBasisFour_apply] at this
      exact this.symm
    rw [hp1, val_posUnitOne, sub_self, zero_mul, zero_mul, zero_smul, zero_smul, add_zero,
      add_zero, h0, h1, ha]

/-- Pointwise evaluation formula for `example31Labeling`. -/
lemma example31Labeling_apply (α : Set.Ioc (0 : ℝ) 1)
    (x : example31Subspace) :
    example31Labeling α x =
      (x.1.ofLp 0) • stdBasisFour 0 + (x.1.ofLp 1) • stdBasisFour 1 +
        (example31Weight α * x.1.ofLp 0) • stdBasisFour 2 +
        ((1 - α.1) * x.1.ofLp 1) • stdBasisFour 3 := rfl

/-- **Example 3.1 (level subspace)**: For every `α ∈ (0, 1]`, the level subspace `X_α` is spanned
by `e₁ + p(α) e₃` and `e₂ + (1 - α) e₄`, so `dim(X_α) = 2`. -/
theorem example31_finrank_levelSubspace (α : Set.Ioc (0 : ℝ) 1) :
    Module.finrank ℝ (example31Labeling.levelSubspace α) = 2 := by
  let v₀ : EuclideanSpace ℝ (Fin 4) := stdBasisFour 0 + example31Weight α • stdBasisFour 2
  let v₁ : EuclideanSpace ℝ (Fin 4) := stdBasisFour 1 + (1 - α.1) • stdBasisFour 3
  have hspan : example31Labeling.levelSubspace α = Submodule.span ℝ {v₀, v₁} := by
    apply le_antisymm
    · rw [FuzzyLabeling.levelSubspace_def, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      change example31Labeling.label α x ∈ Submodule.span ℝ {v₀, v₁}
      rw [Submodule.mem_span_pair]
      refine ⟨x.1.ofLp 0, x.1.ofLp 1, ?_⟩
      ext i
      fin_cases i <;> simp [example31Labeling, v₀, v₁, stdBasisFour_apply] <;> ring
    · rw [Submodule.span_le]
      rintro z (rfl | hmem)
      · refine Submodule.subset_span ?_
        have he0 : stdBasisFour 0 ∈ example31Subspace := Submodule.subset_span (by simp)
        refine ⟨⟨stdBasisFour 0, he0⟩, ?_⟩
        ext i
        fin_cases i <;> simp [example31Labeling, v₀, stdBasisFour_apply]
      · rw [Set.mem_singleton_iff] at hmem
        subst hmem
        refine Submodule.subset_span ?_
        have he1 : stdBasisFour 1 ∈ example31Subspace := Submodule.subset_span (by simp)
        refine ⟨⟨stdBasisFour 1, he1⟩, ?_⟩
        ext i
        fin_cases i <;> simp [example31Labeling, v₁, stdBasisFour_apply]
  rw [hspan]
  have hli : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 0) hc
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.sum_univ_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        v₀, v₁, stdBasisFour_apply, PiLp.zero_apply] at h0
      norm_num at h0
      exact h0
    · have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 1) hc
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.sum_univ_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        v₀, v₁, stdBasisFour_apply, PiLp.zero_apply] at h1
      norm_num at h1
      exact h1
  have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Example 3.1 (tail subspace for `1/2 < α < 1`)**: When `1/2 < α < 1`,
`X̃_α = span {e₁, e₂, e₄}` and `dim(X̃_α) = 3`. -/
theorem example31_tailSubspace_Ioo_half_one {α : Set.Ioc (0 : ℝ) 1}
    (hα : (1 / 2 : ℝ) < α.1) (hα1 : α.1 < 1) :
    example31Labeling.tailSubspace α =
        Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1, stdBasisFour 3} ∧
      Module.finrank ℝ (example31Labeling.tailSubspace α) = 3 := by
  have heq : example31Labeling.tailSubspace α =
      Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1, stdBasisFour 3} := by
    apply le_antisymm
    · rw [FuzzyLabeling.tailSubspace_def, Submodule.span_le]
      rintro _ ⟨β, x, hαβ, rfl⟩
      have hβ : (1 / 2 : ℝ) < β.1 := lt_of_lt_of_le hα hαβ
      have hpβ : example31Weight β = 0 := by
        classical
        unfold example31Weight
        simp only [hβ, ↓reduceIte]
      dsimp only [example31Labeling]
      rw [hpβ, zero_mul, zero_smul, add_zero]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      have he0 : stdBasisFour 0 ∈ example31Subspace := Submodule.subset_span (by simp)
      have he1 : stdBasisFour 1 ∈ example31Subspace := Submodule.subset_span (by simp)
      have he0_mem : stdBasisFour 0 ∈ example31Labeling.tailSubspace α :=
        Submodule.subset_span ⟨posUnitOne, ⟨stdBasisFour 0, he0⟩, le_posUnitOne α,
          example31Labeling.apply_posUnitOne ⟨stdBasisFour 0, he0⟩⟩
      have he1_mem : stdBasisFour 1 ∈ example31Labeling.tailSubspace α :=
        Submodule.subset_span ⟨posUnitOne, ⟨stdBasisFour 1, he1⟩, le_posUnitOne α,
          example31Labeling.apply_posUnitOne ⟨stdBasisFour 1, he1⟩⟩
      rintro z (rfl | hmem)
      · exact he0_mem
      · rcases hmem with rfl | hmem3
        · exact he1_mem
        · rw [Set.mem_singleton_iff] at hmem3
          subst hmem3
          have hpα : example31Weight α = 0 := by
            classical
            unfold example31Weight
            simp only [hα, ↓reduceIte]
          have hgen : stdBasisFour 1 + (1 - α.1) • stdBasisFour 3 ∈
              example31Labeling.tailSubspace α := by
            refine Submodule.subset_span ⟨α, ⟨stdBasisFour 1, he1⟩, le_rfl, ?_⟩
            ext i
            fin_cases i <;> simp [example31Labeling, hpα, stdBasisFour_apply]
          have hsub : (1 - α.1) • stdBasisFour 3 ∈ example31Labeling.tailSubspace α := by
            simpa using (example31Labeling.tailSubspace α).sub_mem hgen he1_mem
          have hne0 : 1 - α.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
          simpa [inv_smul_smul₀ hne0] using
            (example31Labeling.tailSubspace α).smul_mem (1 - α.1)⁻¹ hsub
  refine ⟨heq, ?_⟩
  rw [heq]
  have hcomp : stdBasisFour ∘ (![0, 1, 3] : Fin 3 → Fin 4) =
      ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 3] := by
    ext i; fin_cases i <;> rfl
  have hli : LinearIndependent ℝ ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 3] := by
    rw [← hcomp]
    exact linearIndependent_stdBasisFour.comp (![0, 1, 3] : Fin 3 → Fin 4) (by decide)
  have hrange : Set.range ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 3] =
      {stdBasisFour 0, stdBasisFour 1, stdBasisFour 3} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff, or_false]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Example 3.1 (upper endpoint `α = 1`)**: At `α = 1` (which satisfies `1/2 < α`),
`[1, 1] = {1}`, so `(1 - 1) a₂ = 0` and `X̃_1 = X = span {e₁, e₂}` has dimension `2`,
refuting the literal `α > 1/2` claim `X̃_1 = span {e₁, e₂, e₄}` (`dim = 3`) at `α = 1`. -/
theorem example31_tailSubspace_one :
    example31Labeling.tailSubspace posUnitOne = example31Subspace ∧
      Module.finrank ℝ (example31Labeling.tailSubspace posUnitOne) = 2 ∧
      example31Labeling.tailSubspace posUnitOne ≠
        Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1, stdBasisFour 3} ∧
      Module.finrank ℝ (example31Labeling.tailSubspace posUnitOne) ≠ 3 := by
  have h1 : example31Labeling.tailSubspace posUnitOne = example31Subspace :=
    example31Labeling.tailSubspace_one_eq
  have hdim : Module.finrank ℝ (example31Labeling.tailSubspace posUnitOne) = 2 := by
    rw [h1, example31Subspace]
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
  have hne_span : example31Labeling.tailSubspace posUnitOne ≠
      Submodule.span ℝ {stdBasisFour 0, stdBasisFour 1, stdBasisFour 3} := by
    intro heq
    have h3 : Module.finrank ℝ (example31Labeling.tailSubspace posUnitOne) = 3 := by
      rw [heq]
      have hcomp : stdBasisFour ∘ (![0, 1, 3] : Fin 3 → Fin 4) =
          ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 3] := by
        ext i; fin_cases i <;> rfl
      have hli : LinearIndependent ℝ ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 3] := by
        rw [← hcomp]
        exact linearIndependent_stdBasisFour.comp (![0, 1, 3] : Fin 3 → Fin 4) (by decide)
      have hrange : Set.range ![stdBasisFour 0, stdBasisFour 1, stdBasisFour 3] =
          {stdBasisFour 0, stdBasisFour 1, stdBasisFour 3} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff, or_false]
        tauto
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    omega
  exact ⟨h1, hdim, hne_span, by omega⟩

/-- **Example 3.1 (tail subspace for `0 < α ≤ 1/2`)**: When `0 < α ≤ 1/2`,
`X̃_α = ℝ⁴` and `dim(X̃_α) = 4`. -/
theorem example31_tailSubspace_le_half {α : Set.Ioc (0 : ℝ) 1} (hα : α.1 ≤ (1 / 2 : ℝ)) :
    example31Labeling.tailSubspace α = ⊤ ∧
      Module.finrank ℝ (example31Labeling.tailSubspace α) = 4 := by
  have heq : example31Labeling.tailSubspace α = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have he0 : stdBasisFour 0 ∈ example31Subspace := Submodule.subset_span (by simp)
    have he1 : stdBasisFour 1 ∈ example31Subspace := Submodule.subset_span (by simp)
    have he0_mem : stdBasisFour 0 ∈ example31Labeling.tailSubspace α :=
      Submodule.subset_span ⟨posUnitOne, ⟨stdBasisFour 0, he0⟩, le_posUnitOne α,
        example31Labeling.apply_posUnitOne ⟨stdBasisFour 0, he0⟩⟩
    have he1_mem : stdBasisFour 1 ∈ example31Labeling.tailSubspace α :=
      Submodule.subset_span ⟨posUnitOne, ⟨stdBasisFour 1, he1⟩, le_posUnitOne α,
        example31Labeling.apply_posUnitOne ⟨stdBasisFour 1, he1⟩⟩
    let β₀ : Set.Ioc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
    have hαβ₀ : α ≤ β₀ := Subtype.mk_le_mk.mpr (by linarith)
    have hpβ₀ : example31Weight β₀ = 0 := by
      classical
      unfold example31Weight
      have hgt : (1 / 2 : ℝ) < β₀.1 := by norm_num [β₀]
      simp only [hgt, ↓reduceIte]
    have hgen3 : stdBasisFour 1 + (1 - (3 / 4 : ℝ)) • stdBasisFour 3 ∈
        example31Labeling.tailSubspace α := by
      refine Submodule.subset_span ⟨β₀, ⟨stdBasisFour 1, he1⟩, hαβ₀, ?_⟩
      ext i
      fin_cases i <;> simp [example31Labeling, hpβ₀, stdBasisFour_apply, β₀]
    have he3_mem : stdBasisFour 3 ∈ example31Labeling.tailSubspace α := by
      have hsub : (1 / 4 : ℝ) • stdBasisFour 3 ∈ example31Labeling.tailSubspace α := by
        have h1 : (1 - (3 / 4 : ℝ)) • stdBasisFour 3 ∈ example31Labeling.tailSubspace α := by
          simpa using (example31Labeling.tailSubspace α).sub_mem hgen3 he1_mem
        norm_num at h1
        exact h1
      simpa using (example31Labeling.tailSubspace α).smul_mem (4 : ℝ) hsub
    have hpα : example31Weight α = α.1 := by
      classical
      unfold example31Weight
      have hnlt : ¬ (1 / 2 : ℝ) < α.1 := not_lt.mpr hα
      simp only [hnlt, ↓reduceIte]
    have hgen2 : stdBasisFour 0 + α.1 • stdBasisFour 2 ∈ example31Labeling.tailSubspace α := by
      refine Submodule.subset_span ⟨α, ⟨stdBasisFour 0, he0⟩, le_rfl, ?_⟩
      ext i
      fin_cases i <;> simp [example31Labeling, hpα, stdBasisFour_apply]
    have he2_mem : stdBasisFour 2 ∈ example31Labeling.tailSubspace α := by
      have hsub : α.1 • stdBasisFour 2 ∈ example31Labeling.tailSubspace α := by
        simpa using (example31Labeling.tailSubspace α).sub_mem hgen2 he0_mem
      have hne0 : α.1 ≠ 0 := ne_of_gt α.2.1
      simpa [inv_smul_smul₀ hne0] using
        (example31Labeling.tailSubspace α).smul_mem α.1⁻¹ hsub
    have hv : v = (v.ofLp 0) • stdBasisFour 0 + (v.ofLp 1) • stdBasisFour 1 +
        (v.ofLp 2) • stdBasisFour 2 + (v.ofLp 3) • stdBasisFour 3 := by
      ext i; fin_cases i <;> simp [stdBasisFour_apply]
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact (example31Labeling.tailSubspace α).smul_mem _ he0_mem
    · exact (example31Labeling.tailSubspace α).smul_mem _ he1_mem
    · exact (example31Labeling.tailSubspace α).smul_mem _ he2_mem
    · exact (example31Labeling.tailSubspace α).smul_mem _ he3_mem
  refine ⟨heq, ?_⟩
  rw [heq, finrank_top]
  simp [EuclideanSpace]

end Example31

section Example32

/-- The fuzzy vector `x_α = (α, 1 - α)` in `ℝ²` (`crisp = (1, 0)`) from `Example 3.3`. -/
@[expose] noncomputable def example32FuzzyVector : FuzzyVector (EuclideanSpace ℝ (Fin 2)) where
  rep α := (α : ℝ) • stdBasisTwo 0 + (1 - (α : ℝ)) • stdBasisTwo 1
  crisp := stdBasisTwo 0
  rep_one := by simp [val_posUnitOne]

/-- Pointwise evaluation formula for `example32FuzzyVector`. -/
lemma example32FuzzyVector_apply (α : Set.Ioc (0 : ℝ) 1) :
    example32FuzzyVector α = (α : ℝ) • stdBasisTwo 0 + (1 - (α : ℝ)) • stdBasisTwo 1 := rfl

/-- The parameterization `α ↦ (α, 1 - α)` of `example32FuzzyVector` is injective. -/
theorem example32FuzzyVector_injective : Function.Injective example32FuzzyVector.rep := by
  intro α₁ α₂ h
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
  simp only [example32FuzzyVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    stdBasisTwo_apply, ↓reduceIte, mul_one] at h0
  norm_num at h0
  exact Subtype.ext h0

/-- **Example 3.3 (membership on representatives)**:
`μ_{x̃}(x_α) = α` for every `α ∈ (0, 1]`. -/
theorem example32_inducedMembership_apply (α : Set.Ioc (0 : ℝ) 1) :
    example32FuzzyVector.inducedMembership (example32FuzzyVector α) = posUnitToUnit α :=
  example32FuzzyVector.inducedMembership_apply_of_injective example32FuzzyVector_injective α

/-- **Example 3.3 (`α`-cuts)**: `[μ_{x̃}]_α = {(t, 1 - t) : t ∈ [α, 1]}`. -/
theorem example32_zadehAlphaCut (α : Set.Ioc (0 : ℝ) 1) :
    zadehAlphaCut example32FuzzyVector.inducedMembership α =
      {y : EuclideanSpace ℝ (Fin 2) |
        ∃ t : ℝ, t ∈ Set.Icc (α : ℝ) 1 ∧ y = t • stdBasisTwo 0 + (1 - t) • stdBasisTwo 1} := by
  ext y
  rw [mem_zadehAlphaCut_iff]
  refine ⟨fun hle ↦ ?_, ?_⟩
  · have hpos : (0 : ℝ) < example32FuzzyVector.inducedMembership y :=
      lt_of_lt_of_le (pos_val_posUnit α) hle
    have hmem_supp : y ∈ example32FuzzyVector.supportSet := by
      by_contra hnot
      rw [example32FuzzyVector.inducedMembership_apply_not_mem hnot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨β, rfl⟩ := hmem_supp
    rw [example32_inducedMembership_apply, posUnitToUnit_le_iff] at hle
    exact ⟨β.1, ⟨hle, β.2.2⟩, rfl⟩
  · rintro ⟨t, ⟨hαt, ht1⟩, rfl⟩
    let β : Set.Ioc (0 : ℝ) 1 := ⟨t, lt_of_lt_of_le α.2.1 hαt, ht1⟩
    change posUnitToUnit α ≤ example32FuzzyVector.inducedMembership (example32FuzzyVector β)
    rw [example32_inducedMembership_apply, posUnitToUnit_le_iff]
    exact hαt

/-- **Example 3.3 (pointwise formula and `α`-cut indicator reconstruction)**:
`μ_{x̃}(y)` evaluates to `α` if `y = (α, 1 - α)` for `α ∈ (0, 1]` and `0` otherwise, and
equals `⨆ α ∈ (0, 1], α · χ_{[μ_{x̃}]_α}(y)`. -/
theorem example32_inducedMembership_formula (y : EuclideanSpace ℝ (Fin 2)) :
    (∀ α : Set.Ioc (0 : ℝ) 1, y = example32FuzzyVector α →
      example32FuzzyVector.inducedMembership y = posUnitToUnit α) ∧
    ((¬ ∃ α : Set.Ioc (0 : ℝ) 1, y = example32FuzzyVector α) →
      example32FuzzyVector.inducedMembership y = 0) ∧
    ((example32FuzzyVector.inducedMembership y : ℝ) =
      ⨆ α : Set.Ioc (0 : ℝ) 1,
        (zadehAlphaCut example32FuzzyVector.inducedMembership α).indicator
          (fun _ ↦ (α : ℝ)) y) :=
  ⟨fun α h ↦ h ▸ example32_inducedMembership_apply α,
   fun h ↦ example32FuzzyVector.inducedMembership_apply_not_mem fun ⟨α, hα⟩ ↦ h ⟨α, hα.symm⟩,
   example32FuzzyVector.inducedMembership_eq_iSup_cutIndicator y⟩

end Example32

section Example33

/-- The fuzzy vector `x_α = (1, 1 - α)` in `ℝ²` (`crisp = (1, 0)`) from `Example 3.5`. -/
@[expose] noncomputable def example33FuzzyVector : FuzzyVector (EuclideanSpace ℝ (Fin 2)) where
  rep α := stdBasisTwo 0 + (1 - (α : ℝ)) • stdBasisTwo 1
  crisp := stdBasisTwo 0
  rep_one := by simp [val_posUnitOne]

/-- Pointwise evaluation formula for `example33FuzzyVector`. -/
lemma example33FuzzyVector_apply (α : Set.Ioc (0 : ℝ) 1) :
    example33FuzzyVector α = stdBasisTwo 0 + (1 - (α : ℝ)) • stdBasisTwo 1 := rfl

/-- The parameterization `α ↦ (1, 1 - α)` of `example33FuzzyVector` is injective. -/
theorem example33FuzzyVector_injective : Function.Injective example33FuzzyVector.rep := by
  intro α₁ α₂ h
  have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
  simp only [example33FuzzyVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    stdBasisTwo_apply, zero_ne_one, ↓reduceIte, zero_add] at h1
  exact Subtype.ext (by linarith)

/-- The logarithmic reparameterization bijection `f : (0, 1] ≃ [0, ∞)` defined by
`f(α) = -Real.log α` with inverse `f⁻¹(p) = Real.exp (-p)` from `Example 3.5`. -/
@[expose] noncomputable def example33LogEquiv : Set.Ioc (0 : ℝ) 1 ≃ Set.Ici (0 : ℝ) where
  toFun α := ⟨-Real.log α.1,
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt α.2.1) α.2.2)⟩
  invFun p := ⟨Real.exp (-p.1), Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.2)⟩
  left_inv α := by
    ext
    dsimp only
    rw [neg_neg, Real.exp_log α.2.1]
  right_inv p := by
    ext
    dsimp only
    rw [Real.log_exp, neg_neg]

/-- Forward evaluation formula for `example33LogEquiv`. -/
@[simp, grind =] lemma example33LogEquiv_apply (α : Set.Ioc (0 : ℝ) 1) :
    (example33LogEquiv α : ℝ) = -Real.log α.1 := rfl

/-- Inverse evaluation formula for `example33LogEquiv`. -/
@[simp, grind =] lemma example33LogEquiv_symm_apply (p : Set.Ici (0 : ℝ)) :
    (example33LogEquiv.symm p : ℝ) = Real.exp (-p.1) := rfl

/-- **Example 3.5 (order reversal note witness)**: `f(α) = -Real.log α` is strictly decreasing
(`StrictAnti`), NOT strictly increasing (`¬ StrictMono`). -/
theorem example33LogEquiv_strictAnti :
    ∀ α₁ α₂ : Set.Ioc (0 : ℝ) 1, α₁ < α₂ ↔ example33LogEquiv α₂ < example33LogEquiv α₁ := by
  intro α₁ α₂
  change (α₁ : ℝ) < (α₂ : ℝ) ↔ -Real.log (α₂ : ℝ) < -Real.log (α₁ : ℝ)
  rw [neg_lt_neg_iff, Real.log_lt_log_iff α₁.2.1 α₂.2.1]

/-- Explicit failure of `StrictMono` for `example33LogEquiv` at `1/2 < 1` (`ln 2 > 0`). -/
theorem example33LogEquiv_not_strictMono : ¬ StrictMono example33LogEquiv := by
  intro hmono
  let half : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlt : half < posUnitOne := Subtype.mk_lt_mk.mpr (by norm_num [half, val_posUnitOne])
  have h := hmono hlt
  change -Real.log (1 / 2 : ℝ) < -Real.log (1 : ℝ) at h
  rw [Real.log_one, neg_zero, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub,
    neg_neg] at h
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- **Example 3.5 (reparameterization & explicit evaluations at `p = 0` and `p = ln 2`)**:
`x̃ = {(1, 1 - e^{-p}) : p ≥ 0}`, `μ_{x̃}(x_{e^{-p}}) = e^{-p}`, `x_{e^{-0}} = (1, 0)` with
membership `1`, and `x_{e^{-ln 2}} = (1, 1/2)` with membership `1/2`. -/
theorem example33_reparam_and_evaluations :
    (example33FuzzyVector.supportSet =
      Set.range (fun p : Set.Ici (0 : ℝ) ↦ example33FuzzyVector (example33LogEquiv.symm p))) ∧
    (∀ p : Set.Ici (0 : ℝ),
      example33FuzzyVector.inducedMembership (example33FuzzyVector (example33LogEquiv.symm p)) =
        posUnitToUnit (example33LogEquiv.symm p)) ∧
    (let p0 : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
     example33FuzzyVector (example33LogEquiv.symm p0) = stdBasisTwo 0 ∧
     example33FuzzyVector.inducedMembership (stdBasisTwo 0) = 1) ∧
    (let pln2 : Set.Ici (0 : ℝ) := ⟨Real.log 2, Real.log_nonneg (by norm_num)⟩
     example33FuzzyVector (example33LogEquiv.symm pln2) =
       stdBasisTwo 0 + (1 / 2 : ℝ) • stdBasisTwo 1 ∧
     example33FuzzyVector.inducedMembership (stdBasisTwo 0 + (1 / 2 : ℝ) • stdBasisTwo 1) =
       ⟨1 / 2, by norm_num, by norm_num⟩) := by
  obtain ⟨hsupp, hmem, _⟩ := example33FuzzyVector.changeLevelParameter_strictAnti
    example33FuzzyVector_injective example33LogEquiv example33LogEquiv_strictAnti
  refine ⟨hsupp, hmem, ?_, ?_⟩
  · dsimp only
    have hp0_eq : example33LogEquiv.symm ⟨0, le_rfl⟩ = posUnitOne := by
      ext; simp [example33LogEquiv]
    rw [hp0_eq, example33FuzzyVector.rep_one]
    exact ⟨rfl, example33FuzzyVector.inducedMembership_crisp_eq_one⟩
  · dsimp only
    let pln2 : Set.Ici (0 : ℝ) := ⟨Real.log 2, Real.log_nonneg (by norm_num)⟩
    have hpln2_eq : example33LogEquiv.symm pln2 = ⟨1 / 2, by norm_num, by norm_num⟩ := by
      ext
      change Real.exp (-Real.log 2) = 1 / 2
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hvec : example33FuzzyVector (example33LogEquiv.symm pln2) =
        stdBasisTwo 0 + (1 / 2 : ℝ) • stdBasisTwo 1 := by
      rw [hpln2_eq]
      dsimp only [example33FuzzyVector]
      norm_num
    refine ⟨hvec, ?_⟩
    rw [← hvec, hmem pln2, hpln2_eq]
    rfl

end Example33

end Papers.arxiv_2607_20563
