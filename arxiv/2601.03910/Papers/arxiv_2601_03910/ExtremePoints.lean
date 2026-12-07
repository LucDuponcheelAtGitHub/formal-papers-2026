module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Conti, Patrizio Frosini, Nicola
   Quercioli, "An Algebraic Representation Theorem for Linear GENEOs in Machine Learning",
   arXiv:2601.03910 (v1), https://arxiv.org/abs/2601.03910. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03910.Compactness

import Mathlib.Data.Fintype.BigOperators

/-!
# Extreme Points, Non-Transitive Counterexample, and Heterogeneous Witness

Formalization of the vertex non-minimality remark in Section 6, the non-transitive boundary
counterexample showing sharpness of target transitivity, and a non-degenerate heterogeneous polytope
witness for Francesco Conti, Patrizio Frosini, and Nicola Quercioli, *An Algebraic Representation
Theorem for Linear GENEOs in Machine Learning* (`arXiv:2601.03910v3`):

1. **Vertex non-minimality remark (Section 6)**: `oddOrbitGenerator_not_mem_extremePoints` on
   `X = Y = Fin 3` showing that the normalized odd-permutation orbit generator `F₃` is a strict
   convex combination of `F₁` and `F₂`, and hence not an extreme point of `linearGENEOSet T`.
2. **Sharpness counterexample for Section 6 (`README.md#formalization-notes`)**:
   `nonTransitive_cor_convexity_counterexample` on `X = Y = Fin 2` with trivial groups showing that
   `IsTransitiveOnTarget T` is required for Corollary `\ref{cor:convexity}` and
   Theorem `\ref{thmcomp&conv}`.
3. **Heterogeneous witness**: `heterogeneous_compact_convex_witness` instantiating compactness,
   convexity, convex-hull representation, and a nonzero linear GENEO on `matrixRowProjHom 2 2`.

## Main declarations

- `Papers.arxiv_2601_03910.oddOrbitGenerator_not_mem_extremePoints`
- `Papers.arxiv_2601_03910.nonTransitive_cor_convexity_counterexample`
- `Papers.arxiv_2601_03910.heterogeneous_compact_convex_witness`

## Source correspondence

- `main.tex` (`arXiv:2601.03910v3`), Section 6 (lines 1242–1311):
  - Vertex non-minimality remark:
    `Papers.arxiv_2601_03910.oddOrbitGenerator_not_mem_extremePoints`.
  - Sharpness witness for `\ref{cor:convexity}` and `\ref{thmcomp&conv}`:
    `Papers.arxiv_2601_03910.nonTransitive_cor_convexity_counterexample`.
  - Non-degenerate heterogeneous polytope witness:
    `Papers.arxiv_2601_03910.heterogeneous_compact_convex_witness`.

## Formalization Notes

1. `Papers.arxiv_2601_03910.nonTransitive_cor_convexity_counterexample` provides a compiling
   counterexample demonstrating that Corollary `\ref{cor:convexity}` and the convex-hull
   statement in Theorem `\ref{thmcomp&conv}` require the Section 4–5 target transitivity hypothesis
   `IsTransitiveOnTarget T`.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function MeasureTheory

/-! ### 1. Vertex non-minimality remark (lines 1242–1311) -/

section VertexNonMinimality

private lemma sum_coe_perm_filter {M : Type*} [AddCommMonoid M]
    (P : Equiv.Perm (Fin 3) → Prop) [DecidablePred P] (g : (Fin 3 → Fin 3) → M) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin 3 → Fin 3 ↦
        ∃ τ : Equiv.Perm (Fin 3), (τ : Fin 3 → Fin 3) = f ∧ P τ), g f) =
      ∑ τ ∈ Finset.univ.filter P, g (τ : Fin 3 → Fin 3) := by
  classical
  refine Finset.sum_bij (fun f hf ↦ (Finset.mem_filter.mp hf).2.choose) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf.choose_spec.2
  · intro f₁ hf₁ f₂ hf₂ hEq
    have h1 := (Finset.mem_filter.mp hf₁).2.choose_spec.1
    have h2 := (Finset.mem_filter.mp hf₂).2.choose_spec.1
    rw [← h1, ← h2, hEq]
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨(τ : Fin 3 → Fin 3), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨τ, rfl, hτ⟩
    · apply Equiv.ext
      intro x
      have hs := (⟨τ, rfl, hτ⟩ : ∃ σ : Equiv.Perm (Fin 3),
        (σ : Fin 3 → Fin 3) = (τ : Fin 3 → Fin 3) ∧ P σ).choose_spec.1
      exact congr_fun hs x
  · intro f hf
    rw [(Finset.mem_filter.mp hf).2.choose_spec.1]

private lemma fin3_conj_eq (g : (⊤ : Subgroup (Equiv.Perm (Fin 3))))
    (σ : Equiv.Perm (Fin 3)) :
    permutantAction (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3)))) g (σ : Fin 3 → Fin 3) =
      (((g : Equiv.Perm (Fin 3)) * σ * (g : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3)) :
        Fin 3 → Fin 3) := by
  ext y
  simp [permutantAction_apply]

private lemma fin3_orbit1_card_eval :
    orbitCard (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
        (PermutantOrbit.mk _ (id : Fin 3 → Fin 3)) = 1 ∧
      ∀ (φ : Fin 3 → ℝ) (y : Fin 3),
        ((orbitCard (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
          (PermutantOrbit.mk _ (id : Fin 3 → Fin 3)) : ℝ)⁻¹ •
            geneoCLM (orbitIndicatorMeasure (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
              (PermutantOrbit.mk _ (id : Fin 3 → Fin 3)))) φ y = φ y := by
  classical
  set T : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
    MonoidHom.id _
  set o₁ : PermutantOrbit T := PermutantOrbit.mk T (id : Fin 3 → Fin 3)
  have horb1 : orbitFinset T o₁ = {(id : Fin 3 → Fin 3)} := by
    ext f
    rw [mem_orbitFinset_mk_iff, mem_permutantOrbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      simp only [Finset.mem_singleton]
      ext y
      simp [permutantAction_apply, T]
    · intro hf
      rw [Finset.mem_singleton] at hf
      exact ⟨1, by rw [permutantAction_one, hf]⟩
  have hcard1 : orbitCard T o₁ = 1 := by
    rw [orbitCard_def, horb1, Finset.card_singleton]
  refine ⟨hcard1, fun φ y ↦ ?_⟩
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul, geneoCLM_apply,
    geneoOfMeasure_orbitIndicator_eq_sum, hcard1, horb1, Finset.sum_singleton, Function.comp_id,
    Nat.cast_one, inv_one, one_mul]

private lemma fin3_orbit2_card_eval :
    orbitCard (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
        (PermutantOrbit.mk _ ((Equiv.swap 0 1 * Equiv.swap 1 2 :
          Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)) = 2 ∧
      ∀ (φ : Fin 3 → ℝ) (y : Fin 3),
        ((orbitCard (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
          (PermutantOrbit.mk _ ((Equiv.swap 0 1 * Equiv.swap 1 2 :
            Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)) : ℝ)⁻¹ •
            geneoCLM (orbitIndicatorMeasure (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
              (PermutantOrbit.mk _ ((Equiv.swap 0 1 * Equiv.swap 1 2 :
                Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)))) φ y =
          (1 / 2 : ℝ) * ((∑ j : Fin 3, φ j) - φ y) := by
  classical
  set T : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
    MonoidHom.id _
  set c₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  set o₂ : PermutantOrbit T := PermutantOrbit.mk T (c₃ : Fin 3 → Fin 3)
  have hconj2 : ∀ τ : Equiv.Perm (Fin 3),
      (τ.sign = 1 ∧ τ ≠ 1) → ∃ g : Equiv.Perm (Fin 3), g * c₃ * g⁻¹ = τ := by decide
  have hc3_prop : c₃.sign = 1 ∧ c₃ ≠ 1 := by decide
  have horb2 : orbitFinset T o₂ =
      Finset.univ.filter (fun f : Fin 3 → Fin 3 ↦
        ∃ τ : Equiv.Perm (Fin 3), (τ : Fin 3 → Fin 3) = f ∧ τ.sign = 1 ∧ τ ≠ 1) := by
    ext f
    rw [mem_orbitFinset_mk_iff, mem_permutantOrbit_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨(g : Equiv.Perm (Fin 3)) * c₃ * (g : Equiv.Perm (Fin 3))⁻¹,
        (fin3_conj_eq g c₃).symm, ?_, ?_⟩
      · simp [map_mul, map_inv, hc3_prop.1]
      · intro h1
        have h2 : c₃ = 1 := by
          have := congrArg (fun x ↦ (g : Equiv.Perm (Fin 3))⁻¹ * x * (g : Equiv.Perm (Fin 3))) h1
          simpa [mul_assoc] using this
        exact hc3_prop.2 h2
    · rintro ⟨τ, rfl, hτ⟩
      obtain ⟨g, hg⟩ := hconj2 τ hτ
      refine ⟨⟨g, Subgroup.mem_top _⟩, ?_⟩
      rw [fin3_conj_eq, hg]
  have hfin2 : Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.sign = 1 ∧ τ ≠ 1) =
      {c₃, c₃⁻¹} := by decide
  have hne2 : c₃ ≠ c₃⁻¹ := by decide
  have hcard2 : orbitCard T o₂ = 2 := by
    rw [orbitCard_def, horb2, Finset.card_eq_sum_ones, sum_coe_perm_filter,
      ← Finset.card_eq_sum_ones, hfin2, Finset.card_pair hne2]
  refine ⟨hcard2, fun φ y ↦ ?_⟩
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul, geneoCLM_apply,
    geneoOfMeasure_orbitIndicator_eq_sum, hcard2, horb2]
  rw [Finset.sum_apply]
  have hsum := sum_coe_perm_filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.sign = 1 ∧ τ ≠ 1)
    (fun f ↦ φ (f y))
  simp only [Function.comp_apply]
  rw [hsum, hfin2, Finset.sum_pair hne2]
  have hc3_0 : c₃ 0 = 1 := by decide
  have hc3_1 : c₃ 1 = 2 := by decide
  have hc3_2 : c₃ 2 = 0 := by decide
  have hc3i_0 : c₃.symm 0 = 2 := by decide
  have hc3i_1 : c₃.symm 1 = 0 := by decide
  have hc3i_2 : c₃.symm 2 = 1 := by decide
  have hcy : ∀ y : Fin 3, φ (c₃ y) + φ (c₃⁻¹ y) = (∑ j : Fin 3, φ j) - φ y := by
    intro y
    rw [Fin.sum_univ_three]
    fin_cases y <;> dsimp
    · rw [hc3_0, hc3i_0]; ring
    · rw [hc3_1, hc3i_1]; ring
    · rw [hc3_2, hc3i_2]; ring
  rw [hcy y]
  norm_num

private lemma fin3_orbit3_card_eval :
    orbitCard (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
        (PermutantOrbit.mk _ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)) = 3 ∧
      ∀ (φ : Fin 3 → ℝ) (y : Fin 3),
        ((orbitCard (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
          (PermutantOrbit.mk _ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) :
            Fin 3 → Fin 3)) : ℝ)⁻¹ •
            geneoCLM (orbitIndicatorMeasure (MonoidHom.id (⊤ : Subgroup (Equiv.Perm (Fin 3))))
              (PermutantOrbit.mk _ ((Equiv.swap 0 1 :
                Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)))) φ y =
          (1 / 3 : ℝ) * ∑ j : Fin 3, φ j := by
  classical
  set T : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
    MonoidHom.id _
  set τ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  set o₃ : PermutantOrbit T := PermutantOrbit.mk T (τ₀ : Fin 3 → Fin 3)
  have hconj3 : ∀ τ : Equiv.Perm (Fin 3),
      τ.sign = -1 → ∃ g : Equiv.Perm (Fin 3), g * τ₀ * g⁻¹ = τ := by decide
  have hτ0_sign : τ₀.sign = -1 := by decide
  have horb3 : orbitFinset T o₃ =
      Finset.univ.filter (fun f : Fin 3 → Fin 3 ↦
        ∃ τ : Equiv.Perm (Fin 3), (τ : Fin 3 → Fin 3) = f ∧ τ.sign = -1) := by
    ext f
    rw [mem_orbitFinset_mk_iff, mem_permutantOrbit_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨(g : Equiv.Perm (Fin 3)) * τ₀ * (g : Equiv.Perm (Fin 3))⁻¹,
        (fin3_conj_eq g τ₀).symm, ?_⟩
      simp [map_mul, map_inv, hτ0_sign]
    · rintro ⟨τ, rfl, hτ⟩
      obtain ⟨g, hg⟩ := hconj3 τ hτ
      refine ⟨⟨g, Subgroup.mem_top _⟩, ?_⟩
      rw [fin3_conj_eq, hg]
  have hfin3 : Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.sign = -1) =
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by decide
  have hcard3 : orbitCard T o₃ = 3 := by
    rw [orbitCard_def, horb3, Finset.card_eq_sum_ones, sum_coe_perm_filter,
      ← Finset.card_eq_sum_ones]
    decide
  refine ⟨hcard3, fun φ y ↦ ?_⟩
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul, geneoCLM_apply,
    geneoOfMeasure_orbitIndicator_eq_sum, hcard3, horb3]
  rw [Finset.sum_apply]
  have hsum := sum_coe_perm_filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.sign = -1) (fun f ↦ φ (f y))
  simp only [Function.comp_apply]
  rw [hsum, hfin3]
  have hs1 : Equiv.swap (0 : Fin 3) 1 ∉ ({Equiv.swap 0 2, Equiv.swap 1 2} :
      Finset (Equiv.Perm (Fin 3))) := by decide
  have hs2 : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 1 2 := by decide
  rw [Finset.sum_insert hs1, Finset.sum_pair hs2]
  have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hty : ∀ y : Fin 3,
      φ (Equiv.swap 0 1 y) + (φ (Equiv.swap 0 2 y) + φ (Equiv.swap 1 2 y)) =
        ∑ j : Fin 3, φ j := by
    intro y
    rw [Fin.sum_univ_three]
    fin_cases y
    · simp [hsw0]; ring
    · simp [hsw1]; ring
    · simp [hsw2]; ring
  rw [hty y]
  norm_num

/-- On `X = Y = Fin 3`, `G = K = ⊤`, and `T = MonoidHom.id _`, the normalized orbit generator for
the odd-permutation orbit `O₃` (size 3) is a strict convex combination
`(1 / 3 : ℝ) • F_id + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • F_3cycles)` of two distinct elements of
`linearGENEOSet T`, and hence is not in `Set.extremePoints ℝ (linearGENEOSet T)`. -/
theorem oddOrbitGenerator_not_mem_extremePoints :
    let T : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
      MonoidHom.id _
    let o₁ : PermutantOrbit T := PermutantOrbit.mk T (id : Fin 3 → Fin 3)
    let o₂ : PermutantOrbit T :=
      PermutantOrbit.mk T ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)
    let o₃ : PermutantOrbit T :=
      PermutantOrbit.mk T ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)
    let F₁ := (orbitCard T o₁ : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o₁)
    let F₂ := (orbitCard T o₂ : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o₂)
    let F₃ := (orbitCard T o₃ : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o₃)
    orbitCard T o₁ = 1 ∧ orbitCard T o₂ = 2 ∧ orbitCard T o₃ = 3 ∧
      F₁ ∈ linearGENEOSet T ∧ F₂ ∈ linearGENEOSet T ∧ F₁ ≠ F₂ ∧
      F₃ = (1 / 3 : ℝ) • F₁ + (2 / 3 : ℝ) • F₂ ∧
      F₃ ∈ orbitGeneratorSet T ∧ F₃ ∉ Set.extremePoints ℝ (linearGENEOSet T) := by
  let T : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
    MonoidHom.id _
  let o₁ : PermutantOrbit T := PermutantOrbit.mk T (id : Fin 3 → Fin 3)
  let o₂ : PermutantOrbit T :=
    PermutantOrbit.mk T ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)
  let o₃ : PermutantOrbit T :=
    PermutantOrbit.mk T ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3)
  let F₁ := (orbitCard T o₁ : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o₁)
  let F₂ := (orbitCard T o₂ : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o₂)
  let F₃ := (orbitCard T o₃ : ℝ)⁻¹ • geneoCLM (orbitIndicatorMeasure T o₃)
  obtain ⟨hcard1, hF1_eval⟩ := fin3_orbit1_card_eval
  obtain ⟨hcard2, hF2_eval⟩ := fin3_orbit2_card_eval
  obtain ⟨hcard3, hF3_eval⟩ := fin3_orbit3_card_eval
  have hF1_mem : F₁ ∈ linearGENEOSet T := orbitGenerator_mem_linearGENEOSet T o₁
  have hF2_mem : F₂ ∈ linearGENEOSet T := orbitGenerator_mem_linearGENEOSet T o₂
  have hF1_ne_F2 : F₁ ≠ F₂ := by
    intro hEq
    have h0 := congrArg (fun F : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) ↦ F (Pi.single 0 1) 0) hEq
    rw [hF1_eval, hF2_eval, Fin.sum_univ_three] at h0
    norm_num [Pi.single_apply] at h0
  have hF3_comb : F₃ = (1 / 3 : ℝ) • F₁ + (2 / 3 : ℝ) • F₂ := by
    ext φ y
    simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hF3_eval, hF1_eval, hF2_eval]
    ring
  have hF3_mem : F₃ ∈ orbitGeneratorSet T := Or.inl ⟨o₃, rfl⟩
  have hF3_not_ext : F₃ ∉ Set.extremePoints ℝ (linearGENEOSet T) := by
    intro hExt
    have hseg : F₃ ∈ openSegment ℝ F₁ F₂ := by
      refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, hF3_comb.symm⟩
    have h13 : F₁ = F₃ := hExt.2 hF1_mem hF2_mem hseg
    have h12 : F₁ = F₂ := by
      have h23 : (2 / 3 : ℝ) • F₁ = (2 / 3 : ℝ) • F₂ := by
        rw [← sub_eq_zero]
        calc
          (2 / 3 : ℝ) • F₁ - (2 / 3 : ℝ) • F₂
            = F₁ - ((1 / 3 : ℝ) • F₁ + (2 / 3 : ℝ) • F₂) := by module
          _ = F₁ - F₃ := by rw [← hF3_comb]
          _ = 0 := by rw [h13, sub_self]
      exact smul_right_injective _ (by norm_num : (2 / 3 : ℝ) ≠ 0) h23
    exact hF1_ne_F2 h12
  exact ⟨hcard1, hcard2, hcard3, hF1_mem, hF2_mem, hF1_ne_F2, hF3_comb, hF3_mem, hF3_not_ext⟩

end VertexNonMinimality

/-! ### 2. Non-transitive counterexample and heterogeneous witness -/

section CounterexampleAndWitness

/-- Counterexample showing that target transitivity `IsTransitiveOnTarget T` is required for
orbit-measure representation, orbit-indicator expansion, and convex-hull generation by
`orbitGeneratorSet T`: on `X = Y = Fin 2` with trivial groups `G = K = ⊥`, the Haar/Hadamard
operator `(φ 0 ± φ 1) / 2` is a linear GENEO, yet admits no representing signed measure `μ`, no
orbit-indicator expansion, and does not lie in `convexHull ℝ (orbitGeneratorSet T)`. -/
theorem nonTransitive_cor_convexity_counterexample :
    let T : (⊥ : Subgroup (Equiv.Perm (Fin 2))) →* (⊥ : Subgroup (Equiv.Perm (Fin 2))) :=
      MonoidHom.id _
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun φ y ↦
      if y = 0 then (φ 0 + φ 1) / 2 else (φ 0 - φ 1) / 2
    IsLinearGENEO T F ∧
      (¬ ∃ μ : @SignedMeasure (Fin 2 → Fin 2) ⊤,
        IsTPermutantMeasure T μ ∧ ∀ φ : Fin 2 → ℝ, F φ = geneoOfMeasure μ φ) ∧
      (¬ ∃ a : PermutantOrbit T → ℝ,
        ∀ φ : Fin 2 → ℝ, F φ = ∑ o : PermutantOrbit T,
          a o • geneoOfMeasure (orbitIndicatorMeasure T o) φ) ∧
      (∃ F_clm ∈ linearGENEOSet T,
        (∀ φ, F_clm φ = F φ) ∧ F_clm ∉ convexHull ℝ (orbitGeneratorSet T)) := by
  classical
  let T : (⊥ : Subgroup (Equiv.Perm (Fin 2))) →* (⊥ : Subgroup (Equiv.Perm (Fin 2))) :=
    MonoidHom.id _
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun φ y ↦
    if y = 0 then (φ 0 + φ 1) / 2 else (φ 0 - φ 1) / 2
  have hlin : IsLinearMap ℝ F :=
    { map_add := fun φ₁ φ₂ ↦ by
        ext y
        fin_cases y <;> simp only [F, Pi.add_apply] <;> norm_num <;> ring
      map_smul := fun c φ ↦ by
        ext y
        fin_cases y <;> simp only [F, Pi.smul_apply, smul_eq_mul] <;> norm_num <;> ring }
  have heq : IsGroupEquivariant T F := by
    intro φ g
    have hg : (g : Equiv.Perm (Fin 2)) = 1 := Subgroup.mem_bot.mp g.2
    have hTg : (T g : Equiv.Perm (Fin 2)) = 1 := Subgroup.mem_bot.mp (T g).2
    ext y
    simp only [Function.comp_apply, hg, hTg, Equiv.Perm.coe_one, id_eq, Function.comp_id]
  have hnorm_le : ∀ φ : Fin 2 → ℝ, ‖F φ‖ ≤ ‖φ‖ := by
    intro φ
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg φ)]
    intro y
    have h0 : |φ 0| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm φ 0
    have h1 : |φ 1| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm φ 1
    rw [Real.norm_eq_abs]
    fin_cases y
    · change |(φ 0 + φ 1) / 2| ≤ ‖φ‖
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (φ 0) (φ 1)]
    · change |(φ 0 - φ 1) / 2| ≤ ‖φ‖
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (φ 0) (φ 1)]
  have hne : IsNonExpansive F :=
    (isNonExpansive_iff_norm_le_of_isLinearMap hlin).mpr hnorm_le
  have hno_meas : ¬ ∃ μ : @SignedMeasure (Fin 2 → Fin 2) ⊤,
      IsTPermutantMeasure T μ ∧ ∀ φ : Fin 2 → ℝ, F φ = geneoOfMeasure μ φ := by
    rintro ⟨μ, _, hrep⟩
    have h0 := congr_fun (hrep (fun _ ↦ 1)) 0
    have h1 := congr_fun (hrep (fun _ ↦ 1)) 1
    simp only [F, geneoOfMeasure_apply, one_mul, ↓reduceIte] at h0 h1
    have hne1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne1, ↓reduceIte] at h1
    linarith
  have hno_sum : ¬ ∃ a : PermutantOrbit T → ℝ,
      ∀ φ : Fin 2 → ℝ, F φ = ∑ o : PermutantOrbit T,
        a o • geneoOfMeasure (orbitIndicatorMeasure T o) φ := by
    rintro ⟨a, ha⟩
    let μ := ∑ o : PermutantOrbit T, a o • orbitIndicatorMeasure T o
    have hμ : IsTPermutantMeasure T μ :=
      (permutantMeasureSubmodule T).sum_mem fun o _ ↦
        (permutantMeasureSubmodule T).smul_mem (a o) (isTPermutantMeasure_orbitIndicatorMeasure T o)
    refine hno_meas ⟨μ, hμ, fun φ ↦ ?_⟩
    rw [ha φ, geneoOfMeasure_sum_smul]
  let F_clm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := F
      map_add' := hlin.map_add
      map_smul' := hlin.map_smul
      cont := AddMonoidHomClass.continuous_of_bound (hlin.mk' F) 1
        (fun φ ↦ by simpa using hnorm_le φ) }
  have hF_clm_mem : F_clm ∈ linearGENEOSet T := ⟨⟨hlin, heq⟩, hne⟩
  have hF_clm_not_hull : F_clm ∉ convexHull ℝ (orbitGeneratorSet T) := by
    intro hmem
    let S : Submodule ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
      Submodule.span ℝ (Set.range fun o : PermutantOrbit T ↦ geneoCLM (orbitIndicatorMeasure T o))
    have hsub : orbitGeneratorSet T ⊆ (S : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) := by
      rintro G₀ (⟨o, rfl⟩ | ⟨o, rfl⟩)
      · exact S.smul_mem _ (Submodule.subset_span ⟨o, rfl⟩)
      · exact S.neg_mem (S.smul_mem _ (Submodule.subset_span ⟨o, rfl⟩))
    have hS : F_clm ∈ S := convexHull_min hsub S.convex hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hS
    rcases hS with ⟨a, ha⟩
    refine hno_sum ⟨a, fun φ ↦ ?_⟩
    have hφ : F φ = F_clm φ := rfl
    rw [hφ, ← ha]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, geneoCLM_apply]
  exact ⟨⟨⟨hlin, heq⟩, hne⟩, hno_meas, hno_sum, ⟨F_clm, hF_clm_mem, fun _ ↦ rfl, hF_clm_not_hull⟩⟩

private lemma sameRowMeasure_singleton (m n : ℕ) (h : Fin m → Fin m × Fin n) :
    sameRowMeasure m n {h} = if ∀ i : Fin m, (h i).1 = i then 1 else 0 := by
  change signedMeasureOfMass (fun f : Fin m → Fin m × Fin n ↦
    if ∀ i : Fin m, (f i).1 = i then (1 : ℝ) else 0) {h} = _
  rw [signedMeasureOfMass_singleton]

/-- Non-degenerate heterogeneous witness (`Fin 2 × Fin 2 → Fin 2`):
`linearGENEOSet (matrixRowProjHom 2 2)` is compact, convex, equal to
`convexHull ℝ (orbitGeneratorSet (matrixRowProjHom 2 2))`, and contains the nonzero row-averaging
GENEO `(1 / 4 : ℝ) • geneoCLM (sameRowMeasure 2 2)`. -/
theorem heterogeneous_compact_convex_witness :
    IsCompact (linearGENEOSet (matrixRowProjHom 2 2)) ∧
      Convex ℝ (linearGENEOSet (matrixRowProjHom 2 2)) ∧
      linearGENEOSet (matrixRowProjHom 2 2) =
        convexHull ℝ (orbitGeneratorSet (matrixRowProjHom 2 2)) ∧
      ((1 / 4 : ℝ) • geneoCLM (sameRowMeasure 2 2)) ∈ linearGENEOSet (matrixRowProjHom 2 2) ∧
      ((1 / 4 : ℝ) • geneoCLM (sameRowMeasure 2 2)) ≠ 0 := by
  classical
  have htrans : IsTransitiveOnTarget (matrixRowProjHom 2 2) := by
    intro i₁ i₂
    let k : Equiv.Perm (Fin 2) := Equiv.swap i₁ i₂
    let g : matrixRowPermGroup 2 2 := ⟨Equiv.prodCongr k 1, k, 1, rfl⟩
    refine ⟨g, ?_⟩
    have hfst := matrixRowProjHom_apply_fst 2 2 g i₁ 0
    rw [← hfst]
    simp [g, k]
  let F_row : (Fin 2 × Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (1 / 4 : ℝ) • geneoCLM (sameRowMeasure 2 2)
  let μ_row : @SignedMeasure (Fin 2 → Fin 2 × Fin 2) ⊤ := (1 / 4 : ℝ) • sameRowMeasure 2 2
  have hμ_perm : IsTPermutantMeasure (matrixRowProjHom 2 2) μ_row :=
    (permutantMeasureSubmodule (matrixRowProjHom 2 2)).smul_mem _
      (isTPermutantMeasure_sameRowMeasure 2 2)
  have hcard_same : (Finset.univ.filter (fun h : Fin 2 → Fin 2 × Fin 2 ↦
      ∀ i : Fin 2, (h i).1 = i)).card = 4 := by
    decide
  have hsum_same : ∑ h : Fin 2 → Fin 2 × Fin 2, |sameRowMeasure 2 2 {h}| = 4 := by
    calc
      ∑ h : Fin 2 → Fin 2 × Fin 2, |sameRowMeasure 2 2 {h}|
        = ∑ h : Fin 2 → Fin 2 × Fin 2,
            if ∀ i : Fin 2, (h i).1 = i then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [sameRowMeasure_singleton]
          split_ifs <;> norm_num
      _ = ((Finset.univ.filter (fun h : Fin 2 → Fin 2 × Fin 2 ↦
            ∀ i : Fin 2, (h i).1 = i)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = 4 := by rw [hcard_same]; norm_num
  have hμ_norm : ∑ h : Fin 2 → Fin 2 × Fin 2, |μ_row {h}| ≤ 1 := by
    calc
      ∑ h : Fin 2 → Fin 2 × Fin 2, |μ_row {h}|
        = ∑ h : Fin 2 → Fin 2 × Fin 2, (1 / 4 : ℝ) * |sameRowMeasure 2 2 {h}| := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [show μ_row {h} = (1 / 4 : ℝ) * sameRowMeasure 2 2 {h} from rfl,
            abs_mul, abs_of_nonneg (by norm_num)]
      _ = (1 / 4 : ℝ) * ∑ h : Fin 2 → Fin 2 × Fin 2, |sameRowMeasure 2 2 {h}| :=
          (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [hsum_same]; norm_num
      _ ≤ 1 := le_rfl
  have hF_mem : F_row ∈ linearGENEOSet (matrixRowProjHom 2 2) := by
    rw [mem_linearGENEOSet_iff]
    have hcoe : (⇑F_row) = geneoOfMeasure μ_row := by
      ext φ y
      simp only [F_row, μ_row, smul_apply, Pi.smul_apply, smul_eq_mul,
        geneoCLM_apply, geneoOfMeasure_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      ring
    rw [hcoe]
    exact geneoOfMeasure_isLinearGENEO hμ_perm hμ_norm
  have hF_ne : F_row ≠ 0 := by
    intro h0
    have heval := congrArg (fun F : (Fin 2 × Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ F (fun _ ↦ 1) 0) h0
    simp only [F_row, smul_apply, Pi.smul_apply, smul_eq_mul,
      zero_apply, Pi.zero_apply, geneoCLM_apply, geneoOfMeasure_apply,
      one_mul] at heval
    have hsum1 : ∑ h : Fin 2 → Fin 2 × Fin 2, sameRowMeasure 2 2 {h} = 4 := by
      calc
        ∑ h : Fin 2 → Fin 2 × Fin 2, sameRowMeasure 2 2 {h}
          = ∑ h : Fin 2 → Fin 2 × Fin 2,
              if ∀ i : Fin 2, (h i).1 = i then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun h _ ↦ sameRowMeasure_singleton 2 2 h
        _ = ((Finset.univ.filter (fun h : Fin 2 → Fin 2 × Fin 2 ↦
              ∀ i : Fin 2, (h i).1 = i)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = 4 := by rw [hcard_same]; norm_num
    rw [hsum1] at heval
    norm_num at heval
  exact ⟨linearGENEOSet_isCompact (matrixRowProjHom 2 2),
    linearGENEOSet_convex (matrixRowProjHom 2 2),
    linearGENEOSet_eq_convexHull htrans,
    hF_mem, hF_ne⟩

end CounterexampleAndWitness

end Papers.arxiv_2601_03910
