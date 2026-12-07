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

public import Papers.arxiv_2607_20563.Defs

/-!
# Parametric Fuzzy Vectors, Level Reconstruction, and Reparameterization (`arXiv:2607.20563`)

This module formalizes the Section 3 results of Daraby and Haddadzadeh (`arXiv:2607.20563v1`) on
parametric fuzzy vectors $\widetilde{x} = \{x_\alpha\}_{\alpha \in (0, 1]}$ and their induced
Zadeh membership functions $\mu_{\widetilde{x}} : V \to [0, 1]$:

1. **Nestedness and normalization of level and tail spaces (`Definition 3.1`, `Remark 3.1`)**:
   - `FuzzyLabeling.tailSubspace_antitone`, `FuzzyLabeling.levelSubspace_le_tailSubspace`,
     `FuzzyLabeling.levelSubspace_one_eq`, `FuzzyLabeling.tailSubspace_one_eq`, and
     `FuzzyLabeling.isSubspaceFiltration_tailSubspace`.
2. **Injective parameterization and level reconstruction (`Remark 3.2`, `Lemma 3.1`)**:
   - `FuzzyVector.inducedMembership_apply_of_injective`: if $\alpha \mapsto x_\alpha$ is
     injective, then $\mu_{\widetilde{x}}(x_\alpha) = \alpha$ for all $\alpha \in (0, 1]$.
   - `FuzzyVector.eq_rep_of_inducedMembership_eq`: under injectivity, $x_\alpha$ is the unique
     point of $\widetilde{x}$ with membership $\alpha$, and `inducedMembership` uniquely determines
     $\widetilde{x}$ (`FuzzyVector.injective_inducedMembership`).
   - `FuzzyVector.inducedMembership_apply_not_mem`: off the support $\widetilde{x}$,
     $\mu_{\widetilde{x}}(y) = 0$.
   - `FuzzyVector.inducedMembership_level_reconstruction`: every point $y \in \widetilde{x}$
     satisfies
     $\mu_{\widetilde{x}}(y) = \sup\{\alpha \in (0, 1] : y \in [\mu_{\widetilde{x}}]_\alpha\}$.
3. **Reconstruction from $\alpha$-cuts and Negoita–Ralescu representation (`Proposition 3.1`,
   `Corollary 3.2`, `Remarks 3.3–3.5`)**:
   - `FuzzyVector.eq_inducedMembership_of_zadehAlphaCut`: if $\alpha \mapsto x_\alpha$ is
     injective and $[\mu]_\alpha = \{x_\beta : \beta \ge \alpha\}$ for all $\alpha \in (0, 1]$,
     then $\mu = \mu_{\widetilde{x}}$.
   - `FuzzyVector.inducedMembership_eq_iSup_cutIndicator`: classical $\alpha$-cut representation
     $\mu_{\widetilde{x}}(y) =
       \sup_{\alpha \in (0, 1]} \alpha \, \chi_{[\mu_{\widetilde{x}}]_\alpha}(y)$
     (holding unconditionally, without injectivity).
   - `FuzzyVector.inducedMembership_crisp_eq_one` and
     `FuzzyVector.inducedMembership_lt_one_of_ne_crisp`: under injectivity, the underlying crisp
     vector $x = x_1$ is the unique point of $\widetilde{x}$ with membership degree $1$.
4. **Change of level parameter (`Theorem 3.4`, plus strictly antitone companion)**:
   - `FuzzyVector.changeLevelParameter_strictMono` (`Theorem 3.4`): given a strictly increasing
     bijection $f : (0, 1] \simeq_o J$ onto a real interval $J \subseteq \mathbb{R}$, setting
     $p = f(\alpha)$ and $\alpha = f^{-1}(p)$ preserves membership levels, reparameterizes
     $\widetilde{x} = \{x_{f^{-1}(p)}\}_{p \in J}$, satisfies
     $\mu_{\widetilde{x}}(x_{f^{-1}(p)}) = f^{-1}(p)$, and preserves strict level order.
   - `FuzzyVector.changeLevelParameter_strictAnti`: order-reversing companion for strictly
     decreasing reparameterizations $e : (0, 1] \to J$, clarifying how order reverses while
     membership reconstruction remains valid (relevant to `Example 3.5`).

## Main declarations

- `FuzzyLabeling.tailSubspace_antitone`, `FuzzyLabeling.levelSubspace_one_eq`,
  `FuzzyLabeling.tailSubspace_one_eq`, `FuzzyLabeling.isSubspaceFiltration_tailSubspace`.
- `FuzzyVector.inducedMembership_apply_of_injective`, `FuzzyVector.eq_rep_of_inducedMembership_eq`,
  `FuzzyVector.injective_inducedMembership`, `FuzzyVector.eq_inducedMembership_of_zadehAlphaCut`,
  `FuzzyVector.inducedMembership_eq_iSup_cutIndicator`.
- `FuzzyVector.inducedMembership_crisp_eq_one`,
  `FuzzyVector.inducedMembership_lt_one_of_ne_crisp`.
- `FuzzyVector.changeLevelParameter_strictMono`, `FuzzyVector.changeLevelParameter_strictAnti`.

## Source correspondence

Corresponds to `FUZZY_VECTOR.tex`:
- Section 3 (`Definition 3.1`, `Remark 3.1`, `Remark 3.2`, `Lemma 3.1`, `Proposition 3.1`,
  `Corollary 3.2`, `Remarks 3.3–3.5`, `Theorem 3.4`, lines 143--600).

## Formalization Notes

None (see `ExamplesSection3.lean` and `README.md#formalization-notes` for the sign-monotonicity
remark on `Example 3.5`).
-/

public section

namespace Papers.arxiv_2607_20563

section LabelAndTailSpaces

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {X : Submodule 𝕜 V}

/-- Every level subspace `X_α` is contained in the tail subspace `X̃_α`. -/
lemma FuzzyLabeling.levelSubspace_le_tailSubspace (μ : FuzzyLabeling X)
    (α : Set.Ioc (0 : ℝ) 1) :
    μ.levelSubspace α ≤ μ.tailSubspace α := by
  refine Submodule.span_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨α, x, le_rfl, rfl⟩

/-- **Remark 3.1 (2)**: The tail subspaces `{X̃_α}_{α ∈ (0, 1]}` form a decreasing (antitone)
family of vector subspaces: if `α₁ ≤ α₂`, then `X̃_{α₂} ≤ X̃_{α₁}`. -/
theorem FuzzyLabeling.tailSubspace_antitone (μ : FuzzyLabeling X) :
    Antitone μ.tailSubspace := by
  intro α₁ α₂ hle
  refine Submodule.span_mono ?_
  rintro _ ⟨β, x, hα₂β, rfl⟩
  exact ⟨β, x, hle.trans hα₂β, rfl⟩

/-- The tail spaces of any fuzzy labeling form a subspace filtration in the sense of Ghrist
(`Definition 2.4`). -/
theorem FuzzyLabeling.isSubspaceFiltration_tailSubspace (μ : FuzzyLabeling X) :
    IsSubspaceFiltration μ.tailSubspace :=
  μ.tailSubspace_antitone

/-- At level `1`, the level space `X_1` equals `X`. -/
theorem FuzzyLabeling.levelSubspace_one_eq (μ : FuzzyLabeling X) :
    μ.levelSubspace posUnitOne = X := by
  apply le_antisymm
  · rw [FuzzyLabeling.levelSubspace_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [μ.apply_posUnitOne x]
    exact x.2
  · intro v hv
    refine Submodule.subset_span ?_
    exact ⟨⟨v, hv⟩, μ.apply_posUnitOne ⟨v, hv⟩⟩

/-- At level `1`, the tail space `X̃_1` equals `X`. -/
theorem FuzzyLabeling.tailSubspace_one_eq (μ : FuzzyLabeling X) :
    μ.tailSubspace posUnitOne = X := by
  apply le_antisymm
  · rw [FuzzyLabeling.tailSubspace_def, Submodule.span_le]
    rintro _ ⟨β, x, h1β, rfl⟩
    have hβ1 : β = posUnitOne := le_antisymm (le_posUnitOne β) h1β
    subst hβ1
    rw [μ.apply_posUnitOne x]
    exact x.2
  · exact le_trans (le_of_eq μ.levelSubspace_one_eq.symm)
      (μ.levelSubspace_le_tailSubspace posUnitOne)

end LabelAndTailSpaces

namespace FuzzyVector

variable {V : Type*}

private lemma posUnitToUnit_subtype_of_pos (u : unitInterval) (hu : 0 < (u : ℝ)) :
    posUnitToUnit ⟨(u : ℝ), hu, u.2.2⟩ = u :=
  Subtype.ext rfl

/-- Every representative `fv α` belongs to the support `fv.supportSet`. -/
lemma rep_mem_supportSet (fv : FuzzyVector V) (α : Set.Ioc (0 : ℝ) 1) :
    fv α ∈ fv.supportSet :=
  ⟨α, rfl⟩

/-- The underlying crisp vector `fv.crisp = fv 1` belongs to `fv.supportSet`. -/
lemma crisp_mem_supportSet (fv : FuzzyVector V) : fv.crisp ∈ fv.supportSet :=
  ⟨posUnitOne, fv.rep_one⟩

/-- For any vector `y` not in the range `{fv β : β ∈ (0, 1]}`, the induced membership function
evaluates to `0`. -/
theorem inducedMembership_apply_not_mem (fv : FuzzyVector V) {y : V}
    (hy : y ∉ fv.supportSet) : fv.inducedMembership y = 0 := by
  have hset : {β : Set.Ioc (0 : ℝ) 1 | fv β = y} = ∅ := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hβ
    exact hy ⟨β, hβ⟩
  simp [inducedMembership_apply, hset]

/-- At every representative `fv α`, `posUnitToUnit α ≤ fv.inducedMembership (fv α)`. -/
lemma posUnitToUnit_le_inducedMembership (fv : FuzzyVector V) (α : Set.Ioc (0 : ℝ) 1) :
    posUnitToUnit α ≤ fv.inducedMembership (fv α) :=
  posUnitToUnit_le_sSupPosUnit
    (show α ∈ {β : Set.Ioc (0 : ℝ) 1 | fv.rep β = fv α} from rfl)

/-- At the crisp vector `fv.crisp`, the induced membership function evaluates to `1`. -/
theorem inducedMembership_crisp_eq_one (fv : FuzzyVector V) :
    fv.inducedMembership fv.crisp = 1 :=
  sSupPosUnit_eq_one_of_posUnitOne_mem (by simp [fv.rep_one])

/-- **Remark 3.2 (level reconstruction)**: For every `y ∈ fv.supportSet`,
`(fv.inducedMembership y : ℝ)` equals
`sSup {(α : ℝ) | α ∈ (0, 1] ∧ y ∈ zadehAlphaCut fv.inducedMembership α}`. -/
theorem inducedMembership_level_reconstruction (fv : FuzzyVector V) {y : V}
    (hy : y ∈ fv.supportSet) :
    (fv.inducedMembership y : ℝ) =
      sSup ((Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) ''
        {α : Set.Ioc (0 : ℝ) 1 | y ∈ zadehAlphaCut fv.inducedMembership α}) := by
  obtain ⟨α₀, hα₀⟩ := hy
  have hpos : (0 : ℝ) < fv.inducedMembership y :=
    lt_of_lt_of_le (pos_val_posUnit α₀) (hα₀ ▸ posUnitToUnit_le_inducedMembership fv α₀)
  let αy : Set.Ioc (0 : ℝ) 1 := ⟨(fv.inducedMembership y : ℝ), hpos, unitInterval.le_one _⟩
  have hmem : αy ∈ {α : Set.Ioc (0 : ℝ) 1 | y ∈ zadehAlphaCut fv.inducedMembership α} := by
    rw [Set.mem_ofPred_eq, mem_zadehAlphaCut_iff]
    exact (posUnitToUnit_subtype_of_pos (fv.inducedMembership y) hpos).le
  refine le_antisymm ?_ ?_
  · exact le_csSup (bddAbove_val_image_posUnit _) ⟨αy, hmem, rfl⟩
  · exact val_sSupPosUnit_le ⟨αy, hmem⟩ fun α hα ↦ by
      rw [Set.mem_ofPred_eq, mem_zadehAlphaCut_iff] at hα
      exact hα

/-- **Lemma 3.1 (1)**: If `α ↦ fv α` is injective, then
`fv.inducedMembership (fv α) = posUnitToUnit α` for every `α ∈ (0, 1]`. -/
theorem inducedMembership_apply_of_injective (fv : FuzzyVector V)
    (hinj : Function.Injective fv.rep) (α : Set.Ioc (0 : ℝ) 1) :
    fv.inducedMembership (fv α) = posUnitToUnit α := by
  have hset : {β : Set.Ioc (0 : ℝ) 1 | fv β = fv α} = {α} := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact hinj.eq_iff
  ext
  simp [inducedMembership_apply, hset]

/-- **Lemma 3.1 (2a)**: If `α ↦ fv α` is injective, then `fv α` is the unique point
`y ∈ fv.supportSet` satisfying `fv.inducedMembership y = posUnitToUnit α`. -/
theorem eq_rep_of_inducedMembership_eq (fv : FuzzyVector V)
    (hinj : Function.Injective fv.rep) {α : Set.Ioc (0 : ℝ) 1} {y : V}
    (hy : y ∈ fv.supportSet) (hμ : fv.inducedMembership y = posUnitToUnit α) :
    y = fv α := by
  obtain ⟨β, rfl⟩ := hy
  rw [inducedMembership_apply_of_injective fv hinj β] at hμ
  exact congr_arg fv.rep (posUnitToUnit_injective hμ)

/-- **Lemma 3.1 (2b)**: On fuzzy vectors with injective parameterizations, the map
`fv ↦ fv.inducedMembership` is injective: `fv₁.inducedMembership = fv₂.inducedMembership` implies
`fv₁ = fv₂`. -/
theorem injective_inducedMembership {fv₁ fv₂ : FuzzyVector V}
    (h₁ : Function.Injective fv₁.rep) (h₂ : Function.Injective fv₂.rep)
    (heq : fv₁.inducedMembership = fv₂.inducedMembership) : fv₁ = fv₂ := by
  have hrep : ∀ α : Set.Ioc (0 : ℝ) 1, fv₁ α = fv₂ α := by
    intro α
    have hval1 : fv₁.inducedMembership (fv₁ α) = posUnitToUnit α :=
      inducedMembership_apply_of_injective fv₁ h₁ α
    have hval2 : fv₂.inducedMembership (fv₁ α) = posUnitToUnit α := by
      rw [← heq]; exact hval1
    have hmem2 : fv₁ α ∈ fv₂.supportSet := by
      by_contra hnot
      rw [inducedMembership_apply_not_mem fv₂ hnot] at hval2
      have hpos : (0 : ℝ) < (posUnitToUnit α : ℝ) := pos_val_posUnit α
      rw [← hval2] at hpos
      exact lt_irrefl 0 hpos
    exact eq_rep_of_inducedMembership_eq fv₂ h₂ hmem2 hval2
  ext α
  · exact hrep α
  · rw [← fv₁.rep_one, ← fv₂.rep_one]
    exact hrep posUnitOne

/-- **Remark 3.4**: Under injectivity, if `y ∈ fv.supportSet` and `y ≠ fv.crisp`, then
`fv.inducedMembership y < 1`. -/
theorem inducedMembership_lt_one_of_ne_crisp (fv : FuzzyVector V)
    (hinj : Function.Injective fv.rep) {y : V} (hy : y ∈ fv.supportSet) (hne : y ≠ fv.crisp) :
    fv.inducedMembership y < 1 := by
  obtain ⟨α, rfl⟩ := hy
  rw [inducedMembership_apply_of_injective fv hinj α]
  refine lt_of_le_of_ne unitInterval.le_one' ?_
  intro h1
  have hα1 : α = posUnitOne := posUnitToUnit_injective (h1.trans posUnitToUnit_posUnitOne.symm)
  apply hne
  rw [hα1, fv.rep_one]

/-- **Proposition 3.1**: Let `fv` be a fuzzy vector with injective parameterization
`α ↦ fv α`. If `μ : FuzzySet.LFuzzySet unitInterval V` satisfies
`zadehAlphaCut μ α = fv.tailSet α` for every `α ∈ (0, 1]`, then `μ = fv.inducedMembership`. -/
theorem eq_inducedMembership_of_zadehAlphaCut (fv : FuzzyVector V)
    (hinj : Function.Injective fv.rep) {μ : FuzzySet.LFuzzySet unitInterval V}
    (hcut : ∀ α : Set.Ioc (0 : ℝ) 1, zadehAlphaCut μ α = fv.tailSet α) :
    μ = fv.inducedMembership := by
  ext y
  by_cases hy : y ∈ fv.supportSet
  · obtain ⟨γ, rfl⟩ := hy
    rw [inducedMembership_apply_of_injective fv hinj γ, val_posUnitToUnit]
    have hmem : ∀ α : Set.Ioc (0 : ℝ) 1, α ≤ γ ↔ posUnitToUnit α ≤ μ (fv γ) := by
      intro α
      rw [← mem_zadehAlphaCut_iff, hcut α, mem_tailSet_iff]
      refine ⟨fun hαγ ↦ ⟨γ, hαγ, rfl⟩, ?_⟩
      rintro ⟨β, hαβ, hβγ⟩
      have heq : β = γ := hinj hβγ
      exact heq ▸ hαβ
    have hle : (γ : ℝ) ≤ (μ (fv γ) : ℝ) := (hmem γ).mp le_rfl
    have hge : (μ (fv γ) : ℝ) ≤ (γ : ℝ) := by
      by_contra hgt
      have hpos : (0 : ℝ) < (μ (fv γ) : ℝ) := lt_trans (pos_val_posUnit γ) (not_le.mp hgt)
      let δ : Set.Ioc (0 : ℝ) 1 := ⟨(μ (fv γ) : ℝ), hpos, unitInterval.le_one _⟩
      have hδle : δ ≤ γ := (hmem δ).mpr (posUnitToUnit_subtype_of_pos (μ (fv γ)) hpos).le
      exact not_lt.mpr hδle (not_le.mp hgt)
    exact le_antisymm hge hle
  · rw [inducedMembership_apply_not_mem fv hy]
    change (μ y : ℝ) = 0
    by_contra hne
    have hpos : (0 : ℝ) < (μ y : ℝ) :=
      lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hne)
    let α : Set.Ioc (0 : ℝ) 1 := ⟨(μ y : ℝ), hpos, unitInterval.le_one _⟩
    have hycut : y ∈ zadehAlphaCut μ α := by
      rw [mem_zadehAlphaCut_iff]
      exact (posUnitToUnit_subtype_of_pos (μ y) hpos).le
    rw [hcut α, mem_tailSet_iff] at hycut
    obtain ⟨β, _, hβy⟩ := hycut
    exact hy ⟨β, hβy⟩

/-- **Corollary 3.2**: Every fuzzy vector `fv` satisfies the classical $\alpha$-cut representation
`fv.inducedMembership y = ⨆ α ∈ (0, 1], if y ∈ zadehAlphaCut fv.inducedMembership α then α else 0`,
written cleanly in `ℝ` with `Set.indicator`. -/
theorem inducedMembership_eq_iSup_cutIndicator (fv : FuzzyVector V) (y : V) :
    (fv.inducedMembership y : ℝ) =
      ⨆ α : Set.Ioc (0 : ℝ) 1,
        (zadehAlphaCut fv.inducedMembership α).indicator (fun _ ↦ (α : ℝ)) y := by
  have hbdd : BddAbove (Set.range fun α : Set.Ioc (0 : ℝ) 1 ↦
      (zadehAlphaCut fv.inducedMembership α).indicator (fun _ ↦ (α : ℝ)) y) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨α, rfl⟩
    dsimp only
    by_cases hy : y ∈ zadehAlphaCut fv.inducedMembership α
    · rw [Set.indicator_of_mem hy]; exact α.2.2
    · rw [Set.indicator_of_notMem hy]; exact zero_le_one
  apply le_antisymm
  · by_cases h0 : (fv.inducedMembership y : ℝ) = 0
    · rw [h0]
      refine le_ciSup_of_le hbdd posUnitOne ?_
      by_cases hy : y ∈ zadehAlphaCut fv.inducedMembership posUnitOne
      · rw [Set.indicator_of_mem hy]; exact zero_le_one
      · rw [Set.indicator_of_notMem hy]
    · have hpos : (0 : ℝ) < (fv.inducedMembership y : ℝ) :=
        lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm h0)
      let αy : Set.Ioc (0 : ℝ) 1 := ⟨(fv.inducedMembership y : ℝ), hpos, unitInterval.le_one _⟩
      refine le_ciSup_of_le hbdd αy ?_
      have hy : y ∈ zadehAlphaCut fv.inducedMembership αy := by
        rw [mem_zadehAlphaCut_iff]
        exact (posUnitToUnit_subtype_of_pos (fv.inducedMembership y) hpos).le
      rw [Set.indicator_of_mem hy]
  · refine ciSup_le fun α ↦ ?_
    by_cases hy : y ∈ zadehAlphaCut fv.inducedMembership α
    · rw [Set.indicator_of_mem hy]
      exact hy
    · rw [Set.indicator_of_notMem hy]
      exact unitInterval.nonneg _

/-- **Theorem 3.4 (Change of Level Parameter)**: Let `fv` be a fuzzy vector with injective
parameterization and let `f : Set.Ioc (0 : ℝ) 1 ≃o J` be an order isomorphism (strictly increasing
bijection) onto a subtype `J ⊆ ℝ`. Writing `p = f α` and `α = f.symm p`, we have:
1. `f (α₀) = f α` for `posUnitToUnit α₀ = fv.inducedMembership (fv α)`, i.e.
   `(f.symm p : ℝ) = (fv.inducedMembership (fv α) : ℝ)` when `p = f α`;
2. the support `{fv α : α ∈ (0, 1]}` coincides with `{fv (f.symm p) : p ∈ J}`;
3. `(fv.inducedMembership (fv (f.symm p))) = posUnitToUnit (f.symm p)` for every `p ∈ J`;
4. `p₁ < p₂ ↔ f.symm p₁ < f.symm p₂` for all `p₁, p₂ ∈ J`. -/
theorem changeLevelParameter_strictMono (fv : FuzzyVector V)
    (hinj : Function.Injective fv.rep) {J : Set ℝ} (f : Set.Ioc (0 : ℝ) 1 ≃o J) :
    (∀ α : Set.Ioc (0 : ℝ) 1,
      (f α : ℝ) =
        (f ⟨(fv.inducedMembership (fv α) : ℝ),
          by rw [inducedMembership_apply_of_injective fv hinj α]; exact α.2.1,
          unitInterval.le_one _⟩ : ℝ)) ∧
    (fv.supportSet = Set.range (fun p : J ↦ fv (f.symm p))) ∧
    (∀ p : J, fv.inducedMembership (fv (f.symm p)) = posUnitToUnit (f.symm p)) ∧
    (∀ p₁ p₂ : J, p₁ < p₂ ↔ f.symm p₁ < f.symm p₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α
    have hmem :
        (⟨(fv.inducedMembership (fv α) : ℝ),
          by rw [inducedMembership_apply_of_injective fv hinj α]; exact α.2.1,
          unitInterval.le_one _⟩ : Set.Ioc (0 : ℝ) 1) = α :=
      Subtype.ext (congr_arg Subtype.val (inducedMembership_apply_of_injective fv hinj α) :
        (fv.inducedMembership (fv α) : ℝ) = (α : ℝ))
    rw [hmem]
  · ext y
    simp only [mem_supportSet_iff, Set.mem_range]
    refine ⟨fun ⟨α, hα⟩ ↦ ⟨f α, by simpa using hα⟩, fun ⟨p, hp⟩ ↦ ⟨f.symm p, hp⟩⟩
  · intro p
    exact inducedMembership_apply_of_injective fv hinj (f.symm p)
  · intro p₁ p₂
    exact f.symm.lt_iff_lt.symm

/-- Order-reversing companion of `changeLevelParameter_strictMono` for a strictly decreasing
reparameterization `e : Set.Ioc (0 : ℝ) 1 ≃ J` satisfying `∀ α₁ α₂, α₁ < α₂ ↔ e α₂ < e α₁`
(such as `α ↦ -Real.log α` on `(0, 1] ≃ [0, ∞)`): support and membership reconstruction still hold,
while the parameter order is reversed (`p₁ < p₂ ↔ e.symm p₂ < e.symm p₁`). -/
theorem changeLevelParameter_strictAnti (fv : FuzzyVector V)
    (hinj : Function.Injective fv.rep) {J : Set ℝ} (e : Set.Ioc (0 : ℝ) 1 ≃ J)
    (hanti : ∀ α₁ α₂ : Set.Ioc (0 : ℝ) 1, α₁ < α₂ ↔ e α₂ < e α₁) :
    (fv.supportSet = Set.range (fun p : J ↦ fv (e.symm p))) ∧
    (∀ p : J, fv.inducedMembership (fv (e.symm p)) = posUnitToUnit (e.symm p)) ∧
    (∀ p₁ p₂ : J, p₁ < p₂ ↔ e.symm p₂ < e.symm p₁) := by
  refine ⟨?_, ?_, ?_⟩
  · ext y
    simp only [mem_supportSet_iff, Set.mem_range]
    refine ⟨fun ⟨α, hα⟩ ↦ ⟨e α, by simpa using hα⟩, fun ⟨p, hp⟩ ↦ ⟨e.symm p, hp⟩⟩
  · intro p
    exact inducedMembership_apply_of_injective fv hinj (e.symm p)
  · intro p₁ p₂
    have h := hanti (e.symm p₂) (e.symm p₁)
    simpa only [Equiv.apply_symm_apply] using h.symm

end FuzzyVector

end Papers.arxiv_2607_20563
