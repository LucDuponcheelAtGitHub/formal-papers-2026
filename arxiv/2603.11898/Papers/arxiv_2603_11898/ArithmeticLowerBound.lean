module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.ChazelleLowerBound
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colored Lower Bound in the Arithmetic Model (`sec:Lower_bound`)

Formalizes the remainder of Section 4 (`main.tex:646-785`) unconditionally under standard Lean
axioms:

1. **Monochromatic Generator Lemma** (`main.tex:653-658`): over any faithful semigroup, every
   generator used in a colored storage scheme for color `c` contains only points of color `c`, so
   every optimal (minimum-size) colored storage scheme consists solely of monochromatic generators
   and decomposes into `φ` independent single-color storage schemes with additive cost
   `t(P, Γ, Q) = ∑_c t(P_c, Γ_c, Q)`.
2. **Lemma `lem:probabilityHalfSuccesses`** (`main.tex:679-685`): for `X ~ Binomial(n, p)` with
   `n ≥ 1` and `p ≥ 1 / 2`, `P(X ≥ n / 2) ≥ p`, following the paper's exact first-trial pairing
   argument (`main.tex:687-722`).
3. **Convexity of `f(m_c) = (log (2 m_c / (n / φ)))^{-(d - 1)}`** (`main.tex:768-776`) via
   derivative monotonicity and Jensen's inequality.
4. **Theorem `lem:lower_bound`** (`main.tex:728-739`): unconditional
   `Ω(φ (log(n/φ)/log(2m/n))^{d-1})` high-probability arithmetic lower bound for colored dominance
   weight reporting (proved both in universal-over-`Γ` form and joint `(P, Q)` probability form,
   without assuming cross-color independence).

## Main definitions

* `domColorSet`, `ColoredStorageScheme`, `coloredQueryCostForColor`, `coloredQueryCost`,
  `IsOptimalColoredScheme`.
* `flattenColoredPoints`, `coloredPointColor`, `splitColoredScheme`, `randColoredPointsMeasure`.

## Main results

* `lemma_monochromatic_generators`, `coloredQueryCost_eq_sum_split`.
* `lemma_probabilityHalfSuccesses_sum`, `lemma_probabilityHalfSuccesses`.
* `convexOn_inv_log_pow`, `lemma_even_generator_split_optimal`.
* `lemma_lower_bound_universal`, `lemma_lower_bound`.
-/

public section

namespace Papers.arxiv_2603_11898

open MeasureTheory
open scoped ENNReal

/-! ### Colored arithmetic storage schemes and monochromatic generators (`main.tex:646-674`) -/

/-- The subset of point indices in `P` of color `c` dominated by query corner `q`. -/
@[expose] public noncomputable def domColorSet {d n φ : ℕ} (P : Fin n → (Fin d → ℝ))
    (col : Fin n → Fin φ) (q : Fin d → ℝ) (c : Fin φ) : Finset (Fin n) :=
  (domSet P q).filter fun i ↦ col i = c

/-- Membership characterization for `domColorSet`. -/
public theorem mem_domColorSet {d n φ : ℕ} (P : Fin n → (Fin d → ℝ)) (col : Fin n → Fin φ)
    (q : Fin d → ℝ) (c : Fin φ) (i : Fin n) :
    i ∈ domColorSet P col q c ↔ (∀ r : Fin d, P i r ≤ q r) ∧ col i = c := by
  simp [domColorSet, mem_domSet]

/-- A colored arithmetic storage scheme `Γ` for `n` colored points `(P, col)` in `ℝ^d` over a
commutative semigroup `(S, +)` (`main.tex:646-662`). For every query `q` and every active color `c`
appearing in `domSet P q`, `Γ` must provide a positive integer combination of stored generators
evaluating to the color-`c` weight sum universally over all weight assignments `w : Fin n → S`. -/
public structure ColoredStorageScheme {d n φ : ℕ} (P : Fin n → (Fin d → ℝ))
    (col : Fin n → Fin φ) (S : Type*) [AddCommSemigroup S] where
  /-- Stored generators (nonempty subsets of point indices). -/
  generators : Finset (Finset (Fin n))
  /-- Every stored generator is nonempty. -/
  nonempty_gen : ∀ g ∈ generators, g.Nonempty
  /-- Every nonempty color-`c` query set is answered universally over all weight assignments. -/
  answers : ∀ (q : Fin d → ℝ) (c : Fin φ), (domColorSet P col q c).Nonempty →
    ∃ F ⊆ generators, ∃ coeff : Finset (Fin n) → ℕ+,
      F.Nonempty ∧
      ∀ w : Fin n → S,
        ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
          ∑ i ∈ domColorSet P col q c, AddZeroExt.of (w i)

/-- Minimum number of generators in `Γ` needed to compute the total weight of color `c` in `q`. -/
public noncomputable def coloredQueryCostForColor {d n φ : ℕ} {S : Type*} [AddCommSemigroup S]
    (P : Fin n → (Fin d → ℝ)) (col : Fin n → Fin φ) (Γ : ColoredStorageScheme P col S)
    (q : Fin d → ℝ) (c : Fin φ) : ℕ :=
  if (domColorSet P col q c).Nonempty then
    sInf { k : ℕ | ∃ F ⊆ Γ.generators, ∃ coeff : Finset (Fin n) → ℕ+,
      F.card = k ∧
      ∀ w : Fin n → S,
        ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
          ∑ i ∈ domColorSet P col q c, AddZeroExt.of (w i) }
  else 0

/-- Total arithmetic query cost `t(P, Γ, Q) = ∑_c t_c(P, Γ, Q)` of a colored storage scheme
(`main.tex:667-673`). -/
public noncomputable def coloredQueryCost {d n φ : ℕ} {S : Type*} [AddCommSemigroup S]
    (P : Fin n → (Fin d → ℝ)) (col : Fin n → Fin φ) (Γ : ColoredStorageScheme P col S)
    (q : Fin d → ℝ) : ℕ :=
  ∑ c : Fin φ, coloredQueryCostForColor P col Γ q c

/-- A colored storage scheme `Γ` is size-optimal if no valid colored storage scheme for `(P, col)`
stores strictly fewer generators. -/
@[expose] public def IsOptimalColoredScheme {d n φ : ℕ} {S : Type*} [AddCommSemigroup S]
    (P : Fin n → (Fin d → ℝ)) (col : Fin n → Fin φ) (Γ : ColoredStorageScheme P col S) : Prop :=
  ∀ Γ' : ColoredStorageScheme P col S, Γ.generators.card ≤ Γ'.generators.card

/-- Over any faithful semigroup, any generator `g` appearing in a valid answer for color `c` on
query `q` contains exclusively points of color `c` (`main.tex:659-661`). -/
public theorem generator_monochromatic_of_answer {d n φ : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) {P : Fin n → (Fin d → ℝ)} {col : Fin n → Fin φ}
    {q : Fin d → ℝ} {c : Fin φ} (hq : (domColorSet P col q c).Nonempty)
    {F : Finset (Finset (Fin n))} (hF_ne : ∀ g ∈ F, g.Nonempty) (coeff : Finset (Fin n) → ℕ+)
    (heq : ∀ w : Fin n → S,
      ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
        ∑ i ∈ domColorSet P col q c, AddZeroExt.of (w i)) :
    ∀ g ∈ F, ∀ i ∈ g, col i = c := by
  obtain ⟨_, hbi⟩ := faithful_biUnion_eq hfaith hq hF_ne coeff heq
  intro g hgF i hig
  have hi_mem : i ∈ domColorSet P col q c := by
    rw [← hbi]; exact Finset.mem_biUnion.mpr ⟨g, hgF, hig⟩
  exact (Finset.mem_filter.mp hi_mem).2

/-- Restricting any colored storage scheme over a faithful semigroup to its monochromatic
generators yields a valid colored storage scheme with `≤ Γ.generators.card` generators. -/
public noncomputable def filterMonochromaticScheme {d n φ : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) {P : Fin n → (Fin d → ℝ)} {col : Fin n → Fin φ}
    (Γ : ColoredStorageScheme P col S) : ColoredStorageScheme P col S where
  generators := Γ.generators.filter fun g ↦ ∃ c : Fin φ, ∀ i ∈ g, col i = c
  nonempty_gen g hg := Γ.nonempty_gen g (Finset.mem_filter.mp hg).1
  answers q c hq := by
    obtain ⟨F, hFsub, coeff, hFne, heq⟩ := Γ.answers q c hq
    refine ⟨F, ?_, coeff, hFne, heq⟩
    intro g hgF
    have hmono := generator_monochromatic_of_answer hfaith hq
      (fun g' hg' ↦ Γ.nonempty_gen g' (hFsub hg')) coeff heq g hgF
    exact Finset.mem_filter.mpr ⟨hFsub hgF, c, hmono⟩

/-- **Monochromatic Generator Lemma** (`main.tex:653-658`):
Over any faithful semigroup, every generator in an optimal (minimum-size) colored storage scheme
`Γ` contains points of only a single color. -/
public theorem lemma_monochromatic_generators {d n φ : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) {P : Fin n → (Fin d → ℝ)} {col : Fin n → Fin φ}
    (Γ : ColoredStorageScheme P col S) (hopt : IsOptimalColoredScheme P col Γ) :
    ∀ g ∈ Γ.generators, ∃ c : Fin φ, ∀ i ∈ g, col i = c := by
  let Γ' := filterMonochromaticScheme hfaith Γ
  have hsub : Γ'.generators ⊆ Γ.generators := Finset.filter_subset _ _
  have hcard_ge : Γ.generators.card ≤ Γ'.generators.card := hopt Γ'
  have heq : Γ'.generators = Γ.generators := Finset.eq_of_subset_of_card_le hsub hcard_ge
  intro g hg
  rw [← heq] at hg
  exact (Finset.mem_filter.mp hg).2

/-! ### Decomposition of equal-color-count colored storage schemes (`main.tex:663-674`) -/

/-- Flatten a family `P : Fin φ → Fin m_pt → (Fin d → ℝ)` of `φ` equal-size color classes into a
single indexed point set of size `φ * m_pt`. -/
@[expose] public def flattenColoredPoints {d φ m_pt : ℕ}
    (P : Fin φ → Fin m_pt → (Fin d → ℝ)) : Fin (φ * m_pt) → (Fin d → ℝ) :=
  fun idx ↦ let cp := finProdFinEquiv.symm idx; P cp.1 cp.2

/-- Color map for a flattened `φ`-color point set with `m_pt` points per color. -/
@[expose] public def coloredPointColor (φ m_pt : ℕ) : Fin (φ * m_pt) → Fin φ :=
  fun idx ↦ (finProdFinEquiv.symm idx).1

/-- Extract the color-`c` uncolored `StorageScheme` `Γ_c` from a colored storage scheme `Γ` on
`flattenColoredPoints P`. -/
public noncomputable def splitColoredScheme {d φ m_pt : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) (P : Fin φ → Fin m_pt → (Fin d → ℝ))
    (Γ : ColoredStorageScheme (flattenColoredPoints P) (coloredPointColor φ m_pt) S)
    (c : Fin φ) : StorageScheme (P c) S where
  generators :=
    (Γ.generators.filter fun g ↦ ∀ idx ∈ g, coloredPointColor φ m_pt idx = c).image
      (fun g ↦ g.image fun idx ↦ (finProdFinEquiv.symm idx).2)
  nonempty_gen g' hg' := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    exact (Γ.nonempty_gen g (Finset.mem_filter.mp hg).1).image _
  answers q hq := by
    classical
    have hq_col :
        (domColorSet (flattenColoredPoints P) (coloredPointColor φ m_pt) q c).Nonempty := by
      obtain ⟨j, hj⟩ := hq
      refine ⟨finProdFinEquiv (c, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
      · intro r
        simpa [flattenColoredPoints] using (Finset.mem_filter.mp hj).2 r
      · simp [coloredPointColor]
    obtain ⟨F, hFsub, coeff, hFne, heq⟩ := Γ.answers q c hq_col
    have hmono : ∀ g ∈ F, ∀ idx ∈ g, coloredPointColor φ m_pt idx = c :=
      generator_monochromatic_of_answer hfaith hq_col
        (fun g hg ↦ Γ.nonempty_gen g (hFsub hg)) coeff heq
    let proj : Finset (Fin (φ * m_pt)) → Finset (Fin m_pt) :=
      fun g ↦ g.image fun idx ↦ (finProdFinEquiv.symm idx).2
    let lift : Finset (Fin m_pt) → Finset (Fin (φ * m_pt)) :=
      fun g' ↦ g'.image fun j ↦ finProdFinEquiv (c, j)
    have hproj_inj : Set.InjOn proj (F : Set (Finset (Fin (φ * m_pt)))) := by
      intro g₁ hg₁ g₂ hg₂ hpeq
      ext idx
      constructor <;> intro hmem
      · have hcol1 := hmono g₁ hg₁ idx hmem
        have hmem_p : (finProdFinEquiv.symm idx).2 ∈ proj g₂ :=
          hpeq ▸ Finset.mem_image.mpr ⟨idx, hmem, rfl⟩
        obtain ⟨idx', hidx', heq2⟩ := Finset.mem_image.mp hmem_p
        have hcol2 := hmono g₂ hg₂ idx' hidx'
        have hpair : finProdFinEquiv.symm idx' = finProdFinEquiv.symm idx :=
          Prod.ext (by simpa [coloredPointColor] using hcol2.trans hcol1.symm) heq2
        have hidx_eq : idx' = idx := finProdFinEquiv.symm.injective hpair
        exact hidx_eq ▸ hidx'
      · have hcol2 := hmono g₂ hg₂ idx hmem
        have hmem_p : (finProdFinEquiv.symm idx).2 ∈ proj g₁ :=
          hpeq.symm ▸ Finset.mem_image.mpr ⟨idx, hmem, rfl⟩
        obtain ⟨idx', hidx', heq1⟩ := Finset.mem_image.mp hmem_p
        have hcol1 := hmono g₁ hg₁ idx' hidx'
        have hpair : finProdFinEquiv.symm idx' = finProdFinEquiv.symm idx :=
          Prod.ext (by simpa [coloredPointColor] using hcol1.trans hcol2.symm) heq1
        have hidx_eq : idx' = idx := finProdFinEquiv.symm.injective hpair
        exact hidx_eq ▸ hidx'
    have hlift_proj : ∀ g ∈ F, lift (proj g) = g := by
      intro g hg
      ext idx
      simp only [lift, proj, Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨idx', hidx', rfl⟩, rfl⟩
        have hcol' := hmono g hg idx' hidx'
        have heq_idx : finProdFinEquiv (c, (finProdFinEquiv.symm idx').2) = idx' := by
          have : (c, (finProdFinEquiv.symm idx').2) = finProdFinEquiv.symm idx' :=
            Prod.ext hcol'.symm rfl
          rw [this, Equiv.apply_symm_apply]
        rw [heq_idx]; exact hidx'
      · intro hidx
        have hcol := hmono g hg idx hidx
        refine ⟨(finProdFinEquiv.symm idx).2, ⟨idx, hidx, rfl⟩, ?_⟩
        have : (c, (finProdFinEquiv.symm idx).2) = finProdFinEquiv.symm idx :=
          Prod.ext hcol.symm rfl
        rw [this, Equiv.apply_symm_apply]
    refine ⟨F.image proj, ?_, fun g' ↦ coeff (lift g'), hFne.image proj, ?_⟩
    · intro g' hg'
      obtain ⟨g, hgF, rfl⟩ := Finset.mem_image.mp hg'
      exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hFsub hgF, hmono g hgF⟩, rfl⟩
    · intro w
      let wFull : Fin (φ * m_pt) → S := fun idx ↦ w (finProdFinEquiv.symm idx).2
      have h1 := heq wFull
      have hL : ∑ g' ∈ F.image proj, (coeff (lift g') : ℕ) • (∑ j ∈ g', AddZeroExt.of (w j)) =
          ∑ g ∈ F, (coeff g : ℕ) • (∑ idx ∈ g, AddZeroExt.of (wFull idx)) := by
        rw [Finset.sum_image hproj_inj]
        apply Finset.sum_congr rfl
        intro g hgF
        rw [hlift_proj g hgF]
        congr 1
        dsimp only [proj]
        rw [Finset.sum_image]
        intro idx₁ h₁ idx₂ h₂ heq_snd
        have hc1 := hmono g hgF idx₁ h₁
        have hc2 := hmono g hgF idx₂ h₂
        exact finProdFinEquiv.symm.injective (Prod.ext (hc1.trans hc2.symm) heq_snd)
      have hR : ∑ j ∈ domSet (P c) q, AddZeroExt.of (w j) =
          ∑ idx ∈ domColorSet (flattenColoredPoints P) (coloredPointColor φ m_pt) q c,
            AddZeroExt.of (wFull idx) := by
        have hdom_eq : domColorSet (flattenColoredPoints P) (coloredPointColor φ m_pt) q c =
            (domSet (P c) q).image (fun j ↦ finProdFinEquiv (c, j)) := by
          ext idx
          rw [domColorSet, Finset.mem_filter, mem_domSet, Finset.mem_image]
          simp only [flattenColoredPoints, coloredPointColor, mem_domSet]
          constructor
          · intro ⟨hle, hcol⟩
            refine ⟨(finProdFinEquiv.symm idx).2, fun r ↦ ?_, ?_⟩
            · have hle' := hle r; rw [hcol] at hle'; exact hle'
            · have : (c, (finProdFinEquiv.symm idx).2) = finProdFinEquiv.symm idx :=
                Prod.ext hcol.symm rfl
              rw [this, Equiv.apply_symm_apply]
          · rintro ⟨j, hle, rfl⟩
            exact ⟨fun r ↦ by simpa [Equiv.symm_apply_apply] using hle r,
              by simp [Equiv.symm_apply_apply]⟩
        rw [hdom_eq, Finset.sum_image]
        · apply Finset.sum_congr rfl; intro j _
          dsimp only [wFull]; rw [Equiv.symm_apply_apply]
        · intro j₁ _ j₂ _ h; exact (Prod.mk.inj (finProdFinEquiv.injective h)).2
      rw [hL, hR, h1]

/-- The color-wise storage schemes `splitColoredScheme` have total size at most `|Γ|`
(`∑_c |Γ_c| ≤ |Γ|`, `main.tex:663-667`). -/
public theorem splitColoredScheme_card_le {d φ m_pt : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) (P : Fin φ → Fin m_pt → (Fin d → ℝ))
    (Γ : ColoredStorageScheme (flattenColoredPoints P) (coloredPointColor φ m_pt) S) :
    ∑ c : Fin φ, (splitColoredScheme hfaith P Γ c).generators.card ≤ Γ.generators.card := by
  let Gc : Fin φ → Finset (Finset (Fin (φ * m_pt))) := fun c ↦
    Γ.generators.filter fun g ↦ ∀ idx ∈ g, coloredPointColor φ m_pt idx = c
  have hle_c : ∀ c : Fin φ, (splitColoredScheme hfaith P Γ c).generators.card ≤ (Gc c).card := by
    intro c
    exact Finset.card_image_le
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin φ)) Gc := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Gc c₁) (Gc c₂)
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    obtain ⟨idx, hidx⟩ := Γ.nonempty_gen g (Finset.mem_filter.mp hg1).1
    have h1 := (Finset.mem_filter.mp hg1).2 idx hidx
    have h2 := (Finset.mem_filter.mp hg2).2 idx hidx
    exact hne (h1.symm.trans h2)
  have hbi_sub : (Finset.univ : Finset (Fin φ)).biUnion Gc ⊆ Γ.generators := by
    intro g hg
    obtain ⟨c, _, hgc⟩ := Finset.mem_biUnion.mp hg
    exact (Finset.mem_filter.mp hgc).1
  calc ∑ c : Fin φ, (splitColoredScheme hfaith P Γ c).generators.card
      ≤ ∑ c : Fin φ, (Gc c).card := Finset.sum_le_sum fun c _ ↦ hle_c c
    _ = ((Finset.univ : Finset (Fin φ)).biUnion Gc).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Γ.generators.card := Finset.card_le_card hbi_sub

/-- Additivity of colored query cost across colors:
`t(P, Γ, Q) ≥ ∑_c t(P_c, Γ_c, Q)` (in fact equality, `main.tex:669-674`). -/
public theorem coloredQueryCost_ge_sum_split {d φ m_pt : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) (P : Fin φ → Fin m_pt → (Fin d → ℝ))
    (Γ : ColoredStorageScheme (flattenColoredPoints P) (coloredPointColor φ m_pt) S)
    (q : Fin d → ℝ) :
    ∑ c : Fin φ, queryCost (P c) (splitColoredScheme hfaith P Γ c) q ≤
      coloredQueryCost (flattenColoredPoints P) (coloredPointColor φ m_pt) Γ q := by
  classical
  unfold coloredQueryCost
  apply Finset.sum_le_sum
  intro c _
  by_cases hq : (domSet (P c) q).Nonempty
  · have hq_col :
        (domColorSet (flattenColoredPoints P) (coloredPointColor φ m_pt) q c).Nonempty := by
      obtain ⟨j, hj⟩ := hq
      refine ⟨finProdFinEquiv (c, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
      · intro r; simpa [flattenColoredPoints] using (Finset.mem_filter.mp hj).2 r
      · simp [coloredPointColor]
    let Kfull : Set ℕ := { k : ℕ | ∃ F ⊆ Γ.generators, ∃ coeff : Finset (Fin (φ * m_pt)) → ℕ+,
      F.card = k ∧
      ∀ w : Fin (φ * m_pt) → S,
        ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
          ∑ i ∈ domColorSet (flattenColoredPoints P) (coloredPointColor φ m_pt) q c,
            AddZeroExt.of (w i) }
    have hKfull_ne : Kfull.Nonempty := by
      obtain ⟨F, hFsub, coeff, _, heq⟩ := Γ.answers q c hq_col
      exact ⟨F.card, F, hFsub, coeff, rfl, heq⟩
    obtain ⟨F, hFsub, coeff, hFcard, heq⟩ := Nat.sInf_mem hKfull_ne
    have hmono : ∀ g ∈ F, ∀ idx ∈ g, coloredPointColor φ m_pt idx = c :=
      generator_monochromatic_of_answer hfaith hq_col
        (fun g hg ↦ Γ.nonempty_gen g (hFsub hg)) coeff heq
    let proj : Finset (Fin (φ * m_pt)) → Finset (Fin m_pt) :=
      fun g ↦ g.image fun idx ↦ (finProdFinEquiv.symm idx).2
    let lift : Finset (Fin m_pt) → Finset (Fin (φ * m_pt)) :=
      fun g' ↦ g'.image fun j ↦ finProdFinEquiv (c, j)
    have hproj_inj : Set.InjOn proj (F : Set (Finset (Fin (φ * m_pt)))) := by
      intro g₁ hg₁ g₂ hg₂ hpeq
      ext idx
      constructor <;> intro hmem
      · have hcol1 := hmono g₁ hg₁ idx hmem
        have hmem_p : (finProdFinEquiv.symm idx).2 ∈ proj g₂ :=
          hpeq ▸ Finset.mem_image.mpr ⟨idx, hmem, rfl⟩
        obtain ⟨idx', hidx', heq2⟩ := Finset.mem_image.mp hmem_p
        have hcol2 := hmono g₂ hg₂ idx' hidx'
        have hidx_eq : idx' = idx :=
          finProdFinEquiv.symm.injective (Prod.ext (hcol2.trans hcol1.symm) heq2)
        exact hidx_eq ▸ hidx'
      · have hcol2 := hmono g₂ hg₂ idx hmem
        have hmem_p : (finProdFinEquiv.symm idx).2 ∈ proj g₁ :=
          hpeq.symm ▸ Finset.mem_image.mpr ⟨idx, hmem, rfl⟩
        obtain ⟨idx', hidx', heq1⟩ := Finset.mem_image.mp hmem_p
        have hcol1 := hmono g₁ hg₁ idx' hidx'
        have hidx_eq : idx' = idx :=
          finProdFinEquiv.symm.injective (Prod.ext (hcol1.trans hcol2.symm) heq1)
        exact hidx_eq ▸ hidx'
    have hlift_proj : ∀ g ∈ F, lift (proj g) = g := by
      intro g hg
      ext idx
      simp only [lift, proj, Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨idx', hidx', rfl⟩, rfl⟩
        have hcol' := hmono g hg idx' hidx'
        have : (c, (finProdFinEquiv.symm idx').2) = finProdFinEquiv.symm idx' :=
          Prod.ext hcol'.symm rfl
        rw [this, Equiv.apply_symm_apply]; exact hidx'
      · intro hidx
        have hcol := hmono g hg idx hidx
        refine ⟨(finProdFinEquiv.symm idx).2, ⟨idx, hidx, rfl⟩, ?_⟩
        have : (c, (finProdFinEquiv.symm idx).2) = finProdFinEquiv.symm idx :=
          Prod.ext hcol.symm rfl
        rw [this, Equiv.apply_symm_apply]
    have hsub_gen : F.image proj ⊆ (splitColoredScheme hfaith P Γ c).generators := by
      intro g' hg'
      obtain ⟨g, hgF, rfl⟩ := Finset.mem_image.mp hg'
      dsimp only [splitColoredScheme]
      exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hFsub hgF, hmono g hgF⟩, rfl⟩
    have hsum_ok : ∀ w : Fin m_pt → S,
        ∑ g' ∈ F.image proj, (coeff (lift g') : ℕ) • (∑ j ∈ g', AddZeroExt.of (w j)) =
          ∑ j ∈ domSet (P c) q, AddZeroExt.of (w j) := by
      intro w
      let wFull : Fin (φ * m_pt) → S := fun idx ↦ w (finProdFinEquiv.symm idx).2
      have h1 := heq wFull
      have hL : ∑ g' ∈ F.image proj, (coeff (lift g') : ℕ) • (∑ j ∈ g', AddZeroExt.of (w j)) =
          ∑ g ∈ F, (coeff g : ℕ) • (∑ idx ∈ g, AddZeroExt.of (wFull idx)) := by
        rw [Finset.sum_image hproj_inj]
        apply Finset.sum_congr rfl; intro g hgF
        rw [hlift_proj g hgF]; congr 1; dsimp only [proj]
        rw [Finset.sum_image]
        intro idx₁ h₁ idx₂ h₂ heq_snd
        exact finProdFinEquiv.symm.injective
          (Prod.ext ((hmono g hgF idx₁ h₁).trans (hmono g hgF idx₂ h₂).symm) heq_snd)
      have hR : ∑ j ∈ domSet (P c) q, AddZeroExt.of (w j) =
          ∑ idx ∈ domColorSet (flattenColoredPoints P) (coloredPointColor φ m_pt) q c,
            AddZeroExt.of (wFull idx) := by
        have hdom_eq : domColorSet (flattenColoredPoints P) (coloredPointColor φ m_pt) q c =
            (domSet (P c) q).image (fun j ↦ finProdFinEquiv (c, j)) := by
          ext idx
          rw [domColorSet, Finset.mem_filter, mem_domSet, Finset.mem_image]
          simp only [flattenColoredPoints, coloredPointColor, mem_domSet]
          constructor
          · intro ⟨hle, hcol⟩
            refine ⟨(finProdFinEquiv.symm idx).2, fun r ↦ ?_, ?_⟩
            · have hle' := hle r; rw [hcol] at hle'; exact hle'
            · have : (c, (finProdFinEquiv.symm idx).2) = finProdFinEquiv.symm idx :=
                Prod.ext hcol.symm rfl
              rw [this, Equiv.apply_symm_apply]
          · rintro ⟨j, hle, rfl⟩
            exact ⟨fun r ↦ by simpa [Equiv.symm_apply_apply] using hle r,
              by simp [Equiv.symm_apply_apply]⟩
        rw [hdom_eq, Finset.sum_image]
        · apply Finset.sum_congr rfl; intro j _
          dsimp only [wFull]; rw [Equiv.symm_apply_apply]
        · intro j₁ _ j₂ _ h; exact (Prod.mk.inj (finProdFinEquiv.injective h)).2
      rw [hL, hR, h1]
    have hle_sInf : queryCost (P c) (splitColoredScheme hfaith P Γ c) q ≤ (F.image proj).card :=
      queryCost_le_of_answer (P c) (splitColoredScheme hfaith P Γ c) q hq hsub_gen
        (fun g' ↦ coeff (lift g')) hsum_ok
    have hcard_eq : (F.image proj).card = F.card := Finset.card_image_of_injOn hproj_inj
    have hcol_eq :
        coloredQueryCostForColor (flattenColoredPoints P) (coloredPointColor φ m_pt) Γ q c =
        sInf Kfull := by
      simp only [coloredQueryCostForColor, hq_col, ↓reduceIte]; rfl
    rw [hcol_eq, ← hFcard, ← hcard_eq]
    exact hle_sInf
  · rw [queryCost_eq_zero_of_not_nonempty (P c) _ q hq]; exact Nat.zero_le _

/-! ### Lemma `lem:probabilityHalfSuccesses` (`main.tex:679-723`) -/

/-- **Lemma `lem:probabilityHalfSuccesses` (real binomial sum form)** (`main.tex:679-723`):
For `n ≥ 1` independent Bernoulli trials each succeeding with probability `p ∈ [1 / 2, 1]`,
`P(X ≥ n / 2) ≥ p`. Follows the paper's exact first-trial decomposition and termwise pairing. -/
public theorem lemma_probabilityHalfSuccesses_sum {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp_half : 1 / 2 ≤ p) (hp_le1 : p ≤ 1) :
    p ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ n ≤ 2 * (i : ℕ)),
      (n.choose (i : ℕ) : ℝ) * p ^ (i : ℕ) * (1 - p) ^ (n - (i : ℕ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hp_nn : 0 ≤ p := by linarith
  have hq_nn : 0 ≤ 1 - p := by linarith
  have hp_ge_q : 1 - p ≤ p := by linarith
  let bterm : ℕ → ℝ := fun j ↦ (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)
  have hsum_one : ∑ j ∈ Finset.range (k + 1), bterm j = 1 := by
    have hbin := add_pow p (1 - p) k
    have h1 : (p + (1 - p)) ^ k = 1 := by ring_nf
    rw [h1] at hbin
    rw [hbin]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [bterm]; ring
  let A : Finset ℕ := (Finset.range (k + 1)).filter (fun j ↦ k + 1 ≤ 2 * (j + 1))
  let B : Finset ℕ := (Finset.range (k + 1)).filter (fun j ↦ k + 1 ≤ 2 * j)
  let Ac : Finset ℕ := (Finset.range (k + 1)).filter (fun j ↦ ¬ k + 1 ≤ 2 * (j + 1))
  have hA_Ac : ∑ j ∈ A, bterm j + ∑ j ∈ Ac, bterm j = 1 := by
    rw [← hsum_one]
    exact Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) _ bterm
  -- Step (1)-(2): Split the first trial using Pascal's identity `C(k+1, i) = C(k, i) + C(k, i-1)`.
  let S : Finset ℕ := (Finset.range (k + 2)).filter (fun i ↦ k + 1 ≤ 2 * i)
  have hfin_eq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ k + 1 ≤ 2 * (i : ℕ)),
        ((k + 1).choose (i : ℕ) : ℝ) * p ^ (i : ℕ) * (1 - p) ^ (k + 1 - (i : ℕ)) =
      ∑ i ∈ S, ((k + 1).choose i : ℝ) * p ^ i * (1 - p) ^ (k + 1 - i) := by
    refine Finset.sum_nbij (fun i : Fin (k + 2) ↦ (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro i hi
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨⟨i, hi.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩), rfl⟩
    · intro _ _; rfl
  have hstep2 : ∑ i ∈ S, ((k + 1).choose i : ℝ) * p ^ i * (1 - p) ^ (k + 1 - i) =
      p * ∑ j ∈ A, bterm j + (1 - p) * ∑ j ∈ B, bterm j := by
    have hsplit_i : ∀ i ∈ S,
        ((k + 1).choose i : ℝ) * p ^ i * (1 - p) ^ (k + 1 - i) =
          p * bterm (i - 1) + (if i ≤ k then (1 - p) * bterm i else 0) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range] at hi
      have hi_pos : 1 ≤ i := by omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj_le : j ≤ k := by omega
      have hsub1 : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      rw [hsub1]
      by_cases hjk : j + 1 ≤ k
      · simp only [hjk, ↓reduceIte, Nat.choose_succ_succ k j]
        have he1 : k + 1 - (j + 1) = k - j := by omega
        have he2 : k - j = (k - (j + 1)) + 1 := by omega
        rw [he1]
        dsimp only [bterm]
        push_cast
        have hp1 : p ^ (j + 1) = p * p ^ j := pow_succ' p j
        have hq1 : (1 - p) ^ (k - j) = (1 - p) * (1 - p) ^ (k - (j + 1)) := by
          rw [he2, pow_succ']
        have hL : ((k.choose j : ℝ) + (k.choose (j + 1) : ℝ)) * p ^ (j + 1) * (1 - p) ^ (k - j) =
            (k.choose j : ℝ) * (p * p ^ j) * (1 - p) ^ (k - j) +
            (k.choose (j + 1) : ℝ) * p ^ (j + 1) * ((1 - p) * (1 - p) ^ (k - (j + 1))) := by
          rw [← hp1, ← hq1]; ring
        rw [hL]; ring
      · have hjeq : j = k := by omega
        subst hjeq
        simp only [hjk, ↓reduceIte]
        simp [bterm, Nat.choose_self, pow_succ']
    rw [Finset.sum_congr rfl hsplit_i, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_nbij (fun i ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi
        simp only [A, Finset.mem_filter, Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        dsimp only at h
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨j + 1, ?_, by dsimp only; omega⟩
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        omega
      · intro _ _; rfl
    · rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      congr 1
      ext i
      simp only [S, B, Finset.mem_filter, Finset.mem_range]
      omega
  -- Steps (3)-(6): Reindex `B` by `t = k - j` and compare summands term-by-term.
  let B' : Finset ℕ := (Finset.range (k + 1)).filter (fun t ↦ 2 * t + 1 ≤ k)
  have hB_reindex : (1 - p) * ∑ j ∈ B, bterm j =
      ∑ t ∈ B', (k.choose t : ℝ) * p ^ (k - t) * (1 - p) ^ (t + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun j ↦ k - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [B, Finset.mem_filter, Finset.mem_range] at hj
      simp only [B', Finset.mem_filter, Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      dsimp only at h
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro t ht
      simp only [B', Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨k - t, ?_, by dsimp only; omega⟩
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [B, Finset.mem_filter, Finset.mem_range] at hj
      have hjle : j ≤ k := by omega
      have hkj : k - (k - j) = j := by omega
      dsimp only [bterm]
      rw [Nat.choose_symm hjle, hkj, pow_succ' (1 - p) (k - j)]
      ring
  have hAc_sub : Ac ⊆ B' := by
    intro t ht
    simp only [Ac, Finset.mem_filter, Finset.mem_range] at ht
    simp only [B', Finset.mem_filter, Finset.mem_range]; omega
  have hterm_le : ∀ t ∈ Ac,
      p * bterm t ≤ (k.choose t : ℝ) * p ^ (k - t) * (1 - p) ^ (t + 1) := by
    intro t ht
    simp only [Ac, Finset.mem_filter, Finset.mem_range] at ht
    have h2t : 2 * t + 2 ≤ k := by omega
    have hexp : k - t = (t + 1) + (k - 2 * t - 1) := by omega
    have hpow_le : (1 - p) ^ (k - 2 * t - 1) ≤ p ^ (k - 2 * t - 1) :=
      pow_le_pow_left₀ hq_nn hp_ge_q _
    dsimp only [bterm]
    have hL : p * ((k.choose t : ℝ) * p ^ t * (1 - p) ^ (k - t)) =
        (k.choose t : ℝ) * (p * (1 - p)) ^ (t + 1) * (1 - p) ^ (k - 2 * t - 1) := by
      rw [hexp, pow_add, mul_pow, pow_succ' p t]; ring
    have hR : (k.choose t : ℝ) * p ^ (k - t) * (1 - p) ^ (t + 1) =
        (k.choose t : ℝ) * (p * (1 - p)) ^ (t + 1) * p ^ (k - 2 * t - 1) := by
      rw [hexp, pow_add, mul_pow]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hdiff_ge : p * ∑ j ∈ Ac, bterm j ≤ (1 - p) * ∑ j ∈ B, bterm j := by
    rw [hB_reindex, Finset.mul_sum]
    calc ∑ t ∈ Ac, p * bterm t
        ≤ ∑ t ∈ Ac, (k.choose t : ℝ) * p ^ (k - t) * (1 - p) ^ (t + 1) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ t ∈ B', (k.choose t : ℝ) * p ^ (k - t) * (1 - p) ^ (t + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hAc_sub fun _ _ _ ↦ by positivity
  rw [hfin_eq, hstep2]
  nlinarith

/-- **Lemma `lem:probabilityHalfSuccesses`** (`ProbabilityTheory.binomial` form,
`main.tex:679-685`): for `X ~ ProbabilityTheory.binomial n p` with `n ≥ 1` and `p ≥ 1 / 2`,
`P(X ≥ n / 2) ≥ p`. -/
public theorem lemma_probabilityHalfSuccesses {n : ℕ} (hn : 1 ≤ n)
    (p : Set.Icc (0 : ℝ) 1) (hp_half : (1 / 2 : ℝ) ≤ (p : ℝ)) :
    ENNReal.ofReal (p : ℝ) ≤
      ProbabilityTheory.binomial n p {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)} := by
  have hpR_le1 : (p : ℝ) ≤ 1 := p.2.2
  have hsum := lemma_probabilityHalfSuccesses_sum hn hp_half hpR_le1
  let T : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ n ≤ 2 * k
  have hsub : (⋃ k ∈ T, ({k} : Set ℕ)) ⊆ {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)} := by
    intro k hk
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, T, Finset.mem_filter,
      Finset.mem_range] at hk
    obtain ⟨k', ⟨_, hle⟩, hk'⟩ := hk
    subst hk'
    have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hle
    change (n : ℝ) / 2 ≤ (k : ℝ)
    linarith
  have hdisj : Set.PairwiseDisjoint (T : Set ℕ) (fun k : ℕ ↦ ({k} : Set ℕ)) := fun a _ b _ hne ↦
    Set.disjoint_singleton.mpr hne
  have hfin_eq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ n ≤ 2 * (i : ℕ)),
        (n.choose (i : ℕ) : ℝ) * (p : ℝ) ^ (i : ℕ) * (1 - (p : ℝ)) ^ (n - (i : ℕ)) =
      ∑ k ∈ T, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
    refine Finset.sum_nbij (fun i : Fin (n + 1) ↦ (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨⟨k, hk.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩), rfl⟩
    · intro _ _; rfl
  rw [hfin_eq] at hsum
  calc ENNReal.ofReal (p : ℝ)
      ≤ ENNReal.ofReal (∑ k ∈ T, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) :=
        ENNReal.ofReal_le_ofReal hsum
    _ = ∑ k ∈ T, ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by
          have : 0 ≤ (p : ℝ) := p.2.1
          have : 0 ≤ 1 - (p : ℝ) := by linarith
          positivity
    _ = ∑ k ∈ T, ProbabilityTheory.binomial n p {k} :=
        Finset.sum_congr rfl fun k _ ↦ (ProbabilityTheory.binomial_singleton n k p).symm
    _ = ProbabilityTheory.binomial n p (⋃ k ∈ T, ({k} : Set ℕ)) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _).symm
    _ ≤ ProbabilityTheory.binomial n p {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)} := measure_mono hsub

/-! ### Convexity of `f(x) = (log (2x / c))^{-(d - 1)}` (`main.tex:768-776`) -/

/-- The function `f(x) = (Real.log (2 * x / c))⁻¹ ^ (k + 1)` is convex on `(c / 2, ∞)` for every
`c > 0` and `k : ℕ` (`main.tex:775`). -/
public theorem convexOn_inv_log_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ConvexOn ℝ (Set.Ioi (c / 2)) (fun x ↦ (Real.log (2 * x / c))⁻¹ ^ (k + 1)) := by
  let f : ℝ → ℝ := fun x ↦ (Real.log (2 * x / c))⁻¹ ^ (k + 1)
  have hderiv : ∀ x ∈ Set.Ioi (c / 2),
      HasDerivAt f (-(((k + 1 : ℕ) : ℝ) / (x * (Real.log (2 * x / c)) ^ (k + 2)))) x := by
    intro x hx
    have hx_gt : c / 2 < x := hx
    have hx_pos : 0 < x := by linarith
    have harg_gt1 : 1 < 2 * x / c := by rw [one_lt_div hc]; linarith
    have harg_ne0 : 2 * x / c ≠ 0 := by linarith
    have hlog_pos : 0 < Real.log (2 * x / c) := Real.log_pos harg_gt1
    have hlog_ne0 : Real.log (2 * x / c) ≠ 0 := ne_of_gt hlog_pos
    have hlin : HasDerivAt (fun t ↦ 2 * t / c) (2 / c) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (2 / c) * t) ((2 / c) * 1) x :=
        (hasDerivAt_id x).const_mul (2 / c)
      have hfun : (fun t : ℝ ↦ (2 / c) * t) = fun t ↦ 2 * t / c := by ext t; ring
      rw [hfun, mul_one] at h1
      exact h1
    have hlog := hlin.log harg_ne0
    have hinv := hlog.inv hlog_ne0
    have hpow := hinv.pow (k + 1)
    convert hpow using 1
    have hx_ne0 : x ≠ 0 := ne_of_gt hx_pos
    have hc_ne0 : c ≠ 0 := ne_of_gt hc
    have hpow2 : Real.log (2 * x / c) ^ (k + 2) = Real.log (2 * x / c) ^ k *
        Real.log (2 * x / c) ^ 2 := by rw [← pow_add]
    dsimp only [Pi.inv_apply]
    rw [Nat.add_sub_cancel, inv_pow, hpow2]
    field_simp
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ioi (c / 2))) := by
    rw [isOpen_Ioi.interior_eq]
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn f (Set.Ioi (c / 2)) := by
    have hdiff' : DifferentiableOn ℝ f (Set.Ioi (c / 2)) := by
      rw [← isOpen_Ioi.interior_eq]; exact hdiff
    exact hdiff'.continuousOn
  have hmono : MonotoneOn (deriv f) (interior (Set.Ioi (c / 2))) := by
    rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hy_pos : 0 < y := by linarith [Set.mem_Ioi.mp hy]
    have harg_x : 1 < 2 * x / c := by rw [one_lt_div hc]; linarith [Set.mem_Ioi.mp hx]
    have harg_y : 1 < 2 * y / c := by rw [one_lt_div hc]; linarith [Set.mem_Ioi.mp hy]
    have hlog_x : 0 < Real.log (2 * x / c) := Real.log_pos harg_x
    have hlog_le : Real.log (2 * x / c) ≤ Real.log (2 * y / c) :=
      Real.log_le_log (by linarith) (div_le_div_of_nonneg_right (by linarith) (le_of_lt hc))
    have hpow_le : (Real.log (2 * x / c)) ^ (k + 2) ≤ (Real.log (2 * y / c)) ^ (k + 2) :=
      pow_le_pow_left₀ (le_of_lt hlog_x) hlog_le (k + 2)
    have hden_le : x * (Real.log (2 * x / c)) ^ (k + 2) ≤ y * (Real.log (2 * y / c)) ^ (k + 2) :=
      mul_le_mul hxy hpow_le (pow_nonneg (le_of_lt hlog_x) _) (le_of_lt hy_pos)
    have hdiv_le : ((k + 1 : ℕ) : ℝ) / (y * (Real.log (2 * y / c)) ^ (k + 2)) ≤
        ((k + 1 : ℕ) : ℝ) / (x * (Real.log (2 * x / c)) ^ (k + 2)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_le
    linarith
  exact MonotoneOn.convexOn_of_deriv (convex_Ioi (c / 2)) hcont hdiff hmono

/-- **Jensen optimality of even generator allocation** (`main.tex:768-776`):
For any nonempty subset `C` of colors with `m_c > c₀ / 2` for all `c ∈ C` and average size
`m_avg = (∑_{c ∈ C} m_c) / |C|`, evenly distributing the generators minimizes
`∑_{c ∈ C} (log (2 m_c / c₀))^{-(k + 1)}`. -/
public theorem lemma_even_generator_split_optimal {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (k : ℕ) (m_c : ι → ℝ) (hm : ∀ c ∈ C, c₀ / 2 < m_c c) :
    (C.card : ℝ) * (Real.log (2 * ((∑ c ∈ C, m_c c) / (C.card : ℝ)) / c₀))⁻¹ ^ (k + 1) ≤
      ∑ c ∈ C, (Real.log (2 * m_c c / c₀))⁻¹ ^ (k + 1) := by
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hconv := convexOn_inv_log_pow hc₀ k
  have hsum_w : ∑ _c ∈ C, ((C.card : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hCpos)]
  have hjensen := hconv.map_sum_le (t := C) (w := fun _ ↦ (C.card : ℝ)⁻¹) (p := m_c)
    (fun _ _ ↦ by positivity) hsum_w (fun c hc ↦ hm c hc)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have havg_eq : (C.card : ℝ)⁻¹ * ∑ c ∈ C, m_c c = (∑ c ∈ C, m_c c) / (C.card : ℝ) := by
    rw [div_eq_inv_mul]
  rw [havg_eq] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hCpos)
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hCpos), one_mul] at hmul
  exact hmul

/-! ### Theorem `lem:lower_bound`: Colored arithmetic lower bound (`main.tex:728-776`) -/

/-- Uniform product probability measure on `φ` color classes of `n_c` independent uniform points
each in `[0, 1]^d` (`n = φ * n_c` total points). -/
@[expose] public noncomputable def randColoredPointsMeasure (d φ n_c : ℕ) :
    Measure (Fin φ → Fin n_c → (Fin d → ℝ)) :=
  Measure.pi (fun _ : Fin φ ↦ randPointsMeasure d n_c)

/-- `randColoredPointsMeasure d φ n_c` is a probability measure. -/
public instance instIsProbabilityMeasureRandColoredPoints (d φ n_c : ℕ) :
    IsProbabilityMeasure (randColoredPointsMeasure d φ n_c) := by
  constructor
  simp [randColoredPointsMeasure]

/-- **Theorem `lem:lower_bound` (universal-over-`Γ` form)** (`main.tex:728-739`):
For any dimension `d ≥ 1` and `ε ∈ (0, 1)`, there exist `n₀ : ℕ` and `R > 0` (depending only on
`d` and `ε`) such that for any `φ ≥ 1`, `n_c ≥ n₀` (`n = φ * n_c` total points with `n / φ = n_c`
points per color), and `m ≥ n`, with probability at least `1 - ε / 2` over a random colored point
set `P`, *every* faithful colored storage scheme `Γ` for `P` of size `≤ m` incurs query cost
`t(P, Γ, Q) ≥ R * φ * (log (n / φ) / log (2m / n))^{d - 1}` with probability at least `1 - ε / 2`
over a random dominance query `Q ∈ [0, 1]^d`. -/
private lemma lemma_lower_bound_universal_lt (d : ℕ) (hd : 1 ≤ d) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (n₀ : ℕ) (R : ℝ), 2 ≤ n₀ ∧ 0 < R ∧
      ∀ (φ n_c m : ℕ), 1 ≤ φ → n₀ ≤ n_c → φ * n_c ≤ m →
        ∃ GoodP : Set (Fin φ → Fin n_c → (Fin d → ℝ)),
          MeasurableSet GoodP ∧
          ENNReal.ofReal (1 - ε / 2) ≤ randColoredPointsMeasure d φ n_c GoodP ∧
          ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
            ∀ P ∈ GoodP,
              ∀ (Γ : ColoredStorageScheme (flattenColoredPoints P) (coloredPointColor φ n_c) S),
                Γ.generators.card ≤ m →
                ENNReal.ofReal (1 - ε / 2) ≤ unitCubeMeasure d
                  {q | R * (φ : ℝ) *
                      (Real.log (n_c : ℝ) /
                        Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) ≤
                    (coloredQueryCost (flattenColoredPoints P)
                      (coloredPointColor φ n_c) Γ q : ℝ)} := by
  let δ : ℝ := ε ^ 2 / 64
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; nlinarith
  have hδ_le_ε32 : δ ≤ ε / 32 := by dsimp only [δ]; nlinarith
  obtain ⟨n₀, r, hn₀, hr, hcore⟩ := chazelle_core_bad_sets_bound d hd δ hδ0 hδ1
  let R : ℝ := r / (2 * (4 : ℝ) ^ (d - 1))
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  refine ⟨n₀, R, hn₀, hR_pos, ?_⟩
  intro φ n_c m hφ hnc hm
  set n := φ * n_c
  set m_cap : ℕ := 4 * (m / φ) + 4
  have hm_cap_ge : n_c ≤ m_cap := by
    have hdiv : n_c ≤ m / φ := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hm)
    dsimp only [m_cap]; omega
  obtain ⟨hitBad, hhitBad_m, hhitBad_meas, hper⟩ := hcore n_c m_cap hnc hm_cap_ge
  -- Define expected number of colors hitting `hitBad` for a given `P`.
  let fHit : (Fin n_c → (Fin d → ℝ)) → ℝ≥0∞ :=
    fun Pc ↦ unitCubeMeasure d (Prod.mk Pc ⁻¹' hitBad)
  have hfHit_m : Measurable fHit := by
    have heq : fHit = fun Pc ↦ ∫⁻ q, hitBad.indicator 1 (Pc, q) ∂(unitCubeMeasure d) := by
      ext Pc
      have hsec : MeasurableSet (Prod.mk Pc ⁻¹' hitBad) :=
        hhitBad_m.preimage (measurable_const.prodMk measurable_id)
      change unitCubeMeasure d (Prod.mk Pc ⁻¹' hitBad) = _
      rw [← lintegral_indicator_one hsec]; rfl
    rw [heq]
    exact Measurable.lintegral_prod_right (measurable_const.indicator hhitBad_m)
  let totalHit : (Fin φ → Fin n_c → (Fin d → ℝ)) → ℝ≥0∞ :=
    fun P ↦ ∑ c : Fin φ, fHit (P c)
  have htotalHit_m : Measurable totalHit :=
    Finset.measurable_sum _ fun c _ ↦ hfHit_m.comp (measurable_pi_apply c)
  have htotalHit_lint :
      ∫⁻ P, totalHit P ∂(randColoredPointsMeasure d φ n_c) ≤
        ENNReal.ofReal ((φ : ℝ) * δ) := by
    dsimp only [totalHit]
    have hswap : (∫⁻ P, ∑ c : Fin φ, fHit (P c) ∂(randColoredPointsMeasure d φ n_c)) =
        ∑ c : Fin φ, ∫⁻ P, fHit (P c) ∂(randColoredPointsMeasure d φ n_c) :=
      lintegral_finsetSum Finset.univ
        (f := fun c (P : Fin φ → Fin n_c → (Fin d → ℝ)) ↦ fHit (P c))
        fun c _ ↦ hfHit_m.comp (measurable_pi_apply c)
    rw [hswap]
    have hper_c : ∀ c : Fin φ,
        ∫⁻ P, fHit (P c) ∂(randColoredPointsMeasure d φ n_c) ≤ ENNReal.ofReal δ := by
      intro c
      have hmp : MeasurePreserving (fun P : Fin φ → Fin n_c → (Fin d → ℝ) ↦ P c)
          (randColoredPointsMeasure d φ n_c) (randPointsMeasure d n_c) :=
        measurePreserving_eval (fun _ : Fin φ ↦ randPointsMeasure d n_c) c
      rw [hmp.lintegral_comp hfHit_m]
      have hprod : ∫⁻ Pc, fHit Pc ∂(randPointsMeasure d n_c) =
          (randPointsMeasure d n_c).prod (unitCubeMeasure d) hitBad :=
        (Measure.prod_apply hhitBad_m).symm
      rw [hprod]
      exact hhitBad_meas
    calc ∑ c : Fin φ, ∫⁻ P, fHit (P c) ∂(randColoredPointsMeasure d φ n_c)
        ≤ ∑ _c : Fin φ, ENNReal.ofReal δ := Finset.sum_le_sum fun c _ ↦ hper_c c
      _ = ENNReal.ofReal ((φ : ℝ) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg φ)]
  let BadP : Set (Fin φ → Fin n_c → (Fin d → ℝ)) :=
    {P | ENNReal.ofReal ((φ : ℝ) * (ε / 32)) ≤ totalHit P}
  have hBadP_m : MeasurableSet BadP := measurableSet_le measurable_const htotalHit_m
  have hBadP_meas : randColoredPointsMeasure d φ n_c BadP ≤ ENNReal.ofReal (ε / 2) := by
    have hmark := mul_meas_ge_le_lintegral (μ := randColoredPointsMeasure d φ n_c)
      htotalHit_m (ENNReal.ofReal ((φ : ℝ) * (ε / 32)))
    have h1 : ENNReal.ofReal ((φ : ℝ) * (ε / 32)) * randColoredPointsMeasure d φ n_c BadP ≤
        ENNReal.ofReal ((φ : ℝ) * (ε / 32)) * ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hEq : (φ : ℝ) * (ε / 32) * (ε / 2) = (φ : ℝ) * δ := by dsimp only [δ]; ring
      rw [hEq]
      exact le_trans hmark htotalHit_lint
    have hne0 : ENNReal.ofReal ((φ : ℝ) * (ε / 32)) ≠ 0 := by
      have hφ_pos : (0 : ℝ) < (φ : ℝ) := Nat.cast_pos.mpr (by omega)
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
    exact (ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top).mp h1
  refine ⟨BadPᶜ, hBadP_m.compl, ?_, ?_⟩
  · rw [prob_compl_eq_one_sub hBadP_m]
    have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (ε / 2) ≤ 1 - randColoredPointsMeasure d φ n_c BadP :=
      tsub_le_tsub_left hBadP_meas 1
    conv_lhs at h1 => rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    exact h1
  · intro S _ hfaith P hPgood Γ hΓcard
    classical
    -- Decompose `Γ` into `φ` single-color storage schemes `Γ_c` with `∑ |Γ_c| ≤ m`.
    let Γc (c : Fin φ) : StorageScheme (P c) S := splitColoredScheme hfaith P Γ c
    have hsum_card : ∑ c : Fin φ, (Γc c).generators.card ≤ m :=
      le_trans (splitColoredScheme_card_le hfaith P Γ) hΓcard
    -- At least `(3 / 4) * φ` colors satisfy `|Γ_c| ≤ m_cap`.
    let Csmall : Finset (Fin φ) := Finset.univ.filter fun c ↦ (Γc c).generators.card ≤ m_cap
    let Cbig : Finset (Fin φ) := Finset.univ.filter fun c ↦ ¬ (Γc c).generators.card ≤ m_cap
    have hCbig_lt : 4 * Cbig.card ≤ φ := by
      have h1 : Cbig.card * (4 * (m / φ) + 4) ≤ ∑ c ∈ Cbig, (Γc c).generators.card := by
        calc Cbig.card * (4 * (m / φ) + 4)
            = ∑ _c ∈ Cbig, (4 * (m / φ) + 4) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ c ∈ Cbig, (Γc c).generators.card := by
              apply Finset.sum_le_sum; intro c hc
              have hgt : m_cap < (Γc c).generators.card :=
                Nat.lt_of_not_le (Finset.mem_filter.mp hc).2
              dsimp only [m_cap] at hgt; omega
      have h2 : ∑ c ∈ Cbig, (Γc c).generators.card ≤ m :=
        le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ Cbig)) hsum_card
      have hdiv_bound : m < φ * (m / φ + 1) := by
        have := Nat.lt_mul_div_succ m (by omega : 0 < φ)
        omega
      have hmul_bound : Cbig.card * (4 * (m / φ + 1)) < φ * (m / φ + 1) := by
        have hEq : 4 * (m / φ) + 4 = 4 * (m / φ + 1) := by ring
        rw [hEq] at h1
        exact lt_of_le_of_lt (le_trans h1 h2) hdiv_bound
      have hstep : 4 * Cbig.card * (m / φ + 1) < φ * (m / φ + 1) := by
        have hEq : 4 * Cbig.card * (m / φ + 1) = Cbig.card * (4 * (m / φ + 1)) := by ring
        omega
      exact le_of_lt ((Nat.mul_lt_mul_right (Nat.succ_pos _)).mp hstep)
    have hCsmall_ge : 4 * Csmall.card ≥ 3 * φ := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin φ)))
        (p := fun c ↦ (Γc c).generators.card ≤ m_cap)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      change Csmall.card + Cbig.card = φ at htot
      omega
    -- Obtain `ovBad c` for every `c ∈ Csmall`.
    have hov_ex : ∀ c ∈ Csmall, ∃ ovBad : Set (Fin d → ℝ),
        MeasurableSet ovBad ∧ unitCubeMeasure d ovBad ≤ ENNReal.ofReal δ ∧
        ∀ q : Fin d → ℝ, (∀ ax, δ / (2 * (d : ℝ)) ≤ q ax ∧ q ax ≤ 1) →
          (P c, q) ∉ hitBad → q ∉ ovBad →
          r * (Real.log (n_c : ℝ) / Real.log (2 * (m_cap : ℝ) / (n_c : ℝ))) ^ (d - 1) ≤
            (queryCost (P c) (Γc c) q : ℝ) := fun c hc ↦
      hper hfaith (P c) (Γc c) (Finset.mem_filter.mp hc).2
    choose ovBad hov_m hov_meas hov_good using hov_ex
    -- Count bad colors `badCnt q = ∑ c ∈ Csmall, (1_{hitBad} + 1_{ovBad})` and apply Markov.
    let badCnt : (Fin d → ℝ) → ℝ≥0∞ := fun q ↦
      ∑ c ∈ Csmall.attach,
        ((Prod.mk (P c.1) ⁻¹' hitBad).indicator 1 q + (ovBad c.1 c.2).indicator 1 q)
    have hbadCnt_m : Measurable badCnt := by
      refine Finset.measurable_sum _ fun c _ ↦ Measurable.add ?_ ?_
      · exact measurable_const.indicator
          (hhitBad_m.preimage (measurable_const.prodMk measurable_id))
      · exact measurable_const.indicator (hov_m c.1 c.2)
    have hbadCnt_lint :
        ∫⁻ q, badCnt q ∂(unitCubeMeasure d) ≤ ENNReal.ofReal ((φ : ℝ) * (ε / 16)) := by
      dsimp only [badCnt]
      have hswap2 :
          (∫⁻ q, ∑ c ∈ Csmall.attach,
              ((Prod.mk (P c.1) ⁻¹' hitBad).indicator 1 q + (ovBad c.1 c.2).indicator 1 q)
              ∂(unitCubeMeasure d)) =
          ∑ c ∈ Csmall.attach, ∫⁻ q,
              ((Prod.mk (P c.1) ⁻¹' hitBad).indicator 1 q + (ovBad c.1 c.2).indicator 1 q)
              ∂(unitCubeMeasure d) :=
        lintegral_finsetSum Csmall.attach
          (f := fun (c : {x // x ∈ Csmall}) q ↦
            (Prod.mk (P c.1) ⁻¹' hitBad).indicator 1 q + (ovBad c.1 c.2).indicator 1 q)
          fun c _ ↦
            (measurable_const.indicator
              (hhitBad_m.preimage (measurable_const.prodMk measurable_id))).add
              (measurable_const.indicator (hov_m c.1 c.2))
      rw [hswap2]
      have hterm : ∀ c : {x // x ∈ Csmall},
          ∫⁻ q, ((Prod.mk (P c.1) ⁻¹' hitBad).indicator 1 q + (ovBad c.1 c.2).indicator 1 q)
            ∂(unitCubeMeasure d) = fHit (P c.1) + unitCubeMeasure d (ovBad c.1 c.2) := by
        intro c
        have hm1 : MeasurableSet (Prod.mk (P c.1) ⁻¹' hitBad) :=
          hhitBad_m.preimage (measurable_const.prodMk measurable_id)
        have hmeas1 :
            Measurable ((Prod.mk (P c.1) ⁻¹' hitBad).indicator (1 : (Fin d → ℝ) → ℝ≥0∞)) :=
          measurable_const.indicator hm1
        rw [lintegral_add_left hmeas1,
          lintegral_indicator_one hm1,
          lintegral_indicator_one (hov_m c.1 c.2)]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum_hit : ∑ c ∈ Csmall.attach, fHit (P c.1) ≤ ENNReal.ofReal ((φ : ℝ) * (ε / 32)) := by
        have h1 : ∑ c ∈ Csmall.attach, fHit (P c.1) = ∑ c ∈ Csmall, fHit (P c) :=
          Finset.sum_attach Csmall (fun c ↦ fHit (P c))
        rw [h1]
        have h2 : ∑ c ∈ Csmall, fHit (P c) ≤ totalHit P :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ Csmall)
        have h3 : totalHit P ≤ ENNReal.ofReal ((φ : ℝ) * (ε / 32)) := by
          have hnot : ¬ ENNReal.ofReal ((φ : ℝ) * (ε / 32)) ≤ totalHit P := hPgood
          exact le_of_lt (lt_of_not_ge hnot)
        exact le_trans h2 h3
      have hsum_ov : ∑ c ∈ Csmall.attach, unitCubeMeasure d (ovBad c.1 c.2) ≤
          ENNReal.ofReal ((φ : ℝ) * (ε / 32)) := by
        calc ∑ c ∈ Csmall.attach, unitCubeMeasure d (ovBad c.1 c.2)
            ≤ ∑ _c ∈ Csmall.attach, ENNReal.ofReal δ :=
              Finset.sum_le_sum fun c _ ↦ hov_meas c.1 c.2
          _ = ENNReal.ofReal ((Csmall.card : ℝ) * δ) := by
              rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal ((φ : ℝ) * (ε / 32)) := by
              apply ENNReal.ofReal_le_ofReal
              have hcard_le : (Csmall.card : ℝ) ≤ (φ : ℝ) := by
                exact_mod_cast (show Csmall.card ≤ φ by
                  have := Finset.card_le_univ Csmall; simpa using this)
              exact mul_le_mul hcard_le hδ_le_ε32 (le_of_lt hδ0) (Nat.cast_nonneg φ)
      calc ∑ c ∈ Csmall.attach, fHit (P c.1) +
            ∑ c ∈ Csmall.attach, unitCubeMeasure d (ovBad c.1 c.2)
          ≤ ENNReal.ofReal ((φ : ℝ) * (ε / 32)) + ENNReal.ofReal ((φ : ℝ) * (ε / 32)) :=
            add_le_add hsum_hit hsum_ov
        _ = ENNReal.ofReal ((φ : ℝ) * (ε / 16)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    let badMany : Set (Fin d → ℝ) := {q | ENNReal.ofReal ((φ : ℝ) / 4) ≤ badCnt q}
    have hbadMany_m : MeasurableSet badMany := measurableSet_le measurable_const hbadCnt_m
    have hbadMany_meas : unitCubeMeasure d badMany ≤ ENNReal.ofReal (ε / 4) := by
      have hmark := mul_meas_ge_le_lintegral (μ := unitCubeMeasure d)
        hbadCnt_m (ENNReal.ofReal ((φ : ℝ) / 4))
      have h1 : ENNReal.ofReal ((φ : ℝ) / 4) * unitCubeMeasure d badMany ≤
          ENNReal.ofReal ((φ : ℝ) / 4) * ENNReal.ofReal (ε / 4) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have hEq : (φ : ℝ) / 4 * (ε / 4) = (φ : ℝ) * (ε / 16) := by ring
        rw [hEq]
        exact le_trans hmark hbadCnt_lint
      have hne0 : ENNReal.ofReal ((φ : ℝ) / 4) ≠ 0 := by
        have hφ_pos : (0 : ℝ) < (φ : ℝ) := Nat.cast_pos.mpr (by omega)
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
      exact (ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top).mp h1
    -- Compare `Real.log (2 * m_cap / n_c)` vs `4 * Real.log (2 * m / n)`.
    have hlog_comp : Real.log (2 * (m_cap : ℝ) / (n_c : ℝ)) ≤
        4 * Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ)) := by
      have hnc_pos : (0 : ℝ) < (n_c : ℝ) := Nat.cast_pos.mpr (by omega)
      have hφ_pos : (0 : ℝ) < (φ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < ((φ * n_c : ℕ) : ℝ) := by push_cast; positivity
      have h2mn_ge2 : (2 : ℝ) ≤ 2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hmR : ((φ * n_c : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have hmcap_le : (m_cap : ℝ) ≤ 8 * ((m : ℝ) / (φ : ℝ)) := by
        have hdiv_le : ((m / φ : ℕ) : ℝ) ≤ (m : ℝ) / (φ : ℝ) := by
          rw [le_div_iff₀ hφ_pos]
          have : (m / φ) * φ ≤ m := Nat.div_mul_le_self m φ
          exact_mod_cast this
        have h2_le : (2 : ℝ) ≤ (m : ℝ) / (φ : ℝ) := by
          rw [le_div_iff₀ hφ_pos]
          have h1 : 2 * φ ≤ φ * n_c := by
            have : 2 ≤ n_c := le_trans hn₀ hnc
            have := Nat.mul_le_mul_left φ this
            linarith
          have : (2 * φ : ℕ) ≤ m := le_trans h1 hm
          have hR : ((2 * φ : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr this
          push_cast at hR; linarith
        have hmcap_cast : (m_cap : ℝ) = 4 * ((m / φ : ℕ) : ℝ) + 4 := by
          dsimp only [m_cap]; push_cast; ring
        linarith
      have harg_le : 2 * (m_cap : ℝ) / (n_c : ℝ) ≤ (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ)) ^ 4 := by
        have h1 : 2 * (m_cap : ℝ) / (n_c : ℝ) ≤ 8 * (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ)) := by
          have h2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmcap_le (by norm_num : (0 : ℝ) ≤ 2))
            (le_of_lt hnc_pos)
          have hEq : 2 * (8 * ((m : ℝ) / (φ : ℝ))) / (n_c : ℝ) =
              8 * (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ)) := by
            rw [Nat.cast_mul]; field_simp
          linarith
        have h8 : (8 : ℝ) ≤ (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ)) ^ 3 := by
          have hpow := pow_le_pow_left₀ (by norm_num) h2mn_ge2 3
          have h23 : (2 : ℝ) ^ 3 = 8 := by norm_num
          linarith
        have h2 : 8 * (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ)) ≤
            (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ)) ^ 4 := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right h8 (by linarith)
        linarith
      have hlog_le := Real.log_le_log (by positivity) harg_le
      rw [Real.log_pow] at hlog_le
      simpa using hlog_le
    -- Combine `coreQᶜ ∪ badMany` and sum lower bounds over the `≥ φ / 2` good colors!
    let coreQ : Set (Fin d → ℝ) := Set.Icc (fun _ ↦ δ / (2 * (d : ℝ))) (fun _ ↦ (1 : ℝ))
    let badQ : Set (Fin d → ℝ) := coreQᶜ ∪ badMany
    have hcore_m : MeasurableSet coreQ := measurableSet_Icc
    have hbadQ_m : MeasurableSet badQ := hcore_m.compl.union hbadMany_m
    have hcore_compl_le : unitCubeMeasure d coreQᶜ ≤ ENNReal.ofReal (δ / 2) := by
      rw [prob_compl_eq_one_sub hcore_m]
      have hη0 : 0 ≤ δ / (2 * (d : ℝ)) := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hη1 : δ / (2 * (d : ℝ)) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        nlinarith
      have hge := unitCubeMeasure_core_ge (d := d) hη0 hη1
      have hEq : (d : ℝ) * (δ / (2 * (d : ℝ))) = δ / 2 := by field_simp
      rw [hEq] at hge
      have h1 : (1 : ℝ≥0∞) - unitCubeMeasure d coreQ ≤ 1 - ENNReal.ofReal (1 - δ / 2) :=
        tsub_le_tsub_left hge 1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)] at h1
      simpa using h1
    have hbadQ_le : unitCubeMeasure d badQ ≤ ENNReal.ofReal (ε / 2) := by
      calc unitCubeMeasure d badQ
          ≤ unitCubeMeasure d coreQᶜ + unitCubeMeasure d badMany := measure_union_le _ _
        _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (ε / 4) :=
            add_le_add hcore_compl_le hbadMany_meas
        _ = ENNReal.ofReal (δ / 2 + ε / 4) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal (by linarith)
    have hsub : badQᶜ ⊆
        {q | R * (φ : ℝ) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) ≤
          (coloredQueryCost (flattenColoredPoints P) (coloredPointColor φ n_c) Γ q : ℝ)} := by
      intro q hq
      simp only [Set.mem_compl_iff, badQ, Set.mem_union, not_or] at hq
      have hcore_q : ∀ ax, δ / (2 * (d : ℝ)) ≤ q ax ∧ q ax ≤ 1 := by
        have hmem : q ∈ coreQ := not_not.mp hq.1
        exact fun ax ↦ ⟨hmem.1 ax, hmem.2 ax⟩
      have hbadCnt_lt : badCnt q < ENNReal.ofReal ((φ : ℝ) / 4) := lt_of_not_ge hq.2
      let Cbad_q : Finset {x // x ∈ Csmall} :=
        Csmall.attach.filter fun c ↦ (P c.1, q) ∈ hitBad ∨ q ∈ ovBad c.1 c.2
      let Cgood_q : Finset {x // x ∈ Csmall} :=
        Csmall.attach.filter fun c ↦ ¬ ((P c.1, q) ∈ hitBad ∨ q ∈ ovBad c.1 c.2)
      have hCbad_card : (Cbad_q.card : ℝ) < (φ : ℝ) / 4 := by
        have h1 : (Cbad_q.card : ℝ≥0∞) ≤ badCnt q := by
          have hsum_card : (Cbad_q.card : ℝ≥0∞) = ∑ _c ∈ Cbad_q, (1 : ℝ≥0∞) := by simp
          rw [hsum_card]
          dsimp only [badCnt]
          refine le_trans ?_
            (Finset.sum_le_sum_of_subset
              (Finset.filter_subset
                (fun c : {x // x ∈ Csmall} ↦ (P c.1, q) ∈ hitBad ∨ q ∈ ovBad c.1 c.2)
                Csmall.attach))
          apply Finset.sum_le_sum
          intro c hc
          rcases (Finset.mem_filter.mp hc).2 with hh | ho
          · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hh)]; exact le_self_add
          · rw [Set.indicator_of_mem ho]; exact le_add_self
        have hlt : (Cbad_q.card : ℝ≥0∞) < ENNReal.ofReal ((φ : ℝ) / 4) :=
          lt_of_le_of_lt h1 hbadCnt_lt
        rw [← ENNReal.ofReal_natCast] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
      have hCgood_ge : (φ : ℝ) / 2 ≤ (Cgood_q.card : ℝ) := by
        have htot := Finset.card_filter_add_card_filter_not (s := Csmall.attach)
          (p := fun c ↦ (P c.1, q) ∈ hitBad ∨ q ∈ ovBad c.1 c.2)
        rw [Finset.card_attach] at htot
        have htotR : (Cbad_q.card : ℝ) + (Cgood_q.card : ℝ) = (Csmall.card : ℝ) := by
          exact_mod_cast htot
        have hsmallR : (3 / 4 : ℝ) * (φ : ℝ) ≤ (Csmall.card : ℝ) := by
          have : (3 * φ : ℝ) ≤ (4 * Csmall.card : ℝ) := by exact_mod_cast hCsmall_ge
          linarith
        linarith
      -- Bound each good color's query cost.
      have hnc_pos : (0 : ℝ) < (n_c : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_nc_nn : 0 ≤ Real.log (n_c : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n_c by omega))
      have hlog_mcap_pos : 0 < Real.log (2 * (m_cap : ℝ) / (n_c : ℝ)) := by
        apply Real.log_pos
        rw [one_lt_div hnc_pos]
        have : (n_c : ℝ) ≤ (m_cap : ℝ) := Nat.cast_le.mpr hm_cap_ge
        linarith
      have hlog_2mn_pos : 0 < Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ)) := by
        apply Real.log_pos
        have hn_pos : (0 : ℝ) < ((φ * n_c : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos hφ (by omega))
        rw [one_lt_div hn_pos]
        have : ((φ * n_c : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have hper_good : ∀ c ∈ Cgood_q,
          (r / (4 : ℝ) ^ (d - 1)) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) ≤
          (queryCost (P c.1) (Γc c.1) q : ℝ) := by
        intro c hc
        have hnot := (Finset.mem_filter.mp hc).2
        push Not at hnot
        have h1 := hov_good c.1 c.2 q hcore_q hnot.1 hnot.2
        have hdiv_ge : (1 / 4) *
              (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ≤
            Real.log (n_c : ℝ) / Real.log (2 * (m_cap : ℝ) / (n_c : ℝ)) := by
          have hEq : (1 / 4) *
                (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) =
              Real.log (n_c : ℝ) / (4 * Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) := by ring
          rw [hEq]
          exact div_le_div_of_nonneg_left hlog_nc_nn hlog_mcap_pos hlog_comp
        have hpow_ge := pow_le_pow_left₀ (by positivity) hdiv_ge (d - 1)
        rw [mul_pow, one_div_pow] at hpow_ge
        have hmul := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hr)
        have hEq2 : r * ((1 / (4 : ℝ) ^ (d - 1)) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1)) =
            (r / (4 : ℝ) ^ (d - 1)) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) := by
          ring
        linarith
      have hcost_ge : (∑ c : Fin φ, (queryCost (P c) (Γc c) q : ℝ)) ≤
          (coloredQueryCost (flattenColoredPoints P) (coloredPointColor φ n_c) Γ q : ℝ) := by
        have := coloredQueryCost_ge_sum_split hfaith P Γ q
        exact_mod_cast this
      have hsum_good_le : ∑ c ∈ Cgood_q, (queryCost (P c.1) (Γc c.1) q : ℝ) ≤
          ∑ c : Fin φ, (queryCost (P c) (Γc c) q : ℝ) := by
        calc ∑ c ∈ Cgood_q, (queryCost (P c.1) (Γc c.1) q : ℝ)
            ≤ ∑ c ∈ Csmall.attach, (queryCost (P c.1) (Γc c.1) q : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ Nat.cast_nonneg _
          _ = ∑ c ∈ Csmall, (queryCost (P c) (Γc c) q : ℝ) :=
              Finset.sum_attach Csmall (fun c ↦ (queryCost (P c) (Γc c) q : ℝ))
          _ ≤ ∑ c : Fin φ, (queryCost (P c) (Γc c) q : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Csmall)
                fun _ _ _ ↦ Nat.cast_nonneg _
      have hsum_lb : (Cgood_q.card : ℝ) * ((r / (4 : ℝ) ^ (d - 1)) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1)) ≤
          ∑ c ∈ Cgood_q, (queryCost (P c.1) (Γc c.1) q : ℝ) := by
        calc (Cgood_q.card : ℝ) * ((r / (4 : ℝ) ^ (d - 1)) *
              (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1))
            = ∑ _c ∈ Cgood_q, ((r / (4 : ℝ) ^ (d - 1)) *
                (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ c ∈ Cgood_q, (queryCost (P c.1) (Γc c.1) q : ℝ) :=
              Finset.sum_le_sum hper_good
      have hfinal_mul : R * (φ : ℝ) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) ≤
          (Cgood_q.card : ℝ) * ((r / (4 : ℝ) ^ (d - 1)) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1)) := by
        have hEq : R * (φ : ℝ) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) =
            ((φ : ℝ) / 2) * ((r / (4 : ℝ) ^ (d - 1)) *
            (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1)) := by
          dsimp only [R]; ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_right hCgood_ge (by positivity)
      exact le_trans hfinal_mul (le_trans hsum_lb (le_trans hsum_good_le hcost_ge))
    calc ENNReal.ofReal (1 - ε / 2)
        = (1 : ℝ≥0∞) - ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      _ ≤ 1 - unitCubeMeasure d badQ := tsub_le_tsub_left hbadQ_le 1
      _ = unitCubeMeasure d badQᶜ := (prob_compl_eq_one_sub hbadQ_m).symm
      _ ≤ unitCubeMeasure d
            {q | R * (φ : ℝ) *
                (Real.log (n_c : ℝ) /
                  Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) ≤
              (coloredQueryCost (flattenColoredPoints P)
                (coloredPointColor φ n_c) Γ q : ℝ)} :=
          measure_mono hsub

/-- **Theorem `lem:lower_bound` (universal-over-`Γ` form)** (`main.tex:728-739`):
For any dimension `d ≥ 1` and `ε > 0`, there exist `n₀ : ℕ` and `R > 0` (depending only on
`d` and `ε`) such that for any `φ ≥ 1`, `n_c ≥ n₀` (`n = φ * n_c` total points with `n / φ = n_c`
points per color), and `m ≥ n`, with probability at least `1 - ε / 2` over a random colored point
set `P`, *every* faithful colored storage scheme `Γ` for `P` of size `≤ m` incurs query cost
`t(P, Γ, Q) ≥ R * φ * (log (n / φ) / log (2m / n))^{d - 1}` with probability at least `1 - ε / 2`
over a random dominance query `Q ∈ [0, 1]^d`. -/
public theorem lemma_lower_bound_universal (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ (n₀ : ℕ) (R : ℝ), 2 ≤ n₀ ∧ 0 < R ∧
      ∀ (φ n_c m : ℕ), 1 ≤ φ → n₀ ≤ n_c → φ * n_c ≤ m →
        ∃ GoodP : Set (Fin φ → Fin n_c → (Fin d → ℝ)),
          MeasurableSet GoodP ∧
          ENNReal.ofReal (1 - ε / 2) ≤ randColoredPointsMeasure d φ n_c GoodP ∧
          ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
            ∀ P ∈ GoodP,
              ∀ (Γ : ColoredStorageScheme (flattenColoredPoints P) (coloredPointColor φ n_c) S),
                Γ.generators.card ≤ m →
                ENNReal.ofReal (1 - ε / 2) ≤ unitCubeMeasure d
                  {q | R * (φ : ℝ) *
                      (Real.log (n_c : ℝ) /
                        Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) ≤
                    (coloredQueryCost (flattenColoredPoints P)
                      (coloredPointColor φ n_c) Γ q : ℝ)} := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right ε (1 / 2)) (by norm_num)
  obtain ⟨n₀, R, hn₀, hR, huniv⟩ := lemma_lower_bound_universal_lt d hd ε' hε'0 hε'1
  have hle : ENNReal.ofReal (1 - ε / 2) ≤ ENNReal.ofReal (1 - ε' / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε (1 / 2)])
  refine ⟨n₀, R, hn₀, hR, fun φ n_c m hφ hnc hm ↦ ?_⟩
  obtain ⟨GoodP, hGm, hGmeas, hper⟩ := huniv φ n_c m hφ hnc hm
  exact ⟨GoodP, hGm, le_trans hle hGmeas, fun hfaith P hP Γ hcard ↦
    le_trans hle (hper hfaith P hP Γ hcard)⟩

/-- **Theorem `lem:lower_bound` (joint `(P, Q)` probability form)** (`main.tex:728-739`):
For any dimension `d ≥ 1`, `ε > 0`, faithful semigroup `S`, `φ ≥ 1` colors with
`n_c = n / φ ≥ n₀` random points per color in `[0, 1]^d`, and any family of colored storage schemes
`Γ P` of size `≤ m` (`m ≥ n = φ * n_c`), the lower bound
`t(P, Γ P, Q) ≥ R * φ * (log (n / φ) / log (2m / n))^{d - 1}` holds with joint probability at least
`1 - ε` over `(P, Q)` (without any measurability assumption on `Γ`). -/
public theorem lemma_lower_bound (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ (n₀ : ℕ) (R : ℝ), 2 ≤ n₀ ∧ 0 < R ∧
      ∀ (φ n_c m : ℕ), 1 ≤ φ → n₀ ≤ n_c → φ * n_c ≤ m →
        ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
          ∀ (Γ : (P : Fin φ → Fin n_c → (Fin d → ℝ)) →
              ColoredStorageScheme (flattenColoredPoints P) (coloredPointColor φ n_c) S),
            (∀ P, (Γ P).generators.card ≤ m) →
            let E := {pq : (Fin φ → Fin n_c → (Fin d → ℝ)) × (Fin d → ℝ) |
              R * (φ : ℝ) *
                (Real.log (n_c : ℝ) / Real.log (2 * (m : ℝ) / ((φ * n_c : ℕ) : ℝ))) ^ (d - 1) ≤
              (coloredQueryCost (flattenColoredPoints pq.1) (coloredPointColor φ n_c)
                (Γ pq.1) pq.2 : ℝ)}
            ENNReal.ofReal (1 - ε) ≤
              (randColoredPointsMeasure d φ n_c).prod (unitCubeMeasure d) E := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  obtain ⟨n₀, R, hn₀, hR, huniv⟩ := lemma_lower_bound_universal d hd ε' hε'0
  refine ⟨n₀, R, hn₀, hR, ?_⟩
  intro φ n_c m hφ hnc hm S _ hfaith Γ hΓcard E
  obtain ⟨GoodP, hGoodP_m, hGoodP_meas, hper⟩ := huniv φ n_c m hφ hnc hm
  let μP := randColoredPointsMeasure d φ n_c
  let A := toMeasurable (μP.prod (unitCubeMeasure d)) E
  have hA_m : MeasurableSet A := measurableSet_toMeasurable _ E
  have hEA : E ⊆ A := subset_toMeasurable _ E
  have hμA : μP.prod (unitCubeMeasure d) A = μP.prod (unitCubeMeasure d) E := measure_toMeasurable E
  rw [← hμA, Measure.prod_apply hA_m]
  calc ENNReal.ofReal (1 - ε)
      ≤ ENNReal.ofReal (1 - ε') :=
        ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε (1 / 2)])
    _ ≤ ENNReal.ofReal ((1 - ε' / 2) * (1 - ε' / 2)) := by
        apply ENNReal.ofReal_le_ofReal; nlinarith
    _ = ENNReal.ofReal (1 - ε' / 2) * ENNReal.ofReal (1 - ε' / 2) :=
        ENNReal.ofReal_mul (by linarith)
    _ ≤ μP GoodP * ENNReal.ofReal (1 - ε' / 2) :=
        mul_le_mul_of_nonneg_right hGoodP_meas zero_le
    _ = ∫⁻ P, GoodP.indicator (fun _ ↦ ENNReal.ofReal (1 - ε' / 2)) P ∂μP := by
        rw [lintegral_indicator_const hGoodP_m, mul_comm]
    _ ≤ ∫⁻ P, unitCubeMeasure d (Prod.mk P ⁻¹' E) ∂μP := by
        apply lintegral_mono
        intro P
        by_cases hP : P ∈ GoodP
        · rw [Set.indicator_of_mem hP]
          exact hper hfaith P hP (Γ P) (hΓcard P)
        · rw [Set.indicator_of_notMem hP]
          exact zero_le
    _ ≤ ∫⁻ P, unitCubeMeasure d (Prod.mk P ⁻¹' A) ∂μP :=
        lintegral_mono fun P ↦ measure_mono (Set.preimage_mono hEA)

end Papers.arxiv_2603_11898
