module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Lu, Kenneth R. Brown, "Building codes
   with transversal CCZ using projective geometry and SAT solvers", arXiv:2610.09341 (v2),
   https://arxiv.org/abs/2610.09341. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09341.BooleanReedMuller
public import Papers.arxiv_2610_09341.SubspaceComplement
public import Papers.arxiv_2610_09341.CodeOperations

/-!
# Reduction to Projective Stabilizer Supports and Minimum `X`-Distance Bound

Formalizes Appendix D.1 (`\label{app:exp-projred}`, `\label{lem:exp-projred}`) and logical
`GL(3, 2)` row invariance with the `16 ≤ d_X` minimum logical `X`-weight theorem for Lu and Brown
(`arXiv:2610.09341v2`), using standard Lean axioms:

1. **Reduction to projective `C₂`** (`\label{lem:exp-projred}`, `\label{eq:exp-proj-defect}`,
   `\label{eq:exp-proj-rank}`, `\label{eq:exp-proj-decomp}`): single-step deletion of a zero
   stabilizer column or a pair of equal stabilizer columns preserves `SatisfiesCH`, `k = 3`,
   `d_Z ≥ 3`, and equal outer/inner rank drops; iterating produces a projective coordinate
   restriction without increasing `xStabRank` or decreasing `zDist` (and bounding its `xDist`
   above by the original `xDist`).
2. **`GL(3, 2)` logical row operations and `16 ≤ d_X`**: left multiplication of `K` by any
   invertible `3 × 3` binary matrix preserves `NestedCSSCode.ofStacked K S` and `SatisfiesCH K S`,
   allowing any nontrivial `X`-logical codeword `w` to be realized as row `0` of an equivalent CH
   logical generator matrix; Reed–Muller evaluation and duality on `supp(w)` then force
   `16 ≤ hammingNorm w` and hence `16 ≤ d_X`.

## Main declarations

* `Papers.«arxiv-2610.09341».not_isProjective_generatedBy_iff`,
  `Papers.«arxiv-2610.09341».punctureCols_zero_col_properties`,
  `Papers.«arxiv-2610.09341».supportedSubcode_c₁_eq_c₂_of_col_eq`,
  `Papers.«arxiv-2610.09341».rank_drop_punctureCols_pair_eq`,
  `Papers.«arxiv-2610.09341».punctureCols_equal_cols_properties`,
  `Papers.«arxiv-2610.09341».exists_projective_puncture`,
  `Papers.«arxiv-2610.09341».exists_projective_puncture_of_three_le_zDist`.
* `Papers.«arxiv-2610.09341».ofStacked_mul_left_eq_of_isUnit`,
  `Papers.«arxiv-2610.09341».SatisfiesCH.mul_left_of_isUnit`,
  `Papers.«arxiv-2610.09341».exists_satisfiesCH_row_zero_eq_of_mem_xLogicals`,
  `Papers.«arxiv-2610.09341».sixteen_le_hammingNorm_of_mem_xLogicals`,
  `Papers.«arxiv-2610.09341».sixteen_le_xDist_of_satisfiesCH`,
  `Papers.«arxiv-2610.09341».sixteen_le_xDist_of_satisfiesCH_of_three_le_zDist`,
  `Papers.«arxiv-2610.09341».sixteen_le_enatXDist_of_satisfiesCH`.

## Source correspondence

* `arXiv:2610.09341v2`:
  * Appendix D.1 (`sections/expedited_appendix_artifacts.tex`): Lemma D.1
    (`\label{lem:exp-projred}`, `\label{eq:exp-proj-defect}`, `\label{eq:exp-proj-rank}`,
    `\label{eq:exp-proj-decomp}`).
-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. Reduction to projective stabilizer supports (`\label{lem:exp-projred}`) -/

private lemma zmod2_mul_self_pi {ι : Type*} (v : ι → ZMod 2) : v * v = v := by
  ext j
  exact (by decide : ∀ x : ZMod 2, x * x = x) (v j)

private lemma zmod2_add_self_pi {ι : Type*} (v : ι → ZMod 2) : v + v = 0 := by
  ext j
  exact (by decide : ∀ x : ZMod 2, x + x = 0) (v j)

private lemma even_hammingNorm_iff_zmod2 {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    Even (hammingNorm v) ↔ (hammingNorm v : ZMod 2) = 0 :=
  ZMod.natCast_eq_zero_iff_even.symm

private lemma odd_hammingNorm_iff_zmod2 {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    Odd (hammingNorm v) ↔ (hammingNorm v : ZMod 2) = 1 := by
  rw [← Nat.not_even_iff_odd, even_hammingNorm_iff_zmod2]
  exact (by decide : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1) (hammingNorm v : ZMod 2)

/-- Non-projectivity of `S.generatedBy` is equivalent to having either a zero column of `S` or two
distinct equal columns of `S` (`\label{lem:exp-projred}`). -/
theorem not_isProjective_generatedBy_iff {σ ι : Type*} [Fintype σ] {S : Matrix σ ι (ZMod 2)} :
    ¬ S.generatedBy.IsProjective ↔
      (∃ j : ι, S.col j = 0) ∨ (∃ j j' : ι, j ≠ j' ∧ S.col j = S.col j') := by
  rw [isProjective_generatedBy_iff, Function.Injective]
  push Not
  constructor
  · intro h
    by_cases hz : ∃ j, S.col j = 0
    · exact Or.inl hz
    · push Not at hz
      obtain ⟨j, j', heq, hne⟩ := h hz
      exact Or.inr ⟨j, j', hne, heq⟩
  · rintro (⟨j, hj⟩ | ⟨j, j', hne, heq⟩) hz
    · exact absurd hj (hz j)
    · exact ⟨j, j', heq, hne⟩

private lemma hammingNorm_comp_le_of_injective {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {f : ι' → ι} (hf : Function.Injective f) (w : ι → ZMod 2) :
    hammingNorm (fun j' : ι' ↦ w (f j')) ≤ hammingNorm w := by
  classical
  simp only [hammingNorm]
  refine le_trans (le_of_eq (Finset.card_image_of_injective _ hf).symm) (Finset.card_le_card ?_)
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j', hj', rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2⟩

private lemma c₂_lt_c₁_of_satisfiesCH {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S) :
    (NestedCSSCode.ofStacked K S).c₂ < (NestedCSSCode.ofStacked K S).c₁ := by
  rw [NestedCSSCode.c₂_lt_c₁_iff_pos_logicalDim, hCH.logicalDim_eq_three]
  decide

/-- Single-step zero-column deletion (`\label{lem:exp-projred}`): under `SatisfiesCH K S` and
`IsMultiplicityFree K S`, a zero column `S.col j = 0` forces `K.col j = 0`, and puncturing `{j}`
preserves `SatisfiesCH`, `logicalDim = 3`, exact `xStabRank`, `zDist ≥` original `zDist` (hence
`≥ 3`), and exact Hamming weight of every codeword in `c₁`. -/
theorem punctureCols_zero_col_properties {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S)
    (hmf : IsMultiplicityFree K S) {j : ι} [Fintype ↑({j} : Set ι)ᶜ] (hj : S.col j = 0) :
    K.col j = 0 ∧
      SatisfiesCH (punctureCols K {j}) (punctureCols S {j}) ∧
      (NestedCSSCode.ofStacked (punctureCols K {j}) (punctureCols S {j})).logicalDim = 3 ∧
      (NestedCSSCode.ofStacked (punctureCols K {j}) (punctureCols S {j})).xStabRank =
        (NestedCSSCode.ofStacked K S).xStabRank ∧
      (NestedCSSCode.ofStacked K S).zDist ≤
        (NestedCSSCode.ofStacked (punctureCols K {j}) (punctureCols S {j})).zDist ∧
      3 ≤ (NestedCSSCode.ofStacked (punctureCols K {j}) (punctureCols S {j})).zDist ∧
      (∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
        hammingNorm (x ᵥ* punctureCols K {j} + y ᵥ* punctureCols S {j}) =
          hammingNorm (x ᵥ* K + y ᵥ* S)) := by
  have hKj : K.col j = 0 := (isMultiplicityFree_iff.mp hmf).1 j hj
  have hcol : (Matrix.fromRows K S).col j = 0 := by
    ext r; cases r with
    | inl i => exact congrFun hKj i
    | inr l => exact congrFun hj l
  have hCH' : SatisfiesCH (punctureCols K {j}) (punctureCols S {j}) :=
    (satisfiesCH_punctureCols_singleton_iff hcol).mpr hCH
  have hk' : (NestedCSSCode.ofStacked (punctureCols K {j}) (punctureCols S {j})).logicalDim = 3 :=
    hCH'.logicalDim_eq_three
  have hsupp_bot : supportedSubcode S.generatedBy {j} = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [mem_supportedSubcode_iff] at hc
    obtain ⟨⟨y, rfl⟩, hsupp⟩ := Matrix.mem_generatedBy_iff.mp hc.1, hc.2
    rw [Submodule.mem_bot]
    ext i
    by_cases hij : i = j
    · subst hij
      change y ⬝ᵥ S.col i = 0
      rw [hj, dotProduct_zero]
    · by_contra hne
      exact hij (Set.mem_singleton_iff.mp (hsupp hne))
  have hrank : (NestedCSSCode.ofStacked (punctureCols K {j}) (punctureCols S {j})).xStabRank =
      (NestedCSSCode.ofStacked K S).xStabRank := by
    rw [NestedCSSCode.xStabRank_def, NestedCSSCode.xStabRank_def, NestedCSSCode.ofStacked_c₂,
      NestedCSSCode.ofStacked_c₂, generatedBy_punctureCols]
    have hadd := TauCeti.finrank_shorten_add_finrank_puncture_compl S.generatedBy ({j} : Set ι)
    have hsh := TauCeti.finrank_shorten_eq S.generatedBy ({j} : Set ι)
    rw [← supportedSubcode_def, hsupp_bot, finrank_bot] at hsh
    omega
  have hlt := c₂_lt_c₁_of_satisfiesCH hCH
  have hlt' := c₂_lt_c₁_of_satisfiesCH hCH'
  have hzle : (NestedCSSCode.ofStacked K S).zDist ≤
      (NestedCSSCode.ofStacked (punctureCols K {j}) (punctureCols S {j})).zDist :=
    zDist_le_punctureCols hlt'
  have hz3 : 3 ≤ (NestedCSSCode.ofStacked K S).zDist :=
    (isMultiplicityFree_iff_three_le_zDist hlt).mp hmf
  refine ⟨hKj, hCH', hk', hrank, hzle, le_trans hz3 hzle, fun x y ↦ ?_⟩
  classical
  set w : ι → ZMod 2 := x ᵥ* K + y ᵥ* S
  have hwj : w j = 0 := by
    change x ⬝ᵥ K.col j + y ⬝ᵥ S.col j = 0
    rw [hKj, hj, dotProduct_zero, dotProduct_zero, add_zero]
  have hw_eq : x ᵥ* punctureCols K {j} + y ᵥ* punctureCols S {j} =
      fun k : ↑({j} : Set ι)ᶜ ↦ w k.1 := by
    ext k; simp [w, punctureCols_def, Matrix.vecMul, dotProduct]
  rw [hw_eq, hammingNorm, hammingNorm]
  refine Finset.card_bij (fun (k : ↑({j} : Set ι)ᶜ) _ ↦ k.1)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_)
  have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hij : i ∉ ({j} : Set ι) := fun h ↦ hwi (Set.mem_singleton_iff.mp h ▸ hwj)
  exact ⟨⟨i, hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩, rfl⟩

/-- Equal-column support subcode identity (`\label{eq:exp-proj-decomp}`): when distinct columns
`j ≠ j'` of `S` agree under `SatisfiesCH K S` and `IsMultiplicityFree K S`, every codeword of `c₁`
supported inside `{j, j'}` already belongs to `c₂`. -/
theorem supportedSubcode_c₁_eq_c₂_of_col_eq {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S)
    (hmf : IsMultiplicityFree K S) {j j' : ι} (hne : j ≠ j') (hSjj' : S.col j = S.col j') :
    supportedSubcode (NestedCSSCode.ofStacked K S).c₁ {j, j'} =
      supportedSubcode (NestedCSSCode.ofStacked K S).c₂ {j, j'} := by
  have hKjj' : K.col j = K.col j' := by
    by_cases hSj : S.col j = 0
    · rw [(isMultiplicityFree_iff.mp hmf).1 j hSj,
        (isMultiplicityFree_iff.mp hmf).1 j' (hSjj'.symm.trans hSj)]
    · exact (isMultiplicityFree_iff.mp hmf).2 j j' hSj hSjj'
  apply le_antisymm
  · intro w hw
    rw [mem_supportedSubcode_iff] at hw ⊢
    obtain ⟨hw_c₁, hsupp⟩ := hw
    refine ⟨?_, hsupp⟩
    obtain ⟨x, y, hxy⟩ := NestedCSSCode.mem_ofStacked_c₁_iff.mp hw_c₁
    have hw_sym : w = x ᵥ* K + y ᵥ* S := hxy.symm
    have hw_jj' : w j = w j' := by
      rw [hw_sym]
      change x ⬝ᵥ K.col j + y ⬝ᵥ S.col j = x ⬝ᵥ K.col j' + y ⬝ᵥ S.col j'
      rw [hKjj', hSjj']
    have hoverlap_zero : ∀ i' i'' : Fin 3,
        (hammingNorm (w * K.row i' * K.row i'') : ZMod 2) = 0 := by
      classical
      intro i' i''
      set u := w * K.row i' * K.row i''
      rw [← TauCeti.dotProduct_one_eq_hammingNorm]
      change ∑ a : ι, u a * 1 = 0
      simp only [mul_one]
      have hu_out : ∀ a : ι, a ≠ j → a ≠ j' → u a = 0 := by
        intro a haj haj'
        have hwa : w a = 0 := by
          by_contra hwa
          rcases hsupp hwa with rfl | rfl
          · exact haj rfl
          · exact haj' rfl
        simp [u, hwa]
      have hujj' : u j = u j' := by
        have h1 : K.row i' j = K.row i' j' := congrFun hKjj' i'
        have h2 : K.row i'' j = K.row i'' j' := congrFun hKjj' i''
        change w j * K.row i' j * K.row i'' j = w j' * K.row i' j' * K.row i'' j'
        rw [hw_jj', h1, h2]
      have hsub : (Finset.univ : Finset ι).sum u = ({j, j'} : Finset ι).sum u :=
        (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          exact hu_out a ha.1 ha.2).symm
      have hsum2 : (Finset.univ : Finset ι).sum u = 0 := by
        rw [show (Finset.univ : Finset ι).sum u = u j + u j' from hsub.trans (Finset.sum_pair hne),
          hujj']
        exact (by decide : ∀ b : ZMod 2, b + b = 0) (u j')
      exact hsum2
    have hx0 : x = 0 := funext fun i ↦ by
      fin_cases i
      · change x 0 = 0
        rw [← hCH.cast_hammingNorm_mul_eq hw_sym (i := 0) (i' := 1) (i'' := 2)
          (by decide) (by decide) (by decide)]
        exact hoverlap_zero 1 2
      · change x 1 = 0
        rw [← hCH.cast_hammingNorm_mul_eq hw_sym (i := 1) (i' := 0) (i'' := 2)
          (by decide) (by decide) (by decide)]
        exact hoverlap_zero 0 2
      · change x 2 = 0
        rw [← hCH.cast_hammingNorm_mul_eq hw_sym (i := 2) (i' := 0) (i'' := 1)
          (by decide) (by decide) (by decide)]
        exact hoverlap_zero 0 1
    rw [hx0, zero_vecMul, zero_add] at hw_sym
    exact NestedCSSCode.mem_ofStacked_c₂_iff.mpr ⟨y, hw_sym.symm⟩
  · intro w hw
    rw [mem_supportedSubcode_iff] at hw ⊢
    exact ⟨(NestedCSSCode.ofStacked K S).c₂_le_c₁ hw.1, hw.2⟩

/-- Rank-drop equality (`\label{eq:exp-proj-rank}`): puncturing a pair of equal stabilizer columns
`j ≠ j'` drops `dim c₁` and `dim c₂` by the same amount (`0` or `1`). -/
theorem rank_drop_punctureCols_pair_eq {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S)
    (hmf : IsMultiplicityFree K S) {j j' : ι} (hne : j ≠ j')
    (hSjj' : S.col j = S.col j') :
    Module.finrank (ZMod 2) (NestedCSSCode.ofStacked K S).c₁ -
        Module.finrank (ZMod 2)
          (NestedCSSCode.ofStacked (punctureCols K {j, j'}) (punctureCols S {j, j'})).c₁ =
      Module.finrank (ZMod 2) (NestedCSSCode.ofStacked K S).c₂ -
        Module.finrank (ZMod 2)
          (NestedCSSCode.ofStacked (punctureCols K {j, j'}) (punctureCols S {j, j'})).c₂ := by
  classical
  rw [ofStacked_punctureCols, NestedCSSCode.puncture_c₁, NestedCSSCode.puncture_c₂,
    (finrank_sub_finrank_puncture_compl (NestedCSSCode.ofStacked K S).c₁ {j, j'}).1,
    (finrank_sub_finrank_puncture_compl (NestedCSSCode.ofStacked K S).c₂ {j, j'}).1,
    supportedSubcode_c₁_eq_c₂_of_col_eq hCH hmf hne hSjj']

/-- Single-step equal-column deletion (`\label{lem:exp-projred}`): under `SatisfiesCH K S` and
`IsMultiplicityFree K S`, distinct equal stabilizer columns `S.col j = S.col j'` force
`K.col j = K.col j'`, and puncturing `{j, j'}` preserves `SatisfiesCH`, `logicalDim = 3`, never
increases `xStabRank`, never decreases `zDist` (hence `≥ 3`), and never increases codeword Hamming
weights. -/
theorem punctureCols_equal_cols_properties {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S)
    (hmf : IsMultiplicityFree K S) {j j' : ι} [Fintype ↑({j, j'} : Set ι)ᶜ] (hne : j ≠ j')
    (hSjj' : S.col j = S.col j') :
    K.col j = K.col j' ∧
      SatisfiesCH (punctureCols K {j, j'}) (punctureCols S {j, j'}) ∧
      (NestedCSSCode.ofStacked (punctureCols K {j, j'}) (punctureCols S {j, j'})).logicalDim = 3 ∧
      (NestedCSSCode.ofStacked (punctureCols K {j, j'}) (punctureCols S {j, j'})).xStabRank ≤
        (NestedCSSCode.ofStacked K S).xStabRank ∧
      (NestedCSSCode.ofStacked K S).zDist ≤
        (NestedCSSCode.ofStacked (punctureCols K {j, j'}) (punctureCols S {j, j'})).zDist ∧
      3 ≤ (NestedCSSCode.ofStacked (punctureCols K {j, j'}) (punctureCols S {j, j'})).zDist ∧
      (∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
        hammingNorm (x ᵥ* punctureCols K {j, j'} + y ᵥ* punctureCols S {j, j'}) ≤
          hammingNorm (x ᵥ* K + y ᵥ* S)) := by
  have hKjj' : K.col j = K.col j' := by
    by_cases hSj : S.col j = 0
    · rw [(isMultiplicityFree_iff.mp hmf).1 j hSj,
        (isMultiplicityFree_iff.mp hmf).1 j' (hSjj'.symm.trans hSj)]
    · exact (isMultiplicityFree_iff.mp hmf).2 j j' hSj hSjj'
  have hcol : (Matrix.fromRows K S).col j = (Matrix.fromRows K S).col j' := by
    ext r; cases r with
    | inl i => exact congrFun hKjj' i
    | inr l => exact congrFun hSjj' l
  have hCH' : SatisfiesCH (punctureCols K {j, j'}) (punctureCols S {j, j'}) :=
    (satisfiesCH_punctureCols_pair_iff hne hcol).mpr hCH
  have hrank :
      (NestedCSSCode.ofStacked (punctureCols K {j, j'}) (punctureCols S {j, j'})).xStabRank ≤
      (NestedCSSCode.ofStacked K S).xStabRank := by
    rw [NestedCSSCode.xStabRank_def, NestedCSSCode.xStabRank_def, NestedCSSCode.ofStacked_c₂,
      NestedCSSCode.ofStacked_c₂, generatedBy_punctureCols]
    have hadd := TauCeti.finrank_shorten_add_finrank_puncture_compl S.generatedBy ({j, j'} : Set ι)
    omega
  have hlt := c₂_lt_c₁_of_satisfiesCH hCH
  have hlt' := c₂_lt_c₁_of_satisfiesCH hCH'
  have hzle : (NestedCSSCode.ofStacked K S).zDist ≤
      (NestedCSSCode.ofStacked (punctureCols K {j, j'}) (punctureCols S {j, j'})).zDist :=
    zDist_le_punctureCols hlt'
  have hz3 : 3 ≤ (NestedCSSCode.ofStacked K S).zDist :=
    (isMultiplicityFree_iff_three_le_zDist hlt).mp hmf
  refine ⟨hKjj', hCH', hCH'.logicalDim_eq_three, hrank, hzle, le_trans hz3 hzle, fun x y ↦ ?_⟩
  have hw_eq : x ᵥ* punctureCols K {j, j'} + y ᵥ* punctureCols S {j, j'} =
      fun k : ↑({j, j'} : Set ι)ᶜ ↦ (x ᵥ* K + y ᵥ* S) k.1 := by
    ext k; simp [punctureCols_def, Matrix.vecMul, dotProduct]
  rw [hw_eq]
  exact hammingNorm_comp_le_of_injective Subtype.val_injective (x ᵥ* K + y ᵥ* S)

private lemma satisfiesCH_submatrix_equiv {ι₁ ι₂ σ : Type*} [Fintype ι₁] [Fintype ι₂]
    {K : Matrix (Fin 3) ι₂ (ZMod 2)} {S : Matrix σ ι₂ (ZMod 2)} (e : ι₁ ≃ ι₂) :
    SatisfiesCH (K.submatrix id e) (S.submatrix id e) ↔ SatisfiesCH K S := by
  have hnorm : ∀ w : ι₂ → ZMod 2, hammingNorm (fun i : ι₁ ↦ w (e i)) = hammingNorm w := by
    classical
    intro w
    simp only [hammingNorm]
    refine Finset.card_bij (fun i _ ↦ e i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩)
  have h1 : ∀ i : Fin 3,
      hammingNorm ((K.submatrix id e).row i) = hammingNorm (K.row i) := fun i ↦ hnorm (K.row i)
  have h2 : ∀ i i' : Fin 3,
      hammingNorm ((K.submatrix id e).row i * (K.submatrix id e).row i') =
        hammingNorm (K.row i * K.row i') := fun i i' ↦ hnorm (K.row i * K.row i')
  have h3 : hammingNorm
      ((K.submatrix id e).row 0 * (K.submatrix id e).row 1 * (K.submatrix id e).row 2) =
      hammingNorm (K.row 0 * K.row 1 * K.row 2) := hnorm (K.row 0 * K.row 1 * K.row 2)
  have hks1 : ∀ (i : Fin 3) (l : σ),
      hammingNorm ((K.submatrix id e).row i * (S.submatrix id e).row l) =
        hammingNorm (K.row i * S.row l) := fun i l ↦ hnorm (K.row i * S.row l)
  have hks2 : ∀ (i i' : Fin 3) (l : σ),
      hammingNorm ((K.submatrix id e).row i * (K.submatrix id e).row i' *
        (S.submatrix id e).row l) = hammingNorm (K.row i * K.row i' * S.row l) :=
    fun i i' l ↦ hnorm (K.row i * K.row i' * S.row l)
  have hks3 : ∀ (i : Fin 3) (l l' : σ),
      hammingNorm ((K.submatrix id e).row i * (S.submatrix id e).row l *
        (S.submatrix id e).row l') = hammingNorm (K.row i * S.row l * S.row l') :=
    fun i l l' ↦ hnorm (K.row i * S.row l * S.row l')
  have hs1 : ∀ l : σ,
      hammingNorm ((S.submatrix id e).row l) = hammingNorm (S.row l) := fun l ↦ hnorm (S.row l)
  have hs2 : ∀ l l' : σ,
      hammingNorm ((S.submatrix id e).row l * (S.submatrix id e).row l') =
        hammingNorm (S.row l * S.row l') := fun l l' ↦ hnorm (S.row l * S.row l')
  have hs3 : ∀ l l' l'' : σ,
      hammingNorm ((S.submatrix id e).row l * (S.submatrix id e).row l' *
        (S.submatrix id e).row l'') = hammingNorm (S.row l * S.row l' * S.row l'') :=
    fun l l' l'' ↦ hnorm (S.row l * S.row l' * S.row l'')
  simp only [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff, satisfiesCHS_iff,
    h1, h2, h3, hks1, hks2, hks3, hs1, hs2, hs3]

private lemma isMultiplicityFree_submatrix_equiv {ι₁ ι₂ κ σ : Type*}
    {K : Matrix κ ι₂ (ZMod 2)} {S : Matrix σ ι₂ (ZMod 2)} (e : ι₁ ≃ ι₂) :
    IsMultiplicityFree (K.submatrix id e) (S.submatrix id e) ↔ IsMultiplicityFree K S := by
  simp only [isMultiplicityFree_iff]
  have hSc : ∀ i : ι₁, (S.submatrix id e).col i = S.col (e i) := fun _ ↦ rfl
  have hKc : ∀ i : ι₁, (K.submatrix id e).col i = K.col (e i) := fun _ ↦ rfl
  simp only [hSc, hKc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ e.apply_symm_apply j ▸ h1 (e.symm j) (by simpa using hj),
    fun i j hSi hSij ↦ by
      simpa using h2 (e.symm i) (e.symm j) (by simpa using hSi) (by simpa using hSij)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 (e i) hi, fun i j hSi hSij ↦ h2 (e i) (e j) hSi hSij⟩⟩

private lemma xDist_submatrix_le_of_satisfiesCH {ι ι' σ : Type*} [Fintype ι] [Fintype ι']
    [Fintype σ] {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {f : ι' → ι}
    (hf : Function.Injective f) (hCH : SatisfiesCH K S)
    (hCH' : SatisfiesCH (K.submatrix id f) (S.submatrix id f)) :
    (NestedCSSCode.ofStacked (K.submatrix id f) (S.submatrix id f)).xDist ≤
      (NestedCSSCode.ofStacked K S).xDist := by
  rw [NestedCSSCode.le_xDist_iff (c₂_lt_c₁_of_satisfiesCH hCH)]
  intro w hw
  rw [NestedCSSCode.mem_xLogicals_iff] at hw
  obtain ⟨⟨x, y, hxy⟩, hnot_c₂⟩ := NestedCSSCode.mem_ofStacked_c₁_iff.mp hw.1, hw.2
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hnot_c₂
    rw [← hxy, hx0, zero_vecMul, zero_add]
    exact NestedCSSCode.mem_ofStacked_c₂_iff.mpr ⟨y, rfl⟩
  set K' := K.submatrix id f
  set S' := S.submatrix id f
  set w' : ι' → ZMod 2 := x ᵥ* K' + y ᵥ* S'
  have hw'_xlog : w' ∈ (NestedCSSCode.ofStacked K' S').xLogicals := by
    rw [NestedCSSCode.mem_xLogicals_iff]
    refine ⟨NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨x, y, rfl⟩, fun hw'_c₂ ↦ hx_ne ?_⟩
    obtain ⟨y₀, hy₀⟩ := NestedCSSCode.mem_ofStacked_c₂_iff.mp hw'_c₂
    have hmem : x ᵥ* K' ∈ S'.generatedBy := by
      refine Matrix.mem_generatedBy_iff.mpr ⟨y + y₀, ?_⟩
      calc (y + y₀) ᵥ* S' = y ᵥ* S' + w' := by rw [add_vecMul, hy₀]
        _ = (y ᵥ* S' + y ᵥ* S') + x ᵥ* K' := by dsimp [w']; abel
        _ = x ᵥ* K' := by rw [zmod2_add_self_pi, zero_add]
    exact hCH'.eq_zero_of_vecMul_mem_generatedBy hmem
  have hw'_eq : w' = fun j' : ι' ↦ w (f j') := by
    rw [← hxy]
    ext j'; simp [w', K', S', Matrix.vecMul, dotProduct]
  exact le_trans (NestedCSSCode.xDist_le_hammingNorm hw'_xlog)
    (hw'_eq ▸ hammingNorm_comp_le_of_injective hf w)

/-- Iterative reduction to a projective stabilizer code (`\label{lem:exp-projred}`): any
multiplicity-free `G = [K; S]` satisfying the nine CH conditions restricts to a coordinate subset
`U : Finset ι` on which `S` generates a projective code while preserving `SatisfiesCH`,
`logicalDim = 3`, `xStabRank ≤` original `xStabRank`, `zDist ≥` original `zDist` (and `≥ 3`), and
`(NestedCSSCode.ofStacked K' S').xDist ≤ (NestedCSSCode.ofStacked K S).xDist`. -/
theorem exists_projective_puncture {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hmf : IsMultiplicityFree K S) :
    ∃ U : Finset ι,
      let K' := K.submatrix id (Subtype.val : U → ι)
      let S' := S.submatrix id (Subtype.val : U → ι)
      S'.generatedBy.IsProjective ∧
        SatisfiesCH K' S' ∧
        (NestedCSSCode.ofStacked K' S').logicalDim = 3 ∧
        (NestedCSSCode.ofStacked K' S').xStabRank ≤ (NestedCSSCode.ofStacked K S).xStabRank ∧
        (NestedCSSCode.ofStacked K S).zDist ≤ (NestedCSSCode.ofStacked K' S').zDist ∧
        3 ≤ (NestedCSSCode.ofStacked K' S').zDist ∧
        (NestedCSSCode.ofStacked K' S').xDist ≤ (NestedCSSCode.ofStacked K S).xDist := by
  classical
  have hrec : ∀ m : ℕ, ∀ W : Finset ι, W.card = m →
      SatisfiesCH (K.submatrix id (Subtype.val : W → ι)) (S.submatrix id (Subtype.val : W → ι)) →
      IsMultiplicityFree (K.submatrix id (Subtype.val : W → ι))
        (S.submatrix id (Subtype.val : W → ι)) →
      ∃ U : Finset ι,
        (S.submatrix id (Subtype.val : U → ι)).generatedBy.IsProjective ∧
          SatisfiesCH (K.submatrix id (Subtype.val : U → ι))
            (S.submatrix id (Subtype.val : U → ι)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro W hWm hCH_W hmf_W
      set K_W := K.submatrix id (Subtype.val : W → ι)
      set S_W := S.submatrix id (Subtype.val : W → ι)
      by_cases hproj : S_W.generatedBy.IsProjective
      · exact ⟨W, hproj, hCH_W⟩
      · rcases not_isProjective_generatedBy_iff.mp hproj with ⟨j, hj⟩ | ⟨j, j', hne, hjj'⟩
        · let W' : Finset ι := W.erase j.1
          have hcard_lt : W'.card < m := by
            rw [← hWm]
            exact Finset.card_erase_lt_of_mem j.2
          let e : W' ≃ ↑({j} : Set W)ᶜ :=
            { toFun := fun u ↦ ⟨⟨u.1, (Finset.mem_erase.mp u.2).2⟩, fun h ↦
                (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val (Set.mem_singleton_iff.mp h))⟩
              invFun := fun v ↦ ⟨v.1.1, Finset.mem_erase.mpr
                ⟨fun h ↦ v.2 (Set.mem_singleton_iff.mpr (Subtype.ext h)), v.1.2⟩⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
          have hstep := punctureCols_zero_col_properties hCH_W hmf_W hj
          have hmf_p : IsMultiplicityFree (punctureCols K_W {j}) (punctureCols S_W {j}) :=
            (isMultiplicityFree_iff_three_le_zDist (c₂_lt_c₁_of_satisfiesCH hstep.2.1)).mpr
              hstep.2.2.2.2.2.1
          have hCH_W' : SatisfiesCH (K.submatrix id (Subtype.val : W' → ι))
              (S.submatrix id (Subtype.val : W' → ι)) := by
            have hKe : K.submatrix id (Subtype.val : W' → ι) =
                (punctureCols K_W {j}).submatrix id e.toFun := by
              ext r u; simp [K_W, punctureCols_apply, e]
            have hSe : S.submatrix id (Subtype.val : W' → ι) =
                (punctureCols S_W {j}).submatrix id e.toFun := by
              ext r u; simp [S_W, punctureCols_apply, e]
            rw [hKe, hSe]
            exact (satisfiesCH_submatrix_equiv e).mpr hstep.2.1
          have hmf_W' : IsMultiplicityFree (K.submatrix id (Subtype.val : W' → ι))
              (S.submatrix id (Subtype.val : W' → ι)) := by
            have hKe : K.submatrix id (Subtype.val : W' → ι) =
                (punctureCols K_W {j}).submatrix id e.toFun := by
              ext r u; simp [K_W, punctureCols_apply, e]
            have hSe : S.submatrix id (Subtype.val : W' → ι) =
                (punctureCols S_W {j}).submatrix id e.toFun := by
              ext r u; simp [S_W, punctureCols_apply, e]
            rw [hKe, hSe]
            exact (isMultiplicityFree_submatrix_equiv e).mpr hmf_p
          exact ih W'.card hcard_lt W' rfl hCH_W' hmf_W'
        · let W' : Finset ι := (W.erase j.1).erase j'.1
          have hcard_lt : W'.card < m := by
            rw [← hWm]
            exact lt_of_le_of_lt (Finset.card_erase_le) (Finset.card_erase_lt_of_mem j.2)
          let e : W' ≃ ↑({j, j'} : Set W)ᶜ :=
            { toFun := fun u ↦ by
                have hu1 := Finset.mem_erase.mp u.2
                have hu2 := Finset.mem_erase.mp hu1.2
                refine ⟨⟨u.1, hu2.2⟩, ?_⟩
                rintro (h | h)
                · exact hu2.1 (congrArg Subtype.val h)
                · exact hu1.1 (congrArg Subtype.val (Set.mem_singleton_iff.mp h))
              invFun := fun v ↦ by
                have hv1 : v.1 ≠ j := fun h ↦ v.2 (by rw [h]; exact Set.mem_insert _ _)
                have hv2 : v.1 ≠ j' := fun h ↦ v.2
                  (by rw [h]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
                exact ⟨v.1.1, Finset.mem_erase.mpr ⟨fun h ↦ hv2 (Subtype.ext h),
                  Finset.mem_erase.mpr ⟨fun h ↦ hv1 (Subtype.ext h), v.1.2⟩⟩⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
          have hstep := punctureCols_equal_cols_properties hCH_W hmf_W hne hjj'
          have hmf_p : IsMultiplicityFree (punctureCols K_W {j, j'}) (punctureCols S_W {j, j'}) :=
            (isMultiplicityFree_iff_three_le_zDist (c₂_lt_c₁_of_satisfiesCH hstep.2.1)).mpr
              hstep.2.2.2.2.2.1
          have hCH_W' : SatisfiesCH (K.submatrix id (Subtype.val : W' → ι))
              (S.submatrix id (Subtype.val : W' → ι)) := by
            have hKe : K.submatrix id (Subtype.val : W' → ι) =
                (punctureCols K_W {j, j'}).submatrix id e.toFun := by
              ext r u; simp [K_W, punctureCols_apply, e]
            have hSe : S.submatrix id (Subtype.val : W' → ι) =
                (punctureCols S_W {j, j'}).submatrix id e.toFun := by
              ext r u; simp [S_W, punctureCols_apply, e]
            rw [hKe, hSe]
            exact (satisfiesCH_submatrix_equiv e).mpr hstep.2.1
          have hmf_W' : IsMultiplicityFree (K.submatrix id (Subtype.val : W' → ι))
              (S.submatrix id (Subtype.val : W' → ι)) := by
            have hKe : K.submatrix id (Subtype.val : W' → ι) =
                (punctureCols K_W {j, j'}).submatrix id e.toFun := by
              ext r u; simp [K_W, punctureCols_apply, e]
            have hSe : S.submatrix id (Subtype.val : W' → ι) =
                (punctureCols S_W {j, j'}).submatrix id e.toFun := by
              ext r u; simp [S_W, punctureCols_apply, e]
            rw [hKe, hSe]
            exact (isMultiplicityFree_submatrix_equiv e).mpr hmf_p
          exact ih W'.card hcard_lt W' rfl hCH_W' hmf_W'
  let eUniv : (Finset.univ : Finset ι) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨U, hprojU, hCHU⟩ := hrec (Finset.univ : Finset ι).card Finset.univ rfl
    ((satisfiesCH_submatrix_equiv eUniv).mpr hCH)
    ((isMultiplicityFree_submatrix_equiv eUniv).mpr hmf)
  refine ⟨U, ?_⟩
  dsimp only
  set K' := K.submatrix id (Subtype.val : U → ι)
  set S' := S.submatrix id (Subtype.val : U → ι)
  have hQ_eq :
      NestedCSSCode.ofStacked K' S' = (NestedCSSCode.ofStacked K S).puncture (U : Set ι) := by
    refine NestedCSSCode.ext ?_ ?_
    · ext v
      rw [NestedCSSCode.mem_ofStacked_c₁_iff, NestedCSSCode.puncture_c₁, TauCeti.puncture_def,
        Submodule.mem_map]
      constructor
      · rintro ⟨x, y, rfl⟩
        refine ⟨x ᵥ* K + y ᵥ* S, NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨x, y, rfl⟩, ?_⟩
        ext u
        simp [K', S', Matrix.vecMul, dotProduct]
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, y, rfl⟩ := NestedCSSCode.mem_ofStacked_c₁_iff.mp hw
        refine ⟨x, y, ?_⟩
        ext u
        simp [K', S', Matrix.vecMul, dotProduct]
    · ext v
      rw [NestedCSSCode.mem_ofStacked_c₂_iff, NestedCSSCode.puncture_c₂, TauCeti.puncture_def,
        Submodule.mem_map]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨y ᵥ* S, NestedCSSCode.mem_ofStacked_c₂_iff.mpr ⟨y, rfl⟩, ?_⟩
        ext u
        simp [S', Matrix.vecMul, dotProduct]
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨y, rfl⟩ := NestedCSSCode.mem_ofStacked_c₂_iff.mp hw
        refine ⟨y, ?_⟩
        ext u
        simp [S', Matrix.vecMul, dotProduct]
  have hrank :
      (NestedCSSCode.ofStacked K' S').xStabRank ≤ (NestedCSSCode.ofStacked K S).xStabRank := by
    rw [hQ_eq, NestedCSSCode.xStabRank_def, NestedCSSCode.xStabRank_def, NestedCSSCode.puncture_c₂,
      TauCeti.puncture_def]
    exact Submodule.finrank_map_le _ _
  have hlt' : ((NestedCSSCode.ofStacked K S).puncture (U : Set ι)).c₂ <
      ((NestedCSSCode.ofStacked K S).puncture (U : Set ι)).c₁ :=
    hQ_eq ▸ c₂_lt_c₁_of_satisfiesCH hCHU
  have hzle : (NestedCSSCode.ofStacked K S).zDist ≤ (NestedCSSCode.ofStacked K' S').zDist := by
    rw [hQ_eq]
    exact NestedCSSCode.zDist_le_puncture hlt'
  have hz3' : 3 ≤ (NestedCSSCode.ofStacked K' S').zDist :=
    (isMultiplicityFree_iff_three_le_zDist (c₂_lt_c₁_of_satisfiesCH hCHU)).mp
      (isMultiplicityFree_of_isProjective K' hprojU)
  exact ⟨hprojU, hCHU, hCHU.logicalDim_eq_three, hrank, hzle, hz3',
    xDist_submatrix_le_of_satisfiesCH Subtype.val_injective hCH hCHU⟩

/-- `zDist`-hypothesis variant of `exists_projective_puncture` (`\label{lem:exp-projred}`). -/
theorem exists_projective_puncture_of_three_le_zDist {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hz : 3 ≤ (NestedCSSCode.ofStacked K S).zDist) :
    ∃ U : Finset ι,
      let K' := K.submatrix id (Subtype.val : U → ι)
      let S' := S.submatrix id (Subtype.val : U → ι)
      S'.generatedBy.IsProjective ∧
        SatisfiesCH K' S' ∧
        (NestedCSSCode.ofStacked K' S').logicalDim = 3 ∧
        (NestedCSSCode.ofStacked K' S').xStabRank ≤ (NestedCSSCode.ofStacked K S).xStabRank ∧
        (NestedCSSCode.ofStacked K S).zDist ≤ (NestedCSSCode.ofStacked K' S').zDist ∧
        3 ≤ (NestedCSSCode.ofStacked K' S').zDist ∧
        (NestedCSSCode.ofStacked K' S').xDist ≤ (NestedCSSCode.ofStacked K S).xDist :=
  exists_projective_puncture hCH ((isMultiplicityFree_iff_three_le_zDist
    (c₂_lt_c₁_of_satisfiesCH hCH)).mpr hz)

/-! ### 2. `GL(3, 2)` logical row operations and `16 ≤ d_X` for CH codes -/

/-- Invertible left multiplication on the `3 × n` logical block `K` preserves the stacked CSS code
`NestedCSSCode.ofStacked K S`. -/
theorem ofStacked_mul_left_eq_of_isUnit {F ι κ σ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    [Fintype σ] {A : Matrix κ κ F} (hA : IsUnit A) (K : Matrix κ ι F) (S : Matrix σ ι F) :
    NestedCSSCode.ofStacked (A * K) S = NestedCSSCode.ofStacked K S := by
  have hgen : (A * K).generatedBy = K.generatedBy :=
    (generatedBy_mul_le_and_eq_of_isUnit A K).2 hA
  refine NestedCSSCode.ext ?_ (by rw [NestedCSSCode.ofStacked_c₂, NestedCSSCode.ofStacked_c₂])
  ext v
  rw [NestedCSSCode.mem_ofStacked_c₁_iff, NestedCSSCode.mem_ofStacked_c₁_iff]
  constructor
  · rintro ⟨x, y, rfl⟩
    obtain ⟨x', hx'⟩ := Matrix.mem_generatedBy_iff.mp
      (hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨x, rfl⟩)
    exact ⟨x', y, by rw [hx']⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨x', hx'⟩ := Matrix.mem_generatedBy_iff.mp
      (hgen.symm ▸ Matrix.mem_generatedBy_iff.mpr ⟨x, rfl⟩)
    exact ⟨x', y, by rw [hx']⟩

private def hammingParityMap (ι : Type*) [Fintype ι] : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := v ⬝ᵥ (1 : ι → ZMod 2)
  map_add' u v := add_dotProduct u v 1
  map_smul' c v := by rw [smul_dotProduct, RingHom.id_apply]

private lemma hammingParityMap_apply {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    hammingParityMap ι v = (hammingNorm v : ZMod 2) :=
  TauCeti.dotProduct_one_eq_hammingNorm v

/-- Left-multiplying the logical block `K` by any `A ∈ GL(3, 2)` (`IsUnit A`) preserves all nine
Campbell–Howard conditions. -/
theorem SatisfiesCH.mul_left_of_isUnit {ι σ : Type*} [Fintype ι] [Finite σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hA : IsUnit A) (hCH : SatisfiesCH K S) :
    SatisfiesCH (A * K) S := by
  let _ := Fintype.ofFinite σ
  have hcode := ofStacked_mul_left_eq_of_isUnit hA K S
  obtain ⟨h1, h2, h3⟩ := (satisfiesCH_iff_codeSpace K S).mp hCH
  rw [satisfiesCH_iff_codeSpace, hcode]
  refine ⟨h1, h2, ?_⟩
  rw [odd_hammingNorm_iff_zmod2]
  have hrow : ∀ r : Fin 3, (A * K).row r = ∑ a : Fin 3, A r a • K.row a := by
    intro r; ext j
    simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hprod : (A * K).row 0 * (A * K).row 1 * (A * K).row 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (A 0 a * A 1 b * A 2 c) • (K.row a * K.row b * K.row c) := by
    ext j
    change (A * K).row 0 j * (A * K).row 1 j * (A * K).row 2 j =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (A 0 a * A 1 b * A 2 c) • (K.row a * K.row b * K.row c)) j
    rw [hrow 0, hrow 1, hrow 2]
    simp_rw [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [← hammingParityMap_apply, hprod, map_sum]
  simp only [map_sum, map_smul, hammingParityMap_apply, smul_eq_mul]
  have hterm : ∀ a b c : Fin 3,
      (hammingNorm (K.row a * K.row b * K.row c) : ZMod 2) =
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0 := by
    have hk1 : ∀ i : Fin 3, (hammingNorm (K.row i) : ZMod 2) = 0 :=
      fun i ↦ (even_hammingNorm_iff_zmod2 _).mp (hCH.k1 i)
    have hk2 : ∀ i i' : Fin 3, i ≠ i' → (hammingNorm (K.row i * K.row i') : ZMod 2) = 0 :=
      fun i i' hne ↦ (even_hammingNorm_iff_zmod2 _).mp (hCH.k2 hne)
    have hk3 : (hammingNorm (K.row 0 * K.row 1 * K.row 2) : ZMod 2) = 1 :=
      (odd_hammingNorm_iff_zmod2 _).mp h3
    intro a b c
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_right_iff.mpr (by simp), zmod2_mul_self_pi]
      by_cases hac : a = c
      · subst hac; rw [zmod2_mul_self_pi]; exact hk1 a
      · exact hk2 a c hac
    · by_cases hac : a = c
      · subst hac
        rw [ite_eq_right_iff.mpr (by simp),
          show K.row a * K.row b * K.row a = (K.row a * K.row a) * K.row b by ring,
          zmod2_mul_self_pi]
        exact hk2 a b hab
      · by_cases hbc : b = c
        · subst hbc
          rw [ite_eq_right_iff.mpr (by simp), mul_assoc, zmod2_mul_self_pi]
          exact hk2 a b hab
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hab, hac, hbc⟩ h)]
          have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
            refine Finset.eq_univ_of_card _ ?_
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_pair hbc, Fintype.card_fin]
          have hpr : K.row a * K.row b * K.row c = ∏ i ∈ ({a, b, c} : Finset (Fin 3)), K.row i := by
            rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]
          have hprod3 : ∏ i : Fin 3, K.row i = K.row 0 * K.row 1 * K.row 2 := by
            rw [Fin.prod_univ_three, mul_assoc]
          rw [hpr, huniv, hprod3]
          exact hk3
  simp (config := { decide := true }) only [hterm, mul_ite, mul_one, mul_zero,
    Fin.sum_univ_three, ite_true, ite_false, add_zero, zero_add]
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hdet_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdet1 : A.det = 1 := (by decide : ∀ d : ZMod 2, d ≠ 0 → d = 1) A.det hdet_unit.ne_zero
  rw [← hdet1, Matrix.det_fin_three]
  simp only [Fin.isValue, sub_eq_add_neg, hneg]
  ring

private lemma exists_gl3_row_zero_eq {x : Fin 3 → ZMod 2} (hx : x ≠ 0) :
    ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 2), IsUnit A ∧ A.row 0 = x := by
  have hb : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  by_cases hx0 : x 0 ≠ 0
  · let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![x, ![0, 1, 0], ![0, 0, 1]]
    have hdet : A.det = 1 := by
      simp [A, Matrix.det_fin_three, hb (x 0) hx0]
    exact ⟨A, (Matrix.isUnit_iff_isUnit_det A).mpr (hdet ▸ isUnit_one), rfl⟩
  · push Not at hx0
    by_cases hx1 : x 1 ≠ 0
    · let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![x, ![1, 0, 0], ![0, 0, 1]]
      have hdet : A.det = 1 := by
        simp [A, Matrix.det_fin_three, hx0, hb (x 1) hx1]
      exact ⟨A, (Matrix.isUnit_iff_isUnit_det A).mpr (hdet ▸ isUnit_one), rfl⟩
    · push Not at hx1
      have hx2 : x 2 = 1 := by
        refine hb (x 2) fun hx20 ↦ hx ?_
        ext i; fin_cases i <;> assumption
      let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![x, ![1, 0, 0], ![0, 1, 0]]
      have hdet : A.det = 1 := by
        simp [A, Matrix.det_fin_three, hx0, hx1, hx2]
      exact ⟨A, (Matrix.isUnit_iff_isUnit_det A).mpr (hdet ▸ isUnit_one), rfl⟩

/-- Every `X`-logical codeword `w ∈ (NestedCSSCode.ofStacked K S).xLogicals` of a CH generator
matrix can be realized as row `0` of another CH logical matrix `K'` generating the exact same CSS
code. -/
theorem exists_satisfiesCH_row_zero_eq_of_mem_xLogicals {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S)
    {w : ι → ZMod 2} (hw : w ∈ (NestedCSSCode.ofStacked K S).xLogicals) :
    ∃ K' : Matrix (Fin 3) ι (ZMod 2),
      SatisfiesCH K' S ∧
        NestedCSSCode.ofStacked K' S = NestedCSSCode.ofStacked K S ∧ K'.row 0 = w := by
  rw [NestedCSSCode.mem_xLogicals_iff] at hw
  obtain ⟨⟨x, y, hxy⟩, hnot_c₂⟩ := NestedCSSCode.mem_ofStacked_c₁_iff.mp hw.1, hw.2
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hnot_c₂
    rw [← hxy, hx0, zero_vecMul, zero_add]
    exact NestedCSSCode.mem_ofStacked_c₂_iff.mpr ⟨y, rfl⟩
  obtain ⟨A, hA_unit, hA_row0⟩ := exists_gl3_row_zero_eq hx_ne
  have hAK_CH : SatisfiesCH (A * K) S := hCH.mul_left_of_isUnit hA_unit
  have hAK_code : NestedCSSCode.ofStacked (A * K) S = NestedCSSCode.ofStacked K S :=
    ofStacked_mul_left_eq_of_isUnit hA_unit K S
  have hAK_row0 : (A * K).row 0 = x ᵥ* K := by
    ext j
    change ∑ i : Fin 3, A 0 i * K i j = x ⬝ᵥ K.col j
    rw [← hA_row0]; rfl
  let K' : Matrix (Fin 3) ι (ZMod 2) :=
    Matrix.of ![(A * K).row 0 + y ᵥ* S, (A * K).row 1, (A * K).row 2]
  have hdiff : ∀ i : Fin 3, K'.row i - (A * K).row i ∈ S.generatedBy := by
    intro i; fin_cases i
    · change ((A * K).row 0 + y ᵥ* S) - (A * K).row 0 ∈ S.generatedBy
      rw [add_sub_cancel_left]
      exact Matrix.mem_generatedBy_iff.mpr ⟨y, rfl⟩
    · change (A * K).row 1 - (A * K).row 1 ∈ S.generatedBy
      rw [sub_self]; exact S.generatedBy.zero_mem
    · change (A * K).row 2 - (A * K).row 2 ∈ S.generatedBy
      rw [sub_self]; exact S.generatedBy.zero_mem
  refine ⟨K', hAK_CH.of_row_ops hdiff S.row_mem_generatedBy,
    (ofStacked_eq_of_row_ops hdiff rfl).trans hAK_code, ?_⟩
  change (A * K).row 0 + y ᵥ* S = w
  rw [hAK_row0, hxy]

private lemma mul_mem_reedMullerCode_nat {s r₁ r₂ : ℕ}
    {f g : (Fin s → ZMod 2) → ZMod 2}
    (hf : f ∈ TauCeti.reedMullerCode (ZMod 2) (r₁ : ℤ) s)
    (hg : g ∈ TauCeti.reedMullerCode (ZMod 2) (r₂ : ℤ) s) :
    f * g ∈ TauCeti.reedMullerCode (ZMod 2) ((r₁ + r₂ : ℕ) : ℤ) s := by
  rw [TauCeti.reedMullerCode_def] at hf hg
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨e₁, he₁, rfl⟩
    have hs₁ : (∑ j : Fin s, (e₁ j : ℤ)) ≤ r₁ :=
      (TauCeti.mem_reducedExponentsLE_iff.mp he₁).2
    rw [← Nat.cast_sum] at hs₁
    induction hg using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨e₂, he₂, rfl⟩
      have hs₂ : (∑ j : Fin s, (e₂ j : ℤ)) ≤ r₂ :=
        (TauCeti.mem_reducedExponentsLE_iff.mp he₂).2
      rw [← Nat.cast_sum] at hs₂
      rw [← TauCeti.monomialFun_add]
      refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) ?_
      rw [Pi.add_def, Finset.sum_add_distrib]
      omega
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

private lemma affineForm_mem_reedMullerCode_one {s : ℕ} (a : Fin s → ZMod 2) (b : ZMod 2) :
    (fun β : Fin s → ZMod 2 ↦ a ⬝ᵥ β + b) ∈ TauCeti.reedMullerCode (ZMod 2) 1 s := by
  have heq : (fun β : Fin s → ZMod 2 ↦ a ⬝ᵥ β + b) =
      (∑ l : Fin s, a l • TauCeti.monomialFun (ZMod 2) (Pi.single l 1)) +
        b • TauCeti.monomialFun (ZMod 2) 0 := by
    ext β
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, TauCeti.monomialFun_zero,
      Pi.one_apply, smul_eq_mul, mul_one, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [TauCeti.monomialFun_apply, Finset.prod_eq_single l]
    · simp
    · intro l' _ hll'; simp [Pi.single_eq_of_ne hll']
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [heq]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ (a l) ?_)
    (Submodule.smul_mem _ b ?_)
  · exact TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (r := 1) (by simp)
  · exact TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (r := 1) (by simp)

private lemma four_dvd_hammingNorm_of_mem_reedMullerCode_two_five
    {c : (Fin 5 → ZMod 2) → ZMod 2} (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) 2 5) :
    4 ∣ hammingNorm c := by
  have hdual : (TauCeti.reedMullerCode (ZMod 2) 2 5).euclideanDual =
      TauCeti.reedMullerCode (ZMod 2) 2 5 := by
    rw [TauCeti.euclideanDual_reedMullerCode, ZMod.card 2]
    norm_num
  have hspan : c ∈ Submodule.span (ZMod 2)
      ((TauCeti.monomialFun (ZMod 2)) '' (TauCeti.reducedExponentsLE 2 2 5 : Set (Fin 5 → ℕ))) := by
    have hc' : c ∈ TauCeti.reedMullerCode (ZMod 2) 2 5 := hc
    rw [TauCeti.reedMullerCode_def, ZMod.card 2] at hc'
    exact hc'
  have hmem_pair : ∀ x ∈ Submodule.span (ZMod 2)
      ((TauCeti.monomialFun (ZMod 2)) '' (TauCeti.reducedExponentsLE 2 2 5 : Set (Fin 5 → ℕ))),
      x ∈ TauCeti.reedMullerCode (ZMod 2) 2 5 ∧ 4 ∣ hammingNorm x := by
    intro x hx
    refine Submodule.span_induction ?_ ⟨Submodule.zero_mem _, by simp⟩
      (fun u v _ _ ⟨hu_rm, hu4⟩ ⟨hv_rm, hv4⟩ ↦ ⟨Submodule.add_mem _ hu_rm hv_rm, ?_⟩)
      (fun a u _ ⟨hu_rm, hu4⟩ ↦ ⟨Submodule.smul_mem _ a hu_rm, ?_⟩) hx
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨he_lt, he_sum⟩ := TauCeti.mem_reducedExponentsLE_iff.mp he
      have he_nat : ∑ x : Fin 5, e x ≤ 2 := by
        have hnat : ((∑ x : Fin 5, e x : ℕ) : ℤ) ≤ (2 : ℤ) := by
          simpa [Nat.cast_sum] using he_sum
        exact Int.ofNat_le.mp hnat
      refine ⟨TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) he_nat, ?_⟩
      set S : Finset (Fin 5) := Finset.univ.filter fun j ↦ e j = 1
      have he_eq : e = fun j : Fin 5 ↦ if j ∈ S then 1 else 0 := by
        ext j; have hj := he_lt j
        by_cases h1 : e j = 1
        · simp [S, h1]
        · have h0 : e j = 0 := by omega
          simp [S, h0]
      have hScard : S.card ≤ 2 := by
        have hs : ∑ j : Fin 5, e j = S.card := by conv_lhs => rw [he_eq]; simp
        omega
      rw [he_eq, TauCeti.monomialFun_indicator_eq_flatIndicator_coordOneFlat,
        TauCeti.hammingNorm_flatIndicator]
      have hinter := TauCeti.ncard_coordOneFlat_inter_coordZeroFlat S (∅ : Finset (Fin 5))
      have hzero_univ : (TauCeti.coordZeroFlat (∅ : Finset (Fin 5)) : Set (Fin 5 → ZMod 2)) =
          Set.univ := by rw [TauCeti.coe_coordZeroFlat]; simp
      rw [hzero_univ, Set.inter_univ,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.disjoint_empty_right S) h),
        Finset.union_empty] at hinter
      rw [hinter, show 5 - S.card = 2 + (3 - S.card) by omega, pow_add]
      exact dvd_mul_right 4 _
    · have hv_dual : v ∈ (TauCeti.reedMullerCode (ZMod 2) 2 5).euclideanDual := by
        rw [hdual]; exact hv_rm
      have horth : u ⬝ᵥ v = 0 := Submodule.mem_euclideanDual.mp hv_dual u hu_rm
      have hev : Even (hammingNorm (u * v)) :=
        (even_hammingNorm_iff_zmod2 _).mpr (TauCeti.dotProduct_eq_hammingNorm_mul u v ▸ horth)
      obtain ⟨k, hk⟩ := hev
      have hid := hammingNorm_add_add_two_mul_mul u v
      omega
    · rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl
      · simp
      · simpa using hu4
  exact (hmem_pair c hspan).2

private lemma sixteen_le_hammingNorm_row_zero_of_projective {ι : Type*} [Fintype ι] {s : ℕ}
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hproj : S.generatedBy.IsProjective) :
    16 ≤ hammingNorm (K.row 0) := by
  classical
  obtain ⟨hnz, hinj⟩ := isProjective_generatedBy_iff.mp hproj
  set w : ι → ZMod 2 := K.row 0
  let Ω := {j : ι // w j ≠ 0}
  have hcardΩ : Fintype.card Ω = hammingNorm w := Fintype.card_subtype (fun j : ι ↦ w j ≠ 0)
  have hneΩ : Nonempty Ω := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hw0 : w = 0 := by
      ext j
      by_contra hj
      exact hemp.false ⟨j, hj⟩
    have hk3 := hCH.k3
    change Odd (hammingNorm (w * K.row 1 * K.row 2)) at hk3
    rw [hw0, zero_mul, zero_mul, hammingNorm_zero] at hk3
    exact Nat.not_odd_zero hk3
  obtain ⟨j₀⟩ := hneΩ
  have hw_sum : ∀ g : ι → ZMod 2, (∑ j : Ω, g j.1) = w ⬝ᵥ g := by
    intro g
    have h1 : ∀ i : ι, w i * g i = if w i ≠ 0 then g i else 0 := by
      intro i
      by_cases hi : w i = 0
      · simp [hi]
      · have hwi : w i = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) (w i) hi
        simp [hwi]
    simp only [dotProduct, h1, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun i : ι ↦ w i ≠ 0)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) g).symm
  have hw_cand : w ∈ labelCandSubspace S :=
    mem_labelCandSubspace_iff.mpr ⟨hCH.k1 0, hCH.ks1 0, fun _ _ hne ↦ hCH.ks3 0 hne⟩
  let ev₁ : TauCeti.reedMullerCode (ZMod 2) 1 s →ₗ[ZMod 2] (Ω → ZMod 2) :=
    { toFun := fun f j ↦ f.1 (S.col j.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let D : Submodule (ZMod 2) (Ω → ZMod 2) := LinearMap.range ev₁
  have hD_selfOrtho : D ≤ D.euclideanDual := by
    rintro _ ⟨f, rfl⟩
    rw [Submodule.mem_euclideanDual]
    rintro _ ⟨g, rfl⟩
    have hfg : f.1 * g.1 ∈ TauCeti.reedMullerCode (ZMod 2) 2 s :=
      mul_mem_reedMullerCode_nat (r₁ := 1) (r₂ := 1) f.2 g.2
    have hmem_map : evSupport S (f.1 * g.1) ∈
        (TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S) :=
      ⟨f.1 * g.1, hfg, rfl⟩
    have hw_dual : w ∈
        ((TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S)).euclideanDual := by
      rw [← labelCandSubspace_def]; exact hw_cand
    have hortho : evSupport S (f.1 * g.1) ⬝ᵥ w = 0 :=
      Submodule.mem_euclideanDual.mp hw_dual _ hmem_map
    have hsum : ev₁ g ⬝ᵥ ev₁ f = ∑ j : Ω, evSupport S (f.1 * g.1) j.1 := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [evSupport_apply]
      change g.1 (S.col j.1) * f.1 (S.col j.1) = (f.1 * g.1) (S.col j.1)
      rw [Pi.mul_apply, mul_comm]
    rw [hsum, hw_sum, dotProduct_comm]
    exact hortho
  have hone_rm1 : (1 : (Fin s → ZMod 2) → ZMod 2) ∈ TauCeti.reedMullerCode (ZMod 2) 1 s := by
    have h1_eq : (1 : (Fin s → ZMod 2) → ZMod 2) = fun β ↦ (0 : Fin s → ZMod 2) ⬝ᵥ β + 1 := by
      ext β; simp
    rw [h1_eq]
    exact affineForm_mem_reedMullerCode_one 0 1
  have hone_D : (1 : Ω → ZMod 2) ∈ D := ⟨⟨1, hone_rm1⟩, rfl⟩
  have hself_dot_zero : ∀ v ∈ D.euclideanDual, v ⬝ᵥ v = 0 := by
    intro v hv
    have h1v : (1 : Ω → ZMod 2) ⬝ᵥ v = 0 := Submodule.mem_euclideanDual.mp hv 1 hone_D
    calc v ⬝ᵥ v = (v * v) ⬝ᵥ (1 : Ω → ZMod 2) := by simp [dotProduct]
      _ = (1 : Ω → ZMod 2) ⬝ᵥ v := by rw [zmod2_mul_self_pi, dotProduct_comm]
      _ = 0 := h1v
  let u₁ : Ω → ZMod 2 := fun j ↦ K.row 1 j.1
  let u₂ : Ω → ZMod 2 := fun j ↦ K.row 2 j.1
  have hu_mem_dual : ∀ {i : Fin 3}, i ≠ 0 →
      (fun j : Ω ↦ K.row i j.1) ∈ D.euclideanDual := by
    intro i hi0
    rw [Submodule.mem_euclideanDual]
    rintro _ ⟨f, rfl⟩
    have hf_span : f.1 ∈ Submodule.span (ZMod 2)
        ((TauCeti.monomialFun (ZMod 2)) ''
          (TauCeti.reducedExponentsLE 2 1 s : Set (Fin s → ℕ))) := by
      let fp : (Fin s → ZMod 2) → ZMod 2 := f.1
      have hf2 : fp ∈ TauCeti.reedMullerCode (ZMod 2) 1 s := f.2
      rw [TauCeti.reedMullerCode_def, ZMod.card 2] at hf2
      exact hf2
    have hspan : ∀ p ∈ Submodule.span (ZMod 2)
        ((TauCeti.monomialFun (ZMod 2)) ''
          (TauCeti.reducedExponentsLE 2 1 s : Set (Fin s → ℕ))),
        (fun j : Ω ↦ p (S.col j.1)) ⬝ᵥ (fun j : Ω ↦ K.row i j.1) = 0 := by
      intro p hp
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by
          change (fun j : Ω ↦ x (S.col j.1) + y (S.col j.1)) ⬝ᵥ _ = 0
          rw [show (fun j : Ω ↦ x (S.col j.1) + y (S.col j.1)) =
            (fun j : Ω ↦ x (S.col j.1)) + (fun j : Ω ↦ y (S.col j.1)) from rfl,
            add_dotProduct, hx, hy, add_zero])
        (fun c x _ hx ↦ by
          change (fun j : Ω ↦ c • x (S.col j.1)) ⬝ᵥ _ = 0
          rw [show (fun j : Ω ↦ c • x (S.col j.1)) = c • (fun j : Ω ↦ x (S.col j.1)) from rfl,
            smul_dotProduct, hx, smul_zero]) hp
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨he_lt, he_sum⟩ := TauCeti.mem_reducedExponentsLE_iff.mp he
      rw [← Nat.cast_sum] at he_sum
      set T : Finset (Fin s) := Finset.univ.filter fun l ↦ e l = 1
      have he_T : ∀ l : Fin s, e l = if l ∈ T then 1 else 0 := by
        intro l; have hl := he_lt l
        by_cases h1 : e l = 1
        · simp [T, h1]
        · have h0 : e l = 0 := by omega
          simp [T, h0]
      have hTcard : T.card ≤ 1 := by
        have hs : ∑ l : Fin s, e l = T.card := by simp [he_T]
        omega
      rcases (by omega : T.card = 0 ∨ T.card = 1) with hc0 | hc1
      · have he0 : e = 0 := by
          ext l; rw [he_T l, Finset.card_eq_zero.mp hc0]; simp
        rw [he0, TauCeti.monomialFun_zero]
        change ∑ j : Ω, 1 * K.row i j.1 = 0
        simp only [one_mul]
        rw [hw_sum, TauCeti.dotProduct_eq_hammingNorm_mul]
        exact (even_hammingNorm_iff_zmod2 _).mp (hCH.k2 hi0.symm)
      · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hc1
        have hmon : ∀ β : Fin s → ZMod 2, TauCeti.monomialFun (ZMod 2) e β = β l := by
          intro β
          rw [TauCeti.monomialFun_apply, Finset.prod_eq_single l]
          · rw [he_T l, hl]; simp
          · intro l' _ hll'; rw [he_T l', hl]; simp [hll']
          · intro h; exact absurd (Finset.mem_univ l) h
        change ∑ j : Ω, TauCeti.monomialFun (ZMod 2) e (S.col j.1) * K.row i j.1 = 0
        have hsum_eq : (∑ j : Ω, TauCeti.monomialFun (ZMod 2) e (S.col j.1) * K.row i j.1) =
            ∑ j : Ω, (K.row i * S.row l) j.1 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hmon]; exact mul_comm _ _
        rw [hsum_eq, hw_sum, TauCeti.dotProduct_eq_hammingNorm_mul, ← mul_assoc]
        exact (even_hammingNorm_iff_zmod2 _).mp (hCH.ks2 hi0.symm l)
    exact hspan f.1 hf_span
  have hu₁_dual : u₁ ∈ D.euclideanDual := hu_mem_dual (by decide)
  have hu₂_dual : u₂ ∈ D.euclideanDual := hu_mem_dual (by decide)
  have hu₁₂_dot : u₁ ⬝ᵥ u₂ = 1 := by
    change ∑ j : Ω, (K.row 1 * K.row 2) j.1 = 1
    rw [hw_sum, TauCeti.dotProduct_eq_hammingNorm_mul, ← mul_assoc]
    exact (odd_hammingNorm_iff_zmod2 _).mp hCH.k3
  have hu₁_self : u₁ ⬝ᵥ u₁ = 0 := hself_dot_zero u₁ hu₁_dual
  have hu₂_self : u₂ ⬝ᵥ u₂ = 0 := hself_dot_zero u₂ hu₂_dual
  have hli_u : LinearIndependent (ZMod 2) ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv : c 0 • u₁ + c 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc0 : c 0 = 0 := by
      have hd := congrArg (· ⬝ᵥ u₂) hv
      simpa [add_dotProduct, smul_dotProduct, hu₁₂_dot, hu₂_self] using hd
    have hc1 : c 1 = 0 := by
      have hd := congrArg (· ⬝ᵥ u₁) hv
      simpa [add_dotProduct, smul_dotProduct, dotProduct_comm u₂ u₁, hu₁₂_dot, hu₁_self] using hd
    intro a; fin_cases a <;> assumption
  let W : Submodule (ZMod 2) (Ω → ZMod 2) := Submodule.span (ZMod 2) (Set.range ![u₁, u₂])
  have hfinW : Module.finrank (ZMod 2) W = 2 := by
    simpa [W] using finrank_span_eq_card hli_u
  have hdisj_DW : Disjoint D W := by
    rw [Submodule.disjoint_def]
    intro v hvD hvW
    change v ∈ Submodule.span (ZMod 2) (Set.range ![u₁, u₂]) at hvW
    rw [Submodule.mem_span_range_iff_exists_fun] at hvW
    obtain ⟨c, rfl⟩ := hvW
    have hexp : (∑ a : Fin 2, c a • ![u₁, u₂] a) = c 0 • u₁ + c 1 • u₂ := Fin.sum_univ_two _
    rw [hexp] at hvD ⊢
    have hv_u₂ : (c 0 • u₁ + c 1 • u₂) ⬝ᵥ u₂ = 0 := Submodule.mem_euclideanDual.mp hu₂_dual _ hvD
    have hv_u₁ : (c 0 • u₁ + c 1 • u₂) ⬝ᵥ u₁ = 0 := Submodule.mem_euclideanDual.mp hu₁_dual _ hvD
    have hc0 : c 0 = 0 := by
      simpa [add_dotProduct, smul_dotProduct, hu₁₂_dot, hu₂_self] using hv_u₂
    have hc1 : c 1 = 0 := by
      simpa [add_dotProduct, smul_dotProduct, dotProduct_comm u₂ u₁, hu₁₂_dot, hu₁_self] using hv_u₁
    simp [hc0, hc1]
  have hDW_le : D ⊔ W ≤ D.euclideanDual := by
    refine sup_le hD_selfOrtho (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    fin_cases a <;> assumption
  have hdim_bound : 2 * Module.finrank (ZMod 2) D + 2 ≤ Fintype.card Ω := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq D W
    rw [hdisj_DW.eq_bot, finrank_bot, add_zero, hfinW] at hsup
    have hle : Module.finrank (ZMod 2) ↥(D ⊔ W) ≤ Module.finrank (ZMod 2) D.euclideanDual :=
      Submodule.finrank_mono hDW_le
    have hdual_sum := Submodule.finrank_add_finrank_euclideanDual D
    omega
  set β₀ : Fin s → ZMod 2 := S.col j₀.1
  let U : Submodule (ZMod 2) (Fin s → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun j : Ω ↦ S.col j.1 - β₀)
  set r : ℕ := Module.finrank (ZMod 2) U
  have hr_le_s : r ≤ s := by
    simpa [r] using Submodule.finrank_le U
  let ψ : ((Fin s → ZMod 2) × ZMod 2) →ₗ[ZMod 2] (Ω → ZMod 2) :=
    { toFun := fun ab j ↦ ab.1 ⬝ᵥ S.col j.1 + ab.2
      map_add' := fun x y ↦ by ext j; simp [add_dotProduct]; ring
      map_smul' := fun c x ↦ by ext j; simp [smul_dotProduct]; ring }
  have hrange_le_D : LinearMap.range ψ ≤ D := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨⟨fun β ↦ a ⬝ᵥ β + b, affineForm_mem_reedMullerCode_one a b⟩, rfl⟩
  have hker_equiv : Nonempty (U.euclideanDual ≃ₗ[ZMod 2] LinearMap.ker ψ) := by
    have hmem_ker : ∀ a : Fin s → ZMod 2, ∀ b : ZMod 2,
        (a, b) ∈ LinearMap.ker ψ ↔ a ∈ U.euclideanDual ∧ b = a ⬝ᵥ β₀ := by
      intro a b
      rw [LinearMap.mem_ker, funext_iff, Submodule.mem_euclideanDual_span]
      constructor
      · intro h
        have hb0 : a ⬝ᵥ β₀ + b = 0 := h j₀
        have hb_eq : b = a ⬝ᵥ β₀ :=
          (by decide : ∀ x y : ZMod 2, x + y = 0 → y = x) (a ⬝ᵥ β₀) b hb0
        refine ⟨?_, hb_eq⟩
        rintro _ ⟨j, rfl⟩
        have hj : a ⬝ᵥ S.col j.1 + b = 0 := h j
        rw [dotProduct_comm, dotProduct_sub]
        exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x - y = 0) _ _ (hb_eq ▸ hj)
      · rintro ⟨ha, rfl⟩ j
        have hj : (S.col j.1 - β₀) ⬝ᵥ a = 0 := ha ⟨j, rfl⟩
        rw [dotProduct_comm, dotProduct_sub] at hj
        change a ⬝ᵥ S.col j.1 + a ⬝ᵥ β₀ = 0
        exact (by decide : ∀ x y : ZMod 2, x - y = 0 → x + y = 0) _ _ hj
    refine ⟨{
      toFun := fun a ↦ ⟨(a.1, a.1 ⬝ᵥ β₀), (hmem_ker a.1 (a.1 ⬝ᵥ β₀)).mpr ⟨a.2, rfl⟩⟩
      map_add' := fun a₁ a₂ ↦ Subtype.ext (Prod.ext rfl (add_dotProduct a₁.1 a₂.1 β₀))
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext rfl (smul_dotProduct c a.1 β₀))
      invFun := fun x ↦ ⟨x.1.1, ((hmem_ker x.1.1 x.1.2).mp x.2).1⟩
      left_inv := fun a ↦ Subtype.ext rfl
      right_inv := fun x ↦ Subtype.ext (Prod.ext rfl ((hmem_ker x.1.1 x.1.2).mp x.2).2.symm) }⟩
  obtain ⟨eKer⟩ := hker_equiv
  have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker ψ) = s - r := by
    rw [← eKer.finrank_eq]
    have hu := Submodule.finrank_add_finrank_euclideanDual U
    rw [Fintype.card_fin] at hu
    omega
  have hr_plus_one_le_D : r + 1 ≤ Module.finrank (ZMod 2) D := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self, hfin_ker] at hrn
    have hmono := Submodule.finrank_mono hrange_le_D
    omega
  have hlow : 2 * r + 4 ≤ Fintype.card Ω := by omega
  let φ : (Fin r → ZMod 2) ≃ₗ[ZMod 2] U :=
    LinearEquiv.ofFinrankEq (Fin r → ZMod 2) U (by simp [r])
  let toZ : Ω → (Fin r → ZMod 2) :=
    fun j ↦ φ.symm ⟨S.col j.1 - β₀, Submodule.subset_span ⟨j, rfl⟩⟩
  have htoZ_inj : Function.Injective toZ := by
    intro j₁ j₂ h
    have hsub := congrArg (fun u : U ↦ u.1 + β₀) (φ.symm.injective h)
    dsimp at hsub
    rw [sub_add_cancel, sub_add_cancel] at hsub
    exact Subtype.ext (hinj hsub)
  have hcard_le_pow : Fintype.card Ω ≤ 2 ^ r := by
    calc Fintype.card Ω ≤ Fintype.card (Fin r → ZMod 2) := Fintype.card_le_of_injective toZ htoZ_inj
      _ = 2 ^ r := by simp [ZMod.card]
  by_cases hr6 : 6 ≤ r
  · omega
  · have hr45 : r = 4 ∨ r = 5 := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
        h0 | h1 | h2 | h3 | h4 | h5
      · rw [h0] at hcard_le_pow hlow; omega
      · rw [h1] at hcard_le_pow hlow; omega
      · rw [h2] at hcard_le_pow hlow; omega
      · rw [h3] at hcard_le_pow hlow; omega
      · exact Or.inl h4
      · exact Or.inr h5
    obtain ⟨Q_sub, hUQ⟩ := Submodule.exists_isCompl U
    let eUQ : (U × Q_sub) ≃ₗ[ZMod 2] (Fin s → ZMod 2) := Submodule.prodEquivOfIsCompl U Q_sub hUQ
    let π : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
      φ.symm.toLinearMap ∘ₗ LinearMap.fst (ZMod 2) U Q_sub ∘ₗ eUQ.symm.toLinearMap
    have hπ_apply : ∀ u : U, π u.1 = φ.symm u := by
      intro u
      have hu_eq : eUQ (u, 0) = u.1 := by
        change (U.subtype.coprod Q_sub.subtype) (u, 0) = u.1
        simp
      have hsym : eUQ.symm u.1 = (u, 0) := eUQ.symm_apply_eq.mpr hu_eq.symm
      change φ.symm (LinearMap.fst (ZMod 2) U Q_sub (eUQ.symm u.1)) = φ.symm u
      rw [hsym, LinearMap.fst_apply]
    let g : (Fin s → ZMod 2) → (Fin r → ZMod 2) := fun β ↦ π (β - β₀)
    have hg_col : ∀ j : Ω, g (S.col j.1) = toZ j :=
      fun j ↦ hπ_apply ⟨S.col j.1 - β₀, Submodule.subset_span ⟨j, rfl⟩⟩
    have hg_coord_rm1 : ∀ a : Fin r,
        (fun β : Fin s → ZMod 2 ↦ g β a) ∈ TauCeti.reedMullerCode (ZMod 2) 1 s := by
      intro a
      let c_vec : Fin s → ZMod 2 := fun l ↦ π (Pi.single l 1) a
      have heq : (fun β : Fin s → ZMod 2 ↦ g β a) = fun β ↦ c_vec ⬝ᵥ β + (-π β₀ a) := by
        ext β
        have hβ : β = ∑ l : Fin s, β l • (Pi.single l 1 : Fin s → ZMod 2) := by
          ext l; simp [Finset.sum_apply, Pi.single_apply]
        have hlin : π β a = c_vec ⬝ᵥ β := by
          have hmap : π β = ∑ l : Fin s, β l • π (Pi.single l 1) := by
            conv_lhs => rw [hβ, map_sum]
            refine Finset.sum_congr rfl fun l _ ↦ map_smul π (β l) _
          rw [hmap, Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, mul_comm]
        change π (β - β₀) a = c_vec ⬝ᵥ β + (-π β₀ a)
        rw [map_sub, Pi.sub_apply, hlin, sub_eq_add_neg]
      rw [heq]
      exact affineForm_mem_reedMullerCode_one c_vec (-π β₀ a)
    set χ₀ : (Fin r → ZMod 2) → ZMod 2 := TauCeti.flatIndicator (ZMod 2) (Set.range toZ)
    have hχ₀_norm : hammingNorm χ₀ = Fintype.card Ω := by
      rw [TauCeti.hammingNorm_flatIndicator, Set.ncard_range_of_injective htoZ_inj,
        Nat.card_eq_fintype_card]
    have hχ₀_dual : χ₀ ∈ (TauCeti.reedMullerCode (ZMod 2) 2 r).euclideanDual := by
      rw [TauCeti.reedMullerCode_def, ZMod.card 2, Submodule.mem_euclideanDual_span]
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨he_lt, he_sum⟩ := TauCeti.mem_reducedExponentsLE_iff.mp he
      rw [← Nat.cast_sum] at he_sum
      set T : Finset (Fin r) := Finset.univ.filter fun a ↦ e a = 1
      have he_T : ∀ a : Fin r, e a = if a ∈ T then 1 else 0 := by
        intro a; have ha := he_lt a
        by_cases h1 : e a = 1
        · simp [T, h1]
        · have h0 : e a = 0 := by omega
          simp [T, h0]
      have hTcard : T.card ≤ 2 := by
        have hs : ∑ a : Fin r, e a = T.card := by simp [he_T]
        omega
      have hmon_eq : ∀ z : Fin r → ZMod 2,
          TauCeti.monomialFun (ZMod 2) e z = ∏ a ∈ T, z a := by
        intro z
        rw [TauCeti.monomialFun_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun a : Fin r ↦ a ∈ T)]
        have hp1 : (∏ a ∈ Finset.univ.filter (fun a ↦ a ∈ T), z a ^ e a) = ∏ a ∈ T, z a := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.prod_congr rfl fun a ha ↦ by simp [he_T a, ha]
        have hp0 : (∏ a ∈ Finset.univ.filter (fun a ↦ a ∉ T), z a ^ e a) = 1 :=
          Finset.prod_eq_one fun a ha ↦ by
            have hnot : a ∉ T := (Finset.mem_filter.mp ha).2
            simp [he_T a, hnot]
        rw [hp1, hp0, mul_one]
      have hpull_rm2 : (fun β : Fin s → ZMod 2 ↦ TauCeti.monomialFun (ZMod 2) e (g β)) ∈
          TauCeti.reedMullerCode (ZMod 2) 2 s := by
        have hp_eq : (fun β : Fin s → ZMod 2 ↦ TauCeti.monomialFun (ZMod 2) e (g β)) =
            fun β ↦ ∏ a ∈ T, g β a := funext fun β ↦ hmon_eq (g β)
        rw [hp_eq]
        rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2) with hc0 | hc1 | hc2
        · rw [Finset.card_eq_zero.mp hc0]
          change (1 : (Fin s → ZMod 2) → ZMod 2) ∈ TauCeti.reedMullerCode (ZMod 2) 2 s
          exact TauCeti.reedMullerCode_mono (ZMod 2) (by decide : (1 : ℤ) ≤ 2) s hone_rm1
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
          rw [ha]
          simpa using TauCeti.reedMullerCode_mono (ZMod 2) (by decide : (1 : ℤ) ≤ 2) s
            (hg_coord_rm1 a)
        · obtain ⟨a, b, hab, habT⟩ := Finset.card_eq_two.mp hc2
          rw [habT]
          have hprod_ab : (fun β : Fin s → ZMod 2 ↦ ∏ x ∈ ({a, b} : Finset (Fin r)), g β x) =
              (fun β ↦ g β a) * (fun β ↦ g β b) := by
            ext β; simp [Finset.prod_pair hab]
          rw [hprod_ab]
          exact mul_mem_reedMullerCode_nat (r₁ := 1) (r₂ := 1) (hg_coord_rm1 a) (hg_coord_rm1 b)
      have hdot_eq : TauCeti.monomialFun (ZMod 2) e ⬝ᵥ χ₀ =
          ∑ j : Ω, TauCeti.monomialFun (ZMod 2) e (toZ j) := by
        let emb : Ω ↪ (Fin r → ZMod 2) := ⟨toZ, htoZ_inj⟩
        have hterm : ∀ z : Fin r → ZMod 2,
            TauCeti.monomialFun (ZMod 2) e z * χ₀ z =
              if z ∈ Finset.univ.map emb then TauCeti.monomialFun (ZMod 2) e z else 0 := by
          intro z
          by_cases hz : z ∈ Set.range toZ
          · have hm : z ∈ Finset.univ.map emb := by
              rcases hz with ⟨j, rfl⟩
              exact Finset.mem_map_of_mem emb (Finset.mem_univ j)
            have hchi1 : χ₀ z = 1 := TauCeti.flatIndicator_of_mem hz
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hchi1, mul_one]
          · have hm : z ∉ Finset.univ.map emb := fun h ↦ hz (by
              rcases Finset.mem_map.mp h with ⟨j, _, rfl⟩
              exact ⟨j, rfl⟩)
            have hchi0 : χ₀ z = 0 := TauCeti.flatIndicator_of_notMem hz
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), hchi0, mul_zero]
        rw [dotProduct, Finset.sum_congr rfl fun z _ ↦ hterm z, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_map]
        rfl
      rw [hdot_eq]
      have hsum_pull : (∑ j : Ω, TauCeti.monomialFun (ZMod 2) e (toZ j)) =
          ∑ j : Ω, evSupport S (fun β ↦ TauCeti.monomialFun (ZMod 2) e (g β)) j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [hg_col j]
      have hmem_map : evSupport S (fun β ↦ TauCeti.monomialFun (ZMod 2) e (g β)) ∈
          (TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S) :=
        ⟨_, hpull_rm2, rfl⟩
      have hw_dual : w ∈
          ((TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S)).euclideanDual := by
        rw [← labelCandSubspace_def]; exact hw_cand
      rw [hsum_pull, hw_sum, dotProduct_comm]
      exact Submodule.mem_euclideanDual.mp hw_dual _ hmem_map
    have hpullback_dual : ∀ {m : ℕ} (hm : r = m),
        ∃ χm : (Fin m → ZMod 2) → ZMod 2,
          hammingNorm χm = Fintype.card Ω ∧
          χm ∈ (TauCeti.reedMullerCode (ZMod 2) 2 m).euclideanDual := by
      rintro m rfl
      exact ⟨χ₀, hχ₀_norm, hχ₀_dual⟩
    rcases hr45 with hr4 | hr5
    · obtain ⟨χ4, hχ4_norm, hχ4_dual⟩ := hpullback_dual hr4
      have hdual4 : (TauCeti.reedMullerCode (ZMod 2) 2 4).euclideanDual =
          TauCeti.reedMullerCode (ZMod 2) 1 4 := by
        rw [TauCeti.euclideanDual_reedMullerCode, ZMod.card 2]; norm_num
      rw [hdual4] at hχ4_dual
      have hone4 : (1 : (Fin 4 → ZMod 2) → ZMod 2) ∈ TauCeti.reedMullerCode (ZMod 2) 1 4 := by
        have h1_eq : (1 : (Fin 4 → ZMod 2) → ZMod 2) =
            fun β ↦ (0 : Fin 4 → ZMod 2) ⬝ᵥ β + 1 := by ext β; simp
        rw [h1_eq]; exact affineForm_mem_reedMullerCode_one 0 1
      have hadd_mem : 1 + χ4 ∈ TauCeti.reedMullerCode (ZMod 2) 1 4 :=
        Submodule.add_mem _ hone4 hχ4_dual
      have h16_sum : hammingNorm (1 + χ4) + hammingNorm χ4 = 16 := by
        have hid := hammingNorm_add_add_two_mul_mul (1 : (Fin 4 → ZMod 2) → ZMod 2) χ4
        have h1_norm : hammingNorm (1 : (Fin 4 → ZMod 2) → ZMod 2) = 16 := by
          simp [hammingNorm, ZMod.card]
        rw [one_mul, h1_norm] at hid
        omega
      have hzero : 1 + χ4 = 0 := by
        by_contra hne
        have hmin := TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two
          (by decide : 1 ≤ 4) hadd_mem hne
        omega
      rw [hzero, hammingNorm_zero, zero_add] at h16_sum
      omega
    · obtain ⟨χ5, hχ5_norm, hχ5_dual⟩ := hpullback_dual hr5
      have hdual5 : (TauCeti.reedMullerCode (ZMod 2) 2 5).euclideanDual =
          TauCeti.reedMullerCode (ZMod 2) 2 5 := by
        rw [TauCeti.euclideanDual_reedMullerCode, ZMod.card 2]; norm_num
      rw [hdual5] at hχ5_dual
      have hdvd4 : 4 ∣ hammingNorm χ5 :=
        four_dvd_hammingNorm_of_mem_reedMullerCode_two_five hχ5_dual
      omega

/-- Every `X`-logical codeword `w ∈ (NestedCSSCode.ofStacked K S).xLogicals` of a
multiplicity-free CSS code satisfying the nine Campbell–Howard conditions has Hamming weight at
least `16`. -/
theorem sixteen_le_hammingNorm_of_mem_xLogicals {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hmf : IsMultiplicityFree K S)
    {w : ι → ZMod 2} (hw : w ∈ (NestedCSSCode.ofStacked K S).xLogicals) :
    16 ≤ hammingNorm w := by
  obtain ⟨K₁, hCH₁, hcode₁, hrow₁⟩ := exists_satisfiesCH_row_zero_eq_of_mem_xLogicals hCH hw
  have hmf₁ : IsMultiplicityFree K₁ S := by
    rw [isMultiplicityFree_iff_three_le_enatZDist, hcode₁]
    exact isMultiplicityFree_iff_three_le_enatZDist.mp hmf
  obtain ⟨U, hU⟩ := exists_projective_puncture hCH₁ hmf₁
  dsimp only at hU
  set K₂ := K₁.submatrix id (Subtype.val : U → ι)
  set S₂ := S.submatrix id (Subtype.val : U → ι)
  obtain ⟨I, _, hgenI, hliI⟩ := exists_rowBasis_submatrix S₂
  have hprops := rowBasis_submatrix_properties K₂ hgenI hliI
  have h16 : 16 ≤ hammingNorm (K₂.row 0) :=
    sixteen_le_hammingNorm_row_zero_of_projective (hprops.2.2.mpr hU.2.1)
      (hprops.2.1.mpr hU.1)
  have hle : hammingNorm (K₂.row 0) ≤ hammingNorm w := by
    rw [← hrow₁]
    exact hammingNorm_comp_le_of_injective Subtype.val_injective (K₁.row 0)
  exact le_trans h16 hle

/-- Every multiplicity-free CSS code `G = [K; S]` satisfying the nine Campbell–Howard conditions has
`X`-distance `16 ≤ (NestedCSSCode.ofStacked K S).xDist`. -/
theorem sixteen_le_xDist_of_satisfiesCH {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hmf : IsMultiplicityFree K S) :
    16 ≤ (NestedCSSCode.ofStacked K S).xDist :=
  (NestedCSSCode.le_xDist_iff (c₂_lt_c₁_of_satisfiesCH hCH)).mpr
    fun _ hw ↦ sixteen_le_hammingNorm_of_mem_xLogicals hCH hmf hw

/-- `3 ≤ zDist` variant of `sixteen_le_xDist_of_satisfiesCH`. -/
theorem sixteen_le_xDist_of_satisfiesCH_of_three_le_zDist {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hz : 3 ≤ (NestedCSSCode.ofStacked K S).zDist) :
    16 ≤ (NestedCSSCode.ofStacked K S).xDist :=
  sixteen_le_xDist_of_satisfiesCH hCH
    ((isMultiplicityFree_iff_three_le_zDist (c₂_lt_c₁_of_satisfiesCH hCH)).mpr hz)

/-- Extended `enatXDist` form of `sixteen_le_xDist_of_satisfiesCH`. -/
theorem sixteen_le_enatXDist_of_satisfiesCH {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hmf : IsMultiplicityFree K S) :
    (16 : ℕ∞) ≤ (NestedCSSCode.ofStacked K S).enatXDist :=
  NestedCSSCode.coe_le_enatXDist_iff.mpr
    fun _ hw ↦ sixteen_le_hammingNorm_of_mem_xLogicals hCH hmf hw

end Papers.arxiv_2610_09341
