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

public import Papers.arxiv_2610_09341.ProjectiveAndXDist
public import Papers.arxiv_2610_09341.SupportSpectrum

/-!
# Stabilizer-Rank Reduction, Hyperplane Reduction, and Length Lower Bound (`n ≥ 39`)

Formalizes Section 4.2 (`\label{sec:exp-floor-sub}`) and Appendices D.2.4, D.3, and D.4
(`sections/expedited_appendix_artifacts.tex`) of Lu and Brown (`arXiv:2610.09341v2`), using
standard Lean axioms:

1. **First-moment length bound (`32 ≤ n`) and stabilizer-rank lower bound (`6 ≤ s`)**
   (`\label{prop:exp-lb}`, `\label{app:exp-s5}`, `\label{eq:exp-s5-label-dimension}`):
   averaging `16 ≤ hammingNorm (K.row 0 + u)` over the coset `K.row 0 + S.generatedBy` yields
   `32 ≤ Fintype.card ι` for every projective CH code, forcing `6 ≤ xStabRank` for every
   multiplicity-free (`3 ≤ zDist`) CH code; together with `dim V_P = 15` on `𝔽₂⁵ \ {0}`.
2. **Stabilizer-rank projection, counting reduction, and hyperplane reductions**
   (`\label{eq:exp-labeldiff}`, `\label{lem:exp-projection}`, `\label{eq:exp-projection-zero}`,
   `\label{eq:exp-projection-equal}`, `\label{lem:exp-levelred}`, `\label{eq:exp-levelred-count}`,
   `\label{cor:exp-hyperplane-reduction}`, `\label{eq:exp-hyperplane-proper-map}`,
   `\label{eq:exp-rank6-hyperplane-reduction}`): deleting one independent stabilizer row via
   `projVec`, double-counting `{v ≠ 0 | 2 ≤ |Δ_v|} ≤ ⌊C(n, 2) / 2⌋`, and exact length/rank
   preservation (`n` or `n - 1`) for hyperplane-supported stabilizer matrices.
3. **Second-moment bound and overall length lower bound `39 ≤ n`** (`\label{thm:exp-floor38}`):
   appending the all-ones stabilizer row on even-length projective CH codes gives
   `16 ≤ X(u) ≤ n' - 16`, whose exact first and second moments force `n'² - 65 n' + 1024 ≥ 0`
   and hence `39 ≤ n'`; odd-length projective codes with `n' ≤ 38` translate via `translatedSupport`
   to even-length projective CH codes of length `n' + 1 ≤ 38`, giving a contradiction; puncturing
   arbitrary multiplicity-free (`3 ≤ zDist`) CH codes establishes `39 ≤ Fintype.card ι`.

## Main declarations

* `Papers.«arxiv-2610.09341».thirty_two_le_card_of_isProjective`,
  `Papers.«arxiv-2610.09341».finrank_labelCandSubspace_s5`,
  `Papers.«arxiv-2610.09341».six_le_xStabRank_of_satisfiesCH`,
  `Papers.«arxiv-2610.09341».six_le_xStabRank_of_satisfiesCH_of_three_le_zDist`.
* `Papers.«arxiv-2610.09341».labelDiffSet`,
  `Papers.«arxiv-2610.09341».projVec`,
  `Papers.«arxiv-2610.09341».projectedK`,
  `Papers.«arxiv-2610.09341».projectedS`,
  `Papers.«arxiv-2610.09341».projection_properties`,
  `Papers.«arxiv-2610.09341».exists_projective_reduction_of_projection`,
  `Papers.«arxiv-2610.09341».card_two_le_ncard_labelDiffSet_le`,
  `Papers.«arxiv-2610.09341».exists_rank_reduction_of_card_lt`,
  `Papers.«arxiv-2610.09341».exists_hyperplane_reduction`.
* `Papers.«arxiv-2610.09341».thirty_nine_le_card_of_isProjective_of_even`,
  `Papers.«arxiv-2610.09341».thirty_nine_le_card_of_isProjective`,
  `Papers.«arxiv-2610.09341».thirty_nine_le_card_of_satisfiesCH`,
  `Papers.«arxiv-2610.09341».thirty_nine_le_card_of_satisfiesCH_of_three_le_zDist`,
  `Papers.«arxiv-2610.09341».thirty_nine_le_card_of_satisfiesCH_of_three_le_enatZDist`,
  `Papers.«arxiv-2610.09341».thirty_nine_le_card_of_cssCode_of_satisfiesCH`.

## Source correspondence

* `arXiv:2610.09341v2`:
  * Section 4.2 (`sections/expedited_minimality.tex`, `\label{sec:exp-floor-sub}`):
    `\label{prop:exp-lb}`, `\label{lem:exp-levelred}`, `\label{thm:exp-floor38}`.
  * Appendices D.2.4, D.3, and D.4 (`sections/expedited_appendix_artifacts.tex`):
    `\label{app:exp-s5}`, `\label{eq:exp-s5-label-dimension}`, `\label{eq:exp-levelred-kernel}`,
    `\label{eq:exp-levelred-full-map}`, `\label{eq:exp-levelred-full-kernel}`,
    `\label{eq:exp-labeldiff}`, `\label{lem:exp-projection}`, `\label{eq:exp-projection-zero}`,
    `\label{eq:exp-projection-equal}`, `\label{eq:exp-levelred-count}`,
    `\label{cor:exp-hyperplane-reduction}`, `\label{eq:exp-hyperplane-proper-map}`,
    `\label{eq:exp-rank6-hyperplane-reduction}`.
-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. First-moment length bound (`32 ≤ n`), `dim V_P = 15`, and Proposition 4.3 -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_ne_zero_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact absurd rfl hx
  · rfl

private lemma zmod2_add_self {α : Type*} (v : α → ZMod 2) : v + v = 0 := by
  ext x; exact (by decide : ∀ b : ZMod 2, b + b = 0) (v x)

private lemma zmod2_sub_eq_add {α : Type*} (u v : α → ZMod 2) : u - v = u + v := by
  ext x; exact (by decide : ∀ a b : ZMod 2, a - b = a + b) (u x) (v x)

private lemma zmod2_add_eq_zero_iff {α : Type*} (u v : α → ZMod 2) : u + v = 0 ↔ u = v := by
  rw [← zmod2_sub_eq_add, sub_eq_zero]

private lemma row_mem_generatedBy {σ ι : Type*} [Fintype σ] (S : Matrix σ ι (ZMod 2)) (l : σ) :
    S.row l ∈ S.generatedBy := by
  classical
  refine Matrix.mem_generatedBy_iff.mpr ⟨Pi.single l 1, ?_⟩
  ext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

private lemma coset_row_zero_mem_xLogicals {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S)
    {u : ι → ZMod 2} (hu : u ∈ S.generatedBy) :
    K.row 0 + u ∈ (NestedCSSCode.ofStacked K S).xLogicals := by
  classical
  rw [NestedCSSCode.mem_xLogicals_iff, NestedCSSCode.mem_ofStacked_c₁_iff,
    NestedCSSCode.ofStacked_c₂]
  obtain ⟨y, rfl⟩ := Matrix.mem_generatedBy_iff.mp hu
  refine ⟨⟨Pi.single 0 1, y, ?_⟩, fun hmem ↦ ?_⟩
  · ext j; simp [Matrix.vecMul, dotProduct]
  · have hK0 : K.row 0 ∈ S.generatedBy := by
      have hsub := S.generatedBy.sub_mem hmem (Matrix.mem_generatedBy_iff.mpr ⟨y, rfl⟩)
      simpa using hsub
    have hvec : (Pi.single 0 (1 : ZMod 2)) ᵥ* K ∈ S.generatedBy := by
      simpa [Matrix.vecMul, dotProduct] using hK0
    have h0 := congrFun (hCH.eq_zero_of_vecMul_mem_generatedBy hvec) 0
    simp at h0

private def bitInd (b : ZMod 2) : ℕ :=
  if b ≠ 0 then 1 else 0

private lemma hammingNorm_eq_sum_bitInd {ι : Type*} [Fintype ι] (w : ι → ZMod 2) :
    hammingNorm w = ∑ j : ι, bitInd (w j) := by
  simp [hammingNorm, bitInd, Finset.card_filter]

private lemma bitInd_pair_shift_sum (a : ZMod 2) : bitInd a + bitInd (a + 1) = 1 := by
  revert a; decide

private lemma card_generatedBy_eq_two_pow_finrank {ι σ : Type*} [Fintype σ]
    (S : Matrix σ ι (ZMod 2)) [Fintype S.generatedBy] :
    Fintype.card S.generatedBy = 2 ^ Module.finrank (ZMod 2) S.generatedBy := by
  let e : (Fin (Module.finrank (ZMod 2) S.generatedBy) → ZMod 2) ≃ₗ[ZMod 2] S.generatedBy :=
    LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun (ZMod 2))
  rw [← Fintype.card_congr e.toEquiv, Fintype.card_pi]
  simp [ZMod.card]

private lemma two_mul_sum_bitInd_coset {ι σ : Type*} [Fintype σ]
    {S : Matrix σ ι (ZMod 2)} (hne : ∀ j : ι, S.col j ≠ 0) [Fintype S.generatedBy]
    (w₀ : ι → ZMod 2) (j : ι) :
    2 * ∑ u : S.generatedBy, bitInd ((w₀ + u.1) j) = Fintype.card S.generatedBy := by
  obtain ⟨l, hlj⟩ := Function.ne_iff.mp (hne j)
  have hS1 : S l j = 1 := zmod2_ne_zero_eq_one hlj
  let u₀ : S.generatedBy := ⟨S.row l, row_mem_generatedBy S l⟩
  have hshift :
      (∑ u : S.generatedBy, bitInd ((w₀ + (u + u₀).1) j)) =
        ∑ u : S.generatedBy, bitInd ((w₀ + u.1) j) :=
    Equiv.sum_comp (Equiv.addRight u₀) fun u ↦ bitInd ((w₀ + u.1) j)
  have hpair : ∀ u : S.generatedBy,
      bitInd ((w₀ + u.1) j) + bitInd ((w₀ + (u + u₀).1) j) = 1 := fun u ↦ by
    have heq : (w₀ + (u + u₀).1) j = (w₀ + u.1) j + 1 := by
      change w₀ j + (u.1 j + S l j) = (w₀ j + u.1 j) + 1
      rw [hS1, add_assoc]
    rw [heq]
    exact bitInd_pair_shift_sum ((w₀ + u.1) j)
  calc 2 * ∑ u : S.generatedBy, bitInd ((w₀ + u.1) j)
      = (∑ u : S.generatedBy, bitInd ((w₀ + u.1) j)) +
          ∑ u : S.generatedBy, bitInd ((w₀ + u.1) j) := two_mul _
    _ = (∑ u : S.generatedBy, bitInd ((w₀ + u.1) j)) +
          ∑ u : S.generatedBy, bitInd ((w₀ + (u + u₀).1) j) := by rw [← hshift]
    _ = ∑ u : S.generatedBy, (bitInd ((w₀ + u.1) j) + bitInd ((w₀ + (u + u₀).1) j)) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ _u : S.generatedBy, 1 := Finset.sum_congr rfl fun u _ ↦ hpair u
    _ = Fintype.card S.generatedBy := by simp

/-- First-moment identity on `K.row 0 + S.generatedBy` when every stabilizer column is nonzero:
`2 * ∑_{u ∈ S.generatedBy} |K.row 0 + u| = |ι| * 2 ^ finrank S.generatedBy`. -/
theorem two_mul_sum_hammingNorm_coset {ι σ : Type*} [Fintype ι] [Fintype σ]
    {S : Matrix σ ι (ZMod 2)} (hne : ∀ j : ι, S.col j ≠ 0) [Fintype S.generatedBy]
    (w₀ : ι → ZMod 2) :
    2 * ∑ u : S.generatedBy, hammingNorm (w₀ + u.1) =
      Fintype.card ι * 2 ^ Module.finrank (ZMod 2) S.generatedBy := by
  simp_rw [hammingNorm_eq_sum_bitInd]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [two_mul_sum_bitInd_coset hne w₀]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_generatedBy_eq_two_pow_finrank]

/-- **First-moment length lower bound**: every projective binary CSS code satisfying the nine
Campbell–Howard conditions has block length `32 ≤ Fintype.card ι`. -/
theorem thirty_two_le_card_of_isProjective {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hproj : S.generatedBy.IsProjective) :
    32 ≤ Fintype.card ι := by
  classical
  have hne : ∀ j : ι, S.col j ≠ 0 := (isProjective_generatedBy_iff.mp hproj).1
  have hmf : IsMultiplicityFree K S := isMultiplicityFree_of_isProjective K hproj
  have h16 : ∀ u : S.generatedBy, 16 ≤ hammingNorm (K.row 0 + u.1) := fun u ↦
    sixteen_le_hammingNorm_of_mem_xLogicals hCH hmf (coset_row_zero_mem_xLogicals hCH u.2)
  have hsum_ge : 16 * Fintype.card S.generatedBy ≤
      ∑ u : S.generatedBy, hammingNorm (K.row 0 + u.1) := by
    calc 16 * Fintype.card S.generatedBy
        = ∑ _u : S.generatedBy, 16 := by simp [mul_comm]
      _ ≤ ∑ u : S.generatedBy, hammingNorm (K.row 0 + u.1) :=
        Finset.sum_le_sum fun u _ ↦ h16 u
  have hmom := two_mul_sum_hammingNorm_coset hne (K.row 0)
  rw [card_generatedBy_eq_two_pow_finrank] at hsum_ge
  have hmul : 32 * 2 ^ Module.finrank (ZMod 2) S.generatedBy ≤
      Fintype.card ι * 2 ^ Module.finrank (ZMod 2) S.generatedBy := by
    omega
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide) _)

private lemma finrank_reedMullerCode_zmod_two_two_five :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 2 5) = 16 := by
  rw [TauCeti.finrank_reedMullerCode, ZMod.card]
  have hbij :
      ((TauCeti.reducedExponents 2 5).filter fun i ↦ (∑ j : Fin 5, i j : ℤ) ≤ 2).card =
        ((Finset.univ : Finset (Fin 5)).powerset.filter fun T ↦ T.card ≤ 2).card := by
    refine Finset.card_bij (fun i _ ↦ Finset.univ.filter fun j : Fin 5 ↦ i j = 1)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun T hT ↦ ?_)
    · rw [Finset.mem_filter] at hi
      have hlt := TauCeti.mem_reducedExponents_iff.mp hi.1
      have hsum : (∑ j : Fin 5, i j) = (Finset.univ.filter fun j : Fin 5 ↦ i j = 1).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hlt j
        rcases (by omega : i j = 0 ∨ i j = 1) with h' | h' <;> simp [h']
      have hle : (∑ j : Fin 5, i j : ℤ) ≤ 2 := hi.2
      rw [← Nat.cast_sum] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by omega⟩
    · rw [Finset.mem_filter] at hi₁ hi₂
      have h1 := TauCeti.mem_reducedExponents_iff.mp hi₁.1
      have h2 := TauCeti.mem_reducedExponents_iff.mp hi₂.1
      ext j
      have hj : j ∈ (Finset.univ.filter fun j ↦ i₁ j = 1) ↔
          j ∈ (Finset.univ.filter fun j ↦ i₂ j = 1) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have ha := h1 j; have hb := h2 j
      omega
    · rw [Finset.mem_filter] at hT
      let i : Fin 5 → ℕ := fun j ↦ if j ∈ T then 1 else 0
      refine ⟨i, Finset.mem_filter.mpr ⟨TauCeti.mem_reducedExponents_iff.mpr fun j ↦ by
        simp only [i]; split_ifs <;> omega, ?_⟩, ?_⟩
      · have hsum : (∑ j : Fin 5, i j) = T.card := by simp [i]
        rw [← Nat.cast_sum, hsum]
        exact Int.ofNat_le.mpr hT.2
      · ext j; simp [i]
  rw [hbij]
  decide

/-- **Equation `\label{eq:exp-s5-label-dimension}`** (`\label{app:exp-s5}`): on the full
punctured space `P = 𝔽₂⁵ \ {0}`, the candidate logical-label subspace `V_P` has dimension `15`. -/
theorem finrank_labelCandSubspace_s5 :
    Module.finrank (ZMod 2)
      (labelCandSubspace (syndromeMatrix (Set.univ \ {0} : Set (Fin 5 → ZMod 2)))) = 15 := by
  let P : Set (Fin 5 → ZMod 2) := Set.univ \ {0}
  let S := syndromeMatrix P
  have hcardP : Fintype.card P = 31 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hd : P = Set.univ \ ({0} : Set (Fin 5 → ZMod 2)) := rfl
    rw [hd, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ, Nat.card_pi]
    simp [ZMod.card]
  let f := (evSupport S).domRestrict (TauCeti.reedMullerCode (ZMod 2) 2 5)
  have hker : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨g, hg⟩ hfg
    rw [LinearMap.mem_ker] at hfg
    rw [Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
    have hnz0 : ∀ β : Fin 5 → ZMod 2, β ≠ 0 → g β = 0 := fun β hβ ↦ by
      have hmem : β ∈ P := ⟨Set.mem_univ β, hβ⟩
      have hev := congrFun hfg ⟨β, hmem⟩
      simpa [f, S] using hev
    by_cases hg0 : g 0 = 0
    · ext β; by_cases hβ : β = 0
      · subst hβ; exact hg0
      · exact hnz0 β hβ
    · exfalso
      have h1 : g 0 = 1 := zmod2_ne_zero_eq_one hg0
      have heq : g = originIndicator 5 := by
        ext β; by_cases hβ : β = 0
        · subst hβ; simpa using h1
        · rw [hnz0 β hβ, originIndicator_of_ne_zero hβ]
      have hmono :=
        TauCeti.reedMullerCode_mono (ZMod 2) (by decide : (2 : ℤ) ≤ ((5 - 1 : ℕ) : ℤ)) 5
      exact originIndicator_notMem_reedMullerCode_pred (by decide : 1 ≤ 5) (heq ▸ hmono hg)
  have hrange : LinearMap.range f = (TauCeti.reedMullerCode (ZMod 2) 2 5).map (evSupport S) := by
    ext v; simp [f]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_bot, add_zero, finrank_reedMullerCode_zmod_two_two_five] at hrn
  rw [finrank_labelCandSubspace, hcardP]
  change 31 - Module.finrank (ZMod 2) ((TauCeti.reedMullerCode (ZMod 2) 2 5).map (evSupport S)) =
    15
  rw [hrn]

/-- **Proposition 4.3 (`\label{prop:exp-lb}`)**: every multiplicity-free CSS code `G = [K; S]`
satisfying the nine Campbell–Howard conditions has stabilizer rank `6 ≤ xStabRank`. -/
theorem six_le_xStabRank_of_satisfiesCH {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hmf : IsMultiplicityFree K S) :
    6 ≤ (NestedCSSCode.ofStacked K S).xStabRank := by
  obtain ⟨U, hU⟩ := exists_projective_puncture hCH hmf
  dsimp only at hU
  let K' := K.submatrix id (Subtype.val : U → ι)
  let S' := S.submatrix id (Subtype.val : U → ι)
  have h32 : 32 ≤ Fintype.card U := thirty_two_le_card_of_isProjective hU.2.1 hU.1
  obtain ⟨I, _, hgenI, hliI⟩ := exists_rowBasis_submatrix S'
  have hprops := rowBasis_submatrix_properties K' hgenI hliI
  let s' := Module.finrank (ZMod 2) S'.generatedBy
  have hproj₀ : (S'.submatrix I id).generatedBy.IsProjective := hprops.2.1.mpr hU.1
  obtain ⟨hnz, hinj⟩ := isProjective_generatedBy_iff.mp hproj₀
  let toNZ : U → TauCeti.NonzeroBitVec s' := fun j ↦ ⟨(S'.submatrix I id).col j, hnz j⟩
  have htoNZ_inj : Function.Injective toNZ := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have hle_pow : Fintype.card U ≤ 2 ^ s' - 1 := by
    calc Fintype.card U ≤ Fintype.card (TauCeti.NonzeroBitVec s') :=
          Fintype.card_le_of_injective toNZ htoNZ_inj
      _ = 2 ^ s' - 1 := TauCeti.card_nonzeroBitVec s'
  have h6 : 6 ≤ s' := by
    by_contra hlt
    have hpow : 2 ^ s' ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hs'_le : s' ≤ (NestedCSSCode.ofStacked K S).xStabRank := by
    have hle := hU.2.2.2.1
    rw [NestedCSSCode.xStabRank_def, NestedCSSCode.xStabRank_def, NestedCSSCode.ofStacked_c₂,
      NestedCSSCode.ofStacked_c₂] at hle
    rw [NestedCSSCode.xStabRank_def, NestedCSSCode.ofStacked_c₂]
    exact hle
  exact le_trans h6 hs'_le

/-- `3 ≤ zDist` version of **Proposition 4.3 (`\label{prop:exp-lb}`)**: every CH CSS code with
`3 ≤ (NestedCSSCode.ofStacked K S).zDist` has `6 ≤ (NestedCSSCode.ofStacked K S).xStabRank`. -/
theorem six_le_xStabRank_of_satisfiesCH_of_three_le_zDist {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hz : 3 ≤ (NestedCSSCode.ofStacked K S).zDist) :
    6 ≤ (NestedCSSCode.ofStacked K S).xStabRank :=
  six_le_xStabRank_of_satisfiesCH hCH
    ((isMultiplicityFree_iff_three_le_zDist
      ((NestedCSSCode.c₂_lt_c₁_iff_pos_logicalDim _).mpr (by rw [hCH.logicalDim_eq_three]; decide))
      ).mpr hz)

/-! ### 2. Stabilizer-rank projection, counting reduction, and hyperplane reductions (App. D.3) -/

/-- Label-difference set `Δ_v = {κ(β + v) + κ(β) | {β, β + v} ⊆ range S.col}`
(`\label{eq:exp-labeldiff}`). -/
def labelDiffSet {ι σ : Type*} (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2))
    (v : σ → ZMod 2) : Set (Fin 3 → ZMod 2) :=
  {δ : Fin 3 → ZMod 2 | ∃ j₁ j₂ : ι, S.col j₁ + S.col j₂ = v ∧ K.col j₁ + K.col j₂ = δ}

theorem labelDiffSet_def {ι σ : Type*} (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2))
    (v : σ → ZMod 2) :
    labelDiffSet K S v =
      {δ : Fin 3 → ZMod 2 | ∃ j₁ j₂ : ι, S.col j₁ + S.col j₂ = v ∧ K.col j₁ + K.col j₂ = δ} :=
  by rfl

@[simp]
theorem mem_labelDiffSet_iff {ι σ : Type*} {K : Matrix (Fin 3) ι (ZMod 2)}
    {S : Matrix σ ι (ZMod 2)} {v : σ → ZMod 2} {δ : Fin 3 → ZMod 2} :
    δ ∈ labelDiffSet K S v ↔
      ∃ j₁ j₂ : ι, S.col j₁ + S.col j₂ = v ∧ K.col j₁ + K.col j₂ = δ := by rfl

/-- Characterization of `labelDiffSet` via any label map `κ` agreeing with `K.col` on `S.col`
(`\label{eq:exp-labeldiff}`). -/
theorem mem_labelDiffSet_iff_labelMap {ι σ : Type*} {K : Matrix (Fin 3) ι (ZMod 2)}
    {S : Matrix σ ι (ZMod 2)} {κ : (σ → ZMod 2) → (Fin 3 → ZMod 2)}
    (hκ : ∀ j : ι, κ (S.col j) = K.col j) {v : σ → ZMod 2} {δ : Fin 3 → ZMod 2} :
    δ ∈ labelDiffSet K S v ↔
      ∃ β ∈ Set.range S.col, β + v ∈ Set.range S.col ∧ κ (β + v) + κ β = δ := by
  constructor
  · rintro ⟨j₁, j₂, hv, hδ⟩
    refine ⟨S.col j₁, ⟨j₁, rfl⟩, ⟨j₂, ?_⟩, ?_⟩
    · rw [← hv, ← add_assoc, zmod2_add_self, zero_add]
    · have hsum : S.col j₁ + v = S.col j₂ := by
        rw [← hv, ← add_assoc, zmod2_add_self, zero_add]
      rw [hsum, hκ j₂, hκ j₁, add_comm, hδ]
  · rintro ⟨_, ⟨j₁, rfl⟩, ⟨j₂, hj₂⟩, hδ⟩
    refine ⟨j₁, j₂, ?_, ?_⟩
    · calc S.col j₁ + S.col j₂ = S.col j₁ + (S.col j₁ + v) := by rw [hj₂]
        _ = v := by rw [← add_assoc, zmod2_add_self, zero_add]
    · rw [← hj₂, hκ j₂, hκ j₁, add_comm] at hδ
      exact hδ

/-- Coordinate-eliminating linear projection `π : 𝔽₂^{s+1} → 𝔽₂^s` sending
`β ↦ (β_l + v_l β_m)_{l ≠ m}` with kernel `{0, v}` when `v m = 1`
(`\label{eq:exp-levelred-kernel}`). -/
def projVec {s : ℕ} (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1))
    (β : Fin (s + 1) → ZMod 2) : Fin s → ZMod 2 :=
  fun l ↦ β (m.succAbove l) + v (m.succAbove l) * β m

theorem projVec_def {s : ℕ} (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1))
    (β : Fin (s + 1) → ZMod 2) :
    projVec v m β = fun l ↦ β (m.succAbove l) + v (m.succAbove l) * β m := by rfl

@[simp]
theorem projVec_apply {s : ℕ} (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1))
    (β : Fin (s + 1) → ZMod 2) (l : Fin s) :
    projVec v m β l = β (m.succAbove l) + v (m.succAbove l) * β m := by rfl

@[simp]
theorem projVec_zero {s : ℕ} (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1)) :
    projVec v m 0 = 0 := by
  ext l; simp

@[simp]
theorem projVec_add {s : ℕ} (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1))
    (β β' : Fin (s + 1) → ZMod 2) :
    projVec v m (β + β') = projVec v m β + projVec v m β' := by
  ext l; simp only [projVec_apply, Pi.add_apply]; ring

@[simp]
theorem projVec_smul {s : ℕ} (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1)) (c : ZMod 2)
    (β : Fin (s + 1) → ZMod 2) :
    projVec v m (c • β) = c • projVec v m β := by
  ext l; simp only [projVec_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Equation `\label{eq:exp-levelred-kernel}`**: when `v m = 1`, `ker (projVec v m) = {0, v}`. -/
theorem projVec_eq_zero_iff {s : ℕ} {v : Fin (s + 1) → ZMod 2} {m : Fin (s + 1)} (hvm : v m = 1)
    {β : Fin (s + 1) → ZMod 2} :
    projVec v m β = 0 ↔ β = 0 ∨ β = v := by
  constructor
  · intro h0
    have hcoeff : ∀ k : Fin (s + 1), β k = β m * v k := fun k ↦ by
      by_cases hk : k = m
      · subst hk; rw [hvm, mul_one]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
        have hl := congrFun h0 l
        rw [projVec_apply, Pi.zero_apply] at hl
        have hsum : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        rw [hsum _ _ hl, mul_comm]
    rcases zmod2_eq_zero_or_one (β m) with hm0 | hm1
    · left; ext k; rw [hcoeff k, hm0, zero_mul, Pi.zero_apply]
    · right; ext k; rw [hcoeff k, hm1, one_mul]
  · rintro (h0 | hv)
    · rw [h0]; exact projVec_zero v m
    · rw [hv]; ext l
      rw [projVec_apply, hvm, mul_one, Pi.zero_apply]
      exact (by decide : ∀ b : ZMod 2, b + b = 0) (v (m.succAbove l))

/-- Equal-projection characterization: when `v m = 1`,
`projVec v m β = projVec v m β' ↔ β = β' ∨ β + β' = v`. -/
theorem projVec_eq_iff {s : ℕ} {v : Fin (s + 1) → ZMod 2} {m : Fin (s + 1)} (hvm : v m = 1)
    {β β' : Fin (s + 1) → ZMod 2} :
    projVec v m β = projVec v m β' ↔ β = β' ∨ β + β' = v := by
  have hsub : projVec v m β = projVec v m β' ↔ projVec v m (β + β') = 0 := by
    rw [projVec_add, zmod2_add_eq_zero_iff]
  rw [hsub, projVec_eq_zero_iff hvm, zmod2_add_eq_zero_iff]

/-- Projected `3 × |ι|` logical row matrix `K'_i = K_i + δ_i S_m`
(`\label{eq:exp-levelred-full-map}`). -/
def projectedK {s : ℕ} {ι : Type*} (K : Matrix (Fin 3) ι (ZMod 2))
    (S : Matrix (Fin (s + 1)) ι (ZMod 2)) (m : Fin (s + 1)) (δ : Fin 3 → ZMod 2) :
    Matrix (Fin 3) ι (ZMod 2) :=
  Matrix.of fun i j ↦ K i j + δ i * S m j

theorem projectedK_def {s : ℕ} {ι : Type*} (K : Matrix (Fin 3) ι (ZMod 2))
    (S : Matrix (Fin (s + 1)) ι (ZMod 2)) (m : Fin (s + 1)) (δ : Fin 3 → ZMod 2) :
    projectedK K S m δ = Matrix.of fun i j ↦ K i j + δ i * S m j := by rfl

@[simp]
theorem projectedK_apply {s : ℕ} {ι : Type*} (K : Matrix (Fin 3) ι (ZMod 2))
    (S : Matrix (Fin (s + 1)) ι (ZMod 2)) (m : Fin (s + 1)) (δ : Fin 3 → ZMod 2)
    (i : Fin 3) (j : ι) :
    projectedK K S m δ i j = K i j + δ i * S m j := by rfl

@[simp]
theorem projectedK_row {s : ℕ} {ι : Type*} (K : Matrix (Fin 3) ι (ZMod 2))
    (S : Matrix (Fin (s + 1)) ι (ZMod 2)) (m : Fin (s + 1)) (δ : Fin 3 → ZMod 2) (i : Fin 3) :
    (projectedK K S m δ).row i = K.row i + δ i • S.row m := by
  ext j; simp

@[simp]
theorem projectedK_col {s : ℕ} {ι : Type*} (K : Matrix (Fin 3) ι (ZMod 2))
    (S : Matrix (Fin (s + 1)) ι (ZMod 2)) (m : Fin (s + 1)) (δ : Fin 3 → ZMod 2) (j : ι) :
    (projectedK K S m δ).col j = K.col j + S.col j m • δ := by
  ext i; simp [mul_comm]

/-- Projected `s × |ι|` stabilizer row matrix `S'_l = S_l + v_l S_m` (`l ≠ m`) with row `S_m`
deleted (`\label{eq:exp-levelred-full-map}`). -/
def projectedS {s : ℕ} {ι : Type*} (S : Matrix (Fin (s + 1)) ι (ZMod 2))
    (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1)) : Matrix (Fin s) ι (ZMod 2) :=
  Matrix.of fun l j ↦ S (m.succAbove l) j + v (m.succAbove l) * S m j

theorem projectedS_def {s : ℕ} {ι : Type*} (S : Matrix (Fin (s + 1)) ι (ZMod 2))
    (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1)) :
    projectedS S v m =
      Matrix.of fun l j ↦ S (m.succAbove l) j + v (m.succAbove l) * S m j := by rfl

@[simp]
theorem projectedS_apply {s : ℕ} {ι : Type*} (S : Matrix (Fin (s + 1)) ι (ZMod 2))
    (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1)) (l : Fin s) (j : ι) :
    projectedS S v m l j = S (m.succAbove l) j + v (m.succAbove l) * S m j := by rfl

@[simp]
theorem projectedS_row {s : ℕ} {ι : Type*} (S : Matrix (Fin (s + 1)) ι (ZMod 2))
    (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1)) (l : Fin s) :
    (projectedS S v m).row l = S.row (m.succAbove l) + v (m.succAbove l) • S.row m := by
  ext j; simp

@[simp]
theorem projectedS_col {s : ℕ} {ι : Type*} (S : Matrix (Fin (s + 1)) ι (ZMod 2))
    (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1)) (j : ι) :
    (projectedS S v m).col j = projVec v m (S.col j) := by
  ext l; simp

private lemma linearIndependent_projectedS_row {s : ℕ} {ι : Type*}
    {S : Matrix (Fin (s + 1)) ι (ZMod 2)} (hli : LinearIndependent (ZMod 2) S.row)
    (v : Fin (s + 1) → ZMod 2) (m : Fin (s + 1)) :
    LinearIndependent (ZMod 2) (projectedS S v m).row := by
  classical
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc l
  let e_succ : Fin s → (Fin (s + 1) → ZMod 2) := fun l' ↦ Pi.single (m.succAbove l') 1
  let e_m : Fin (s + 1) → ZMod 2 := Pi.single m 1
  let d : Fin (s + 1) → ZMod 2 :=
    (∑ l' : Fin s, c l' • e_succ l') + (∑ l' : Fin s, c l' * v (m.succAbove l')) • e_m
  have hsum : ∑ k : Fin (s + 1), d k • S.row k = 0 := by
    have hsplit : ∑ k : Fin (s + 1), d k • S.row k =
        ∑ l' : Fin s, c l' • (projectedS S v m).row l' := by
      simp_rw [d, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
      have hpart1 :
          (∑ k : Fin (s + 1), (∑ l' : Fin s, (c l' • e_succ l' k)) • S.row k) =
            ∑ l' : Fin s, c l' • S.row (m.succAbove l') := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [Finset.sum_eq_single (m.succAbove l')]
        · simp [e_succ]
        · intro k _ hk; simp [e_succ, Pi.single_eq_of_ne hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hpart2 :
          (∑ k : Fin (s + 1),
            (((∑ l' : Fin s, c l' * v (m.succAbove l')) • e_m k)) • S.row k) =
            ∑ l' : Fin s, c l' • (v (m.succAbove l') • S.row m) := by
        rw [Finset.sum_eq_single m]
        · simp [e_m, Finset.sum_smul, mul_smul]
        · intro k _ hk; simp [e_m, Pi.single_eq_of_ne hk]
        · intro hmem; exact absurd (Finset.mem_univ m) hmem
      rw [hpart1, hpart2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [projectedS_row, smul_add]
    rw [hsplit, hc]
  have hd0 := hli d hsum (m.succAbove l)
  have hd_val : d (m.succAbove l) = c l := by
    have hsm : (Pi.single m (1 : ZMod 2) : Fin (s + 1) → ZMod 2) (m.succAbove l) = 0 := by
      simp [Fin.succAbove_ne]
    simp only [d, e_m, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsm,
      mul_zero, add_zero]
    rw [Finset.sum_eq_single l]
    · simp [e_succ]
    · intro l' _ hne
      simp [e_succ, Pi.single_eq_of_ne (Fin.succAbove_right_injective.ne hne.symm)]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem
  exact hd_val ▸ hd0

/-- **Projection Lemma (`\label{lem:exp-projection}`, `\label{eq:exp-projection-zero}`,
`\label{eq:exp-projection-equal}`)**: projecting a full-rank projective CH generator matrix
`(K, S)` along `v ≠ 0` (`v m = 1`) and `δ` satisfying `(i) Δ_v ⊆ {δ}` and
`(ii) ∀ j, S.col j = v → K.col j = δ` preserves `SatisfiesCH`, `logicalDim = 3`,
`IsMultiplicityFree`, and `3 ≤ zDist`, reduces `xStabRank` to `s`, and satisfies the exact zero
and equal column characterizations. -/
theorem projection_properties {s : ℕ} {ι : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin (s + 1)) ι (ZMod 2)}
    (hrank : Module.finrank (ZMod 2) S.generatedBy = s + 1)
    (hproj : S.generatedBy.IsProjective) (hCH : SatisfiesCH K S)
    {v : Fin (s + 1) → ZMod 2} {m : Fin (s + 1)} (hvm : v m = 1) (δ : Fin 3 → ZMod 2)
    (hΔ : labelDiffSet K S v ⊆ {δ}) (hvK : ∀ j : ι, S.col j = v → K.col j = δ) :
    let K' := projectedK K S m δ
    let S' := projectedS S v m
    SatisfiesCH K' S' ∧
      (NestedCSSCode.ofStacked K' S').logicalDim = 3 ∧
      (NestedCSSCode.ofStacked K' S').xStabRank = s ∧
      IsMultiplicityFree K' S' ∧
      3 ≤ (NestedCSSCode.ofStacked K' S').zDist ∧
      (∀ j : ι, (Matrix.fromRows K' S').col j = 0 ↔ S.col j = v) ∧
      (∀ j j' : ι, j ≠ j' →
        ((Matrix.fromRows K' S').col j = (Matrix.fromRows K' S').col j' ↔
          S.col j + S.col j' = v)) := by
  classical
  intro K' S'
  obtain ⟨hnz, hinj⟩ := isProjective_generatedBy_iff.mp hproj
  have hCH' : SatisfiesCH K' S' := by
    refine hCH.of_row_ops (fun i ↦ ?_) (fun l ↦ ?_)
    · change (K.row i + δ i • S.row m) - K.row i ∈ S.generatedBy
      rw [add_sub_cancel_left]
      exact S.generatedBy.smul_mem _ (row_mem_generatedBy S m)
    · rw [projectedS_row]
      exact S.generatedBy.add_mem (row_mem_generatedBy S (m.succAbove l))
        (S.generatedBy.smul_mem _ (row_mem_generatedBy S m))
  have hliS : LinearIndependent (ZMod 2) S.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    change s + 1 = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range S.row))
    rw [← Matrix.generatedBy_eq_span_rows, hrank]
  have hliS' : LinearIndependent (ZMod 2) S'.row :=
    linearIndependent_projectedS_row hliS v m
  have hrank' : (NestedCSSCode.ofStacked K' S').xStabRank = s := by
    rw [NestedCSSCode.xStabRank_def, NestedCSSCode.ofStacked_c₂]
    simpa using (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      S'.isGeneratorMatrix_generatedBy hliS').symm
  have hzero_S' : ∀ j : ι, S'.col j = 0 ↔ S.col j = v := fun j ↦ by
    rw [projectedS_col, projVec_eq_zero_iff hvm]
    exact ⟨fun h ↦ h.resolve_left (hnz j), fun h ↦ Or.inr h⟩
  have heq_S' : ∀ j j' : ι, j ≠ j' → (S'.col j = S'.col j' ↔ S.col j + S.col j' = v) :=
    fun j j' hne ↦ by
    rw [projectedS_col, projectedS_col, projVec_eq_iff hvm]
    exact ⟨fun h ↦ h.resolve_left (fun heq ↦ hne (hinj heq)), fun h ↦ Or.inr h⟩
  have hK'_zero : ∀ j : ι, S.col j = v → K'.col j = 0 := fun j hj ↦ by
    rw [projectedK_col, hvK j hj, hj, hvm, one_smul]
    exact zmod2_add_self δ
  have hK'_eq : ∀ j j' : ι, S.col j + S.col j' = v → K'.col j = K'.col j' := fun j j' hjj' ↦ by
    have hδ : K.col j + K.col j' = δ := Set.mem_singleton_iff.mp (hΔ ⟨j, j', hjj', rfl⟩)
    have hKj' : K.col j' = K.col j + δ := by
      have := congr_arg (K.col j + ·) hδ
      simpa [← add_assoc, zmod2_add_self] using this
    have hSj'm : S.col j' m = S.col j m + 1 := by
      have hm := congrFun hjj' m
      rw [Pi.add_apply, hvm] at hm
      exact (by decide : ∀ a b : ZMod 2, a + b = 1 → b = a + 1) _ _ hm
    rw [projectedK_col, projectedK_col, hKj', hSj'm, add_smul, one_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    calc K.col j i + S.col j m * δ i
        = K.col j i + (δ i + δ i) + S.col j m * δ i := by rw [h2, add_zero]
      _ = K.col j i + δ i + (S.col j m * δ i + δ i) := by ring
  have hmf' : IsMultiplicityFree K' S' := by
    rw [isMultiplicityFree_iff]
    refine ⟨fun j hj ↦ hK'_zero j ((hzero_S' j).mp hj), fun j j' hSj hjj' ↦ ?_⟩
    by_cases hne : j = j'
    · subst hne; rfl
    · exact hK'_eq j j' ((heq_S' j j' hne).mp hjj')
  have hz3' : 3 ≤ (NestedCSSCode.ofStacked K' S').zDist :=
    (isMultiplicityFree_iff_three_le_zDist
      ((NestedCSSCode.c₂_lt_c₁_iff_pos_logicalDim _).mpr (by rw [hCH'.logicalDim_eq_three]; decide))
      ).mp hmf'
  have hGzero : ∀ j : ι, (Matrix.fromRows K' S').col j = 0 ↔ S.col j = v := fun j ↦ by
    refine ⟨fun h0 ↦ (hzero_S' j).mp (funext fun l ↦ congrFun h0 (Sum.inr l)), fun hj ↦ ?_⟩
    ext r; cases r with
    | inl i => exact congrFun (hK'_zero j hj) i
    | inr l => exact congrFun ((hzero_S' j).mpr hj) l
  have hGeq : ∀ j j' : ι, j ≠ j' →
      ((Matrix.fromRows K' S').col j = (Matrix.fromRows K' S').col j' ↔ S.col j + S.col j' = v) :=
    fun j j' hne ↦ by
    refine ⟨fun h0 ↦ (heq_S' j j' hne).mp (funext fun l ↦ congrFun h0 (Sum.inr l)), fun hjj' ↦ ?_⟩
    ext r; cases r with
    | inl i => exact congrFun (hK'_eq j j' hjj') i
    | inr l => exact congrFun ((heq_S' j j' hne).mpr hjj') l
  exact ⟨hCH', hCH'.logicalDim_eq_three, hrank', hmf', hz3', hGzero, hGeq⟩

/-- Projective reduction form of the **Projection Lemma (`\label{lem:exp-projection}`)**:
puncturing the projected code `(K', S')` produces a projective CH code of rank `≤ s` and length
`≤ Fintype.card ι`. -/
theorem exists_projective_reduction_of_projection {s : ℕ} {ι : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin (s + 1)) ι (ZMod 2)}
    (hrank : Module.finrank (ZMod 2) S.generatedBy = s + 1)
    (hproj : S.generatedBy.IsProjective) (hCH : SatisfiesCH K S)
    {v : Fin (s + 1) → ZMod 2} {m : Fin (s + 1)} (hvm : v m = 1) (δ : Fin 3 → ZMod 2)
    (hΔ : labelDiffSet K S v ⊆ {δ}) (hvK : ∀ j : ι, S.col j = v → K.col j = δ) :
    ∃ U : Finset ι,
      let K'' := (projectedK K S m δ).submatrix id (Subtype.val : U → ι)
      let S'' := (projectedS S v m).submatrix id (Subtype.val : U → ι)
      S''.generatedBy.IsProjective ∧
        SatisfiesCH K'' S'' ∧
        (NestedCSSCode.ofStacked K'' S'').logicalDim = 3 ∧
        (NestedCSSCode.ofStacked K'' S'').xStabRank ≤ s ∧
        3 ≤ (NestedCSSCode.ofStacked K'' S'').zDist ∧
        Fintype.card U ≤ Fintype.card ι := by
  have hP := projection_properties hrank hproj hCH hvm δ hΔ hvK
  dsimp only at hP
  obtain ⟨U, hU⟩ := exists_projective_puncture hP.1 hP.2.2.2.1
  dsimp only at hU
  refine ⟨U, hU.1, hU.2.1, hU.2.2.1, le_trans hU.2.2.2.1 (le_of_eq hP.2.2.1),
    hU.2.2.2.2.2.1, ?_⟩
  rw [Fintype.card_coe]
  exact Finset.card_le_univ U

/-- **Equation `\label{eq:exp-levelred-count}`**: double-counting unordered column pairs `{j₁, j₂}`
shows that at most `⌊C(n, 2) / 2⌋` nonzero vectors `v ∈ 𝔽₂^s` satisfy `2 ≤ |Δ_v|`. -/
theorem card_two_le_ncard_labelDiffSet_le {s : ℕ} {ι : Type*} [Fintype ι]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2)) :
    (Finset.univ.filter fun v : Fin s → ZMod 2 ↦
      v ≠ 0 ∧ 2 ≤ (labelDiffSet K S v).ncard).card ≤ (Fintype.card ι).choose 2 / 2 := by
  classical
  let U : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard 2
  let F : (Fin s → ZMod 2) → Finset (Finset ι) := fun v ↦ U.filter fun p ↦ p.sum S.col = v
  let V : Finset (Fin s → ZMod 2) :=
    Finset.univ.filter fun v ↦ v ≠ 0 ∧ 2 ≤ (labelDiffSet K S v).ncard
  have hsub_pair : ∀ v : Fin s → ZMod 2, v ≠ 0 →
      labelDiffSet K S v ⊆ ((F v).image (fun p ↦ p.sum K.col) : Set (Fin 3 → ZMod 2)) := by
    intro v hv0 δ hδ
    obtain ⟨j₁, j₂, hS, hK⟩ := mem_labelDiffSet_iff.mp hδ
    have hne : j₁ ≠ j₂ := by
      rintro rfl
      rw [zmod2_add_self] at hS
      exact hv0 hS.symm
    let p : Finset ι := {j₁, j₂}
    have hpU : p ∈ U := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, Finset.card_pair hne⟩
    have hpS : p.sum S.col = v := by simp [p, Finset.sum_pair hne, hS]
    have hpK : p.sum K.col = δ := by simp [p, Finset.sum_pair hne, hK]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpU, hpS⟩, hpK⟩)
  have h2le : ∀ v ∈ V, 2 ≤ (F v).card := fun v hv ↦ by
    have hv' := (Finset.mem_filter.mp hv).2
    have hle1 : (labelDiffSet K S v).ncard ≤ ((F v).image (fun p ↦ p.sum K.col)).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (hsub_pair v hv'.1) (Finset.finite_toSet _)
    exact le_trans hv'.2 (le_trans hle1 Finset.card_image_le)
  have hdisj : (V : Set (Fin s → ZMod 2)).PairwiseDisjoint F := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hcardU : U.card = (Fintype.card ι).choose 2 := by
    simp [U, Finset.card_powersetCard]
  have hdouble : 2 * V.card ≤ (Fintype.card ι).choose 2 := by
    calc 2 * V.card = ∑ _v ∈ V, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ V, (F v).card := Finset.sum_le_sum h2le
      _ = (V.biUnion F).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ ↦ Finset.filter_subset _ _)
      _ = (Fintype.card ι).choose 2 := hcardU
  rw [Nat.le_div_iff_mul_le (by decide), mul_comm]
  exact hdouble

/-- **Lemma 4.4 (`\label{lem:exp-levelred}`)**: whenever a full-rank projective CH code `(K, S)` at
stabilizer rank `s` satisfies `n + ⌊C(n, 2) / 2⌋ < 2 ^ s - 1`, it reduces to a projective CH code
of length `≤ n` and strictly smaller stabilizer rank `< s`. -/
theorem exists_rank_reduction_of_card_lt {s : ℕ} {ι : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hproj : S.generatedBy.IsProjective)
    (hrank : Module.finrank (ZMod 2) S.generatedBy = s)
    (hcount : Fintype.card ι + (Fintype.card ι).choose 2 / 2 < 2 ^ s - 1) :
    1 ≤ s ∧ ∃ (U : Finset ι) (K' : Matrix (Fin 3) U (ZMod 2))
      (S' : Matrix (Fin (s - 1)) U (ZMod 2)),
      S'.generatedBy.IsProjective ∧
        SatisfiesCH K' S' ∧
        (NestedCSSCode.ofStacked K' S').logicalDim = 3 ∧
        3 ≤ (NestedCSSCode.ofStacked K' S').zDist ∧
        (NestedCSSCode.ofStacked K' S').xStabRank ≤ s - 1 ∧
        (NestedCSSCode.ofStacked K' S').xStabRank < s ∧
        Fintype.card U ≤ Fintype.card ι := by
  classical
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have h0 : s = 0 := by omega
    subst h0
    simp at hcount
  refine ⟨hs_pos, ?_⟩
  let NZ : Finset (Fin s → ZMod 2) := Finset.univ.erase 0
  have hNZ_card : NZ.card = 2 ^ s - 1 := by
    simp [NZ, Finset.card_erase_of_mem, ZMod.card]
  let B₁ : Finset (Fin s → ZMod 2) := Finset.univ.image S.col
  have hB₁_card : B₁.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ (isProjective_generatedBy_iff.mp hproj).2,
      Finset.card_univ]
  let B₂ : Finset (Fin s → ZMod 2) :=
    Finset.univ.filter fun v : Fin s → ZMod 2 ↦ v ≠ 0 ∧ 2 ≤ (labelDiffSet K S v).ncard
  have hB₂_card := card_two_le_ncard_labelDiffSet_le K S
  have hlt_card : (B₁ ∪ B₂).card < NZ.card := by
    have hle := Finset.card_union_le B₁ B₂
    rw [hB₁_card] at hle
    rw [hNZ_card]
    exact lt_of_le_of_lt (le_trans hle (Nat.add_le_add_left hB₂_card _)) hcount
  obtain ⟨v, hvNZ, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  rw [Finset.mem_erase] at hvNZ
  rw [Finset.mem_union, not_or] at hvnot
  have hv_ne : v ≠ 0 := hvNZ.1
  have hv_nmem : v ∉ Set.range S.col := fun ⟨j, hj⟩ ↦
    hvnot.1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  have hΔ_le : (labelDiffSet K S v).ncard ≤ 1 := by
    by_contra hgt
    exact hvnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ne, by omega⟩)
  have hδ_exists : ∃ δ : Fin 3 → ZMod 2, labelDiffSet K S v ⊆ {δ} := by
    by_cases hne : (labelDiffSet K S v).Nonempty
    · obtain ⟨δ, hδ⟩ := hne
      refine ⟨δ, fun δ' hδ' ↦ ?_⟩
      by_contra hne_δ
      have hsub : ({δ, δ'} : Set (Fin 3 → ZMod 2)) ⊆ labelDiffSet K S v := by
        rintro x (rfl | rfl) <;> assumption
      have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair (Ne.symm hne_δ)] at h2
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, hne ▸ Set.empty_subset _⟩
  obtain ⟨δ, hδ⟩ := hδ_exists
  let e : Fin ((s - 1) + 1) ≃ Fin s := finCongr (Nat.sub_add_cancel hs_pos)
  let S₁ : Matrix (Fin ((s - 1) + 1)) ι (ZMod 2) := S.submatrix e id
  have hgen₁ : S₁.generatedBy = S.generatedBy :=
    Matrix.generatedBy_submatrix_rows_eq_of_surjective S e e.surjective
  have hrank₁ : Module.finrank (ZMod 2) S₁.generatedBy = (s - 1) + 1 := by
    rw [hgen₁, hrank, Nat.sub_add_cancel hs_pos]
  have hproj₁ : S₁.generatedBy.IsProjective := hgen₁ ▸ hproj
  have hCH₁ : SatisfiesCH K S₁ := hCH.of_row_ops (fun _ ↦ by simp) fun l ↦ by
    rw [← hgen₁]; exact S₁.row_mem_generatedBy l
  let v₁ : Fin ((s - 1) + 1) → ZMod 2 := v ∘ e
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ hv_ne (funext fun k ↦ by
    have := congrFun h (e.symm k)
    simpa [v₁] using this)
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hv₁_ne
  have hm1 : v₁ m = 1 := zmod2_ne_zero_eq_one hm
  have hΔ₁ : labelDiffSet K S₁ v₁ ⊆ {δ} := fun δ' ⟨j₁, j₂, hS₁, hK⟩ ↦ hδ ⟨j₁, j₂, by
    ext k
    have hk := congrFun hS₁ (e.symm k)
    simpa [v₁, S₁] using hk, hK⟩
  have hvK₁ : ∀ j : ι, S₁.col j = v₁ → K.col j = δ := fun j hj ↦ by
    exfalso
    apply hv_nmem
    refine ⟨j, funext fun k ↦ ?_⟩
    have hk := congrFun hj (e.symm k)
    simpa [v₁, S₁] using hk
  obtain ⟨U, hU⟩ := exists_projective_reduction_of_projection hrank₁ hproj₁ hCH₁ hm1 δ hΔ₁ hvK₁
  dsimp only at hU
  exact ⟨U, _, _, hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.2.1, hU.2.2.2.1,
    lt_of_le_of_lt hU.2.2.2.1 (by omega), hU.2.2.2.2.2⟩

private lemma exists_mem_hyperplane {s : ℕ} {a : Fin s → ZMod 2} (ha : a ≠ 0) :
    ∃ v : Fin s → ZMod 2, a ⬝ᵥ v = 1 := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp ha
  refine ⟨Pi.single m 1, ?_⟩
  simp [dotProduct_single, zmod2_ne_zero_eq_one hm]

private lemma projVec_hyperplane_surjective {s : ℕ} {v a : Fin (s + 1) → ZMod 2} {m : Fin (s + 1)}
    (hvm : v m = 1) (hav : a ⬝ᵥ v = 1) :
    ∀ y : Fin s → ZMod 2, ∃ β : Fin (s + 1) → ZMod 2, a ⬝ᵥ β = 1 ∧ projVec v m β = y := by
  intro y
  let β₀ : Fin (s + 1) → ZMod 2 := Function.extend m.succAbove y (fun _ ↦ 0)
  have hβ₀_m : β₀ m = 0 := by
    have hnot : ¬∃ l : Fin s, m.succAbove l = m := fun ⟨l, hl⟩ ↦ Fin.succAbove_ne m l hl
    exact Function.extend_apply' y (fun _ ↦ 0) m hnot
  have hβ₀_succ : ∀ l : Fin s, β₀ (m.succAbove l) = y l :=
    fun l ↦ Fin.succAbove_right_injective.extend_apply y (fun _ ↦ 0) l
  have hproj₀ : projVec v m β₀ = y := by
    ext l; rw [projVec_apply, hβ₀_m, mul_zero, add_zero, hβ₀_succ]
  rcases zmod2_eq_zero_or_one (a ⬝ᵥ β₀) with h0 | h1
  · refine ⟨β₀ + v, ?_, ?_⟩
    · rw [dotProduct_add, h0, hav, zero_add]
    · rw [projVec_add, (projVec_eq_zero_iff hvm).mpr (Or.inr rfl), add_zero, hproj₀]
  · exact ⟨β₀, h1, hproj₀⟩

private lemma satisfiesCH_submatrix_equiv {ι₁ ι₂ σ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (K : Matrix (Fin 3) ι₂ (ZMod 2)) (S : Matrix σ ι₂ (ZMod 2)) :
    SatisfiesCH (K.submatrix id e) (S.submatrix id e) ↔ SatisfiesCH K S := by
  have hev : ∀ w : ι₂ → ZMod 2,
      Even (hammingNorm (fun i : ι₁ ↦ w (e i))) ↔ Even (hammingNorm w) := by
    intro w
    have hnorm : hammingNorm (fun i : ι₁ ↦ w (e i)) = hammingNorm w := by
      simp only [hammingNorm]
      exact Finset.card_bij (fun i _ ↦ e i) (fun _ hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)
    rw [hnorm]
  have hod : ∀ w : ι₂ → ZMod 2,
      Odd (hammingNorm (fun i : ι₁ ↦ w (e i))) ↔ Odd (hammingNorm w) := by
    intro w
    simp only [← Nat.not_even_iff_odd, hev w]
  simp only [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
  exact and_congr
    (and_congr (forall_congr' fun i ↦ hev (K.row i))
      (and_congr (forall_congr' fun i ↦ forall_congr' fun i' ↦ imp_congr_right fun _ ↦
        hev (K.row i * K.row i')) (hod (K.row 0 * K.row 1 * K.row 2))))
    (and_congr
      (and_congr (forall_congr' fun i ↦ forall_congr' fun l ↦ hev (K.row i * S.row l))
        (and_congr (forall_congr' fun i ↦ forall_congr' fun i' ↦ forall_congr' fun l ↦
          imp_congr_right fun _ ↦ hev (K.row i * K.row i' * S.row l))
          (forall_congr' fun i ↦ forall_congr' fun l ↦ forall_congr' fun l' ↦
            imp_congr_right fun _ ↦ hev (K.row i * S.row l * S.row l'))))
      (and_congr (forall_congr' fun l ↦ hev (S.row l))
        (and_congr (forall_congr' fun l ↦ forall_congr' fun l' ↦ imp_congr_right fun _ ↦
          hev (S.row l * S.row l'))
          (forall_congr' fun l ↦ forall_congr' fun l' ↦ forall_congr' fun l'' ↦
            imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
              hev (S.row l * S.row l' * S.row l'')))))

private lemma xStabRank_submatrix_equiv {ι₁ ι₂ σ : Type*} [Fintype σ]
    (e : ι₁ ≃ ι₂) (K : Matrix (Fin 3) ι₂ (ZMod 2)) (S : Matrix σ ι₂ (ZMod 2)) :
    (NestedCSSCode.ofStacked (K.submatrix id e) (S.submatrix id e)).xStabRank =
      (NestedCSSCode.ofStacked K S).xStabRank := by
  have hgen : (S.submatrix id e).generatedBy = TauCeti.reindex S.generatedBy e := by
    rw [TauCeti.reindex_def]
    ext w
    simp only [Matrix.mem_generatedBy_iff, Submodule.mem_map, LinearEquiv.coe_coe,
      LinearEquiv.funCongrLeft_apply]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ᵥ* S, ⟨y, rfl⟩, funext fun u ↦ ?_⟩
      simp [Matrix.vecMul, dotProduct]
    · rintro ⟨w₀, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, funext fun u ↦ by simp [Matrix.vecMul, dotProduct]⟩
  rw [NestedCSSCode.xStabRank_def, NestedCSSCode.xStabRank_def, NestedCSSCode.ofStacked_c₂,
    NestedCSSCode.ofStacked_c₂, hgen, TauCeti.reindex_def, LinearEquiv.finrank_map_eq]

/-- **Corollary D.5 (`\label{cor:exp-hyperplane-reduction}`,
`\label{eq:exp-hyperplane-proper-map}`, `\label{eq:exp-rank6-hyperplane-reduction}`)**:
whenever a full-rank projective CH matrix `(K, S)` has `Set.range S.col ⊆ H` for an affine
hyperplane `H = {β | a ⬝ᵥ β = 1}` (`a ≠ 0`), `(K, S)` reduces to a projective CH code of rank
`s - 1` (`1 ≤ s`), length `Fintype.card ι` if `Set.range S.col ⊂ H`, and length
`Fintype.card ι - 1` (with full punctured syndrome set `𝔽₂^{s-1} \ {0}`) if
`Set.range S.col = H`. -/
theorem exists_hyperplane_reduction {s : ℕ} {ι : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hproj : S.generatedBy.IsProjective)
    (hrank : Module.finrank (ZMod 2) S.generatedBy = s) {a : Fin s → ZMod 2} (ha : a ≠ 0)
    (hsub : Set.range S.col ⊆ {β : Fin s → ZMod 2 | a ⬝ᵥ β = 1}) :
    1 ≤ s ∧ ∃ (U : Finset ι) (K' : Matrix (Fin 3) U (ZMod 2))
      (S' : Matrix (Fin (s - 1)) U (ZMod 2)),
      S'.generatedBy.IsProjective ∧
        SatisfiesCH K' S' ∧
        (NestedCSSCode.ofStacked K' S').logicalDim = 3 ∧
        3 ≤ (NestedCSSCode.ofStacked K' S').zDist ∧
        (NestedCSSCode.ofStacked K' S').xStabRank = s - 1 ∧
        (Set.range S.col ⊂ {β : Fin s → ZMod 2 | a ⬝ᵥ β = 1} → Fintype.card U = Fintype.card ι) ∧
        (Set.range S.col = {β : Fin s → ZMod 2 | a ⬝ᵥ β = 1} →
          Fintype.card U = Fintype.card ι - 1 ∧
            Set.range S'.col = Set.univ \ {(0 : Fin (s - 1) → ZMod 2)}) := by
  classical
  obtain ⟨k₀, _⟩ := Function.ne_iff.mp ha
  have hs_pos : 1 ≤ s := Nat.one_le_of_lt k₀.isLt
  refine ⟨hs_pos, ?_⟩
  let e : Fin ((s - 1) + 1) ≃ Fin s := finCongr (Nat.sub_add_cancel hs_pos)
  let S₁ : Matrix (Fin ((s - 1) + 1)) ι (ZMod 2) := S.submatrix e id
  have hgen₁ : S₁.generatedBy = S.generatedBy :=
    Matrix.generatedBy_submatrix_rows_eq_of_surjective S e e.surjective
  have hrank₁ : Module.finrank (ZMod 2) S₁.generatedBy = (s - 1) + 1 := by
    rw [hgen₁, hrank, Nat.sub_add_cancel hs_pos]
  have hproj₁ : S₁.generatedBy.IsProjective := hgen₁ ▸ hproj
  have hCH₁ : SatisfiesCH K S₁ := hCH.of_row_ops (fun _ ↦ by simp) fun l ↦ by
    rw [← hgen₁]; exact S₁.row_mem_generatedBy l
  let a₁ : Fin ((s - 1) + 1) → ZMod 2 := a ∘ e
  have hdot_e : ∀ β : Fin s → ZMod 2, a₁ ⬝ᵥ (β ∘ e) = a ⬝ᵥ β := fun β ↦ by
    simp only [dotProduct, a₁, Function.comp_apply]
    exact Equiv.sum_comp e fun k ↦ a k * β k
  have hsub₁ : Set.range S₁.col ⊆ {β : Fin ((s - 1) + 1) → ZMod 2 | a₁ ⬝ᵥ β = 1} := by
    rintro _ ⟨j, rfl⟩
    change a₁ ⬝ᵥ (S.col j ∘ e) = 1
    rw [hdot_e]
    exact hsub ⟨j, rfl⟩
  have hΔ_empty : ∀ v : Fin ((s - 1) + 1) → ZMod 2, a₁ ⬝ᵥ v = 1 →
      labelDiffSet K S₁ v = ∅ := fun v hv ↦ by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro δ ⟨j₁, j₂, hS₁, _⟩
    have ha1 : a₁ ⬝ᵥ S₁.col j₁ = 1 := hsub₁ ⟨j₁, rfl⟩
    have ha2 : a₁ ⬝ᵥ S₁.col j₂ = 1 := hsub₁ ⟨j₂, rfl⟩
    have hd := congr_arg (a₁ ⬝ᵥ ·) hS₁
    rw [dotProduct_add, ha1, ha2, hv] at hd
    exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hd
  by_cases hfull : Set.range S.col = {β : Fin s → ZMod 2 | a ⬝ᵥ β = 1}
  · obtain ⟨v₀, hv₀⟩ := exists_mem_hyperplane ha
    let v : Fin ((s - 1) + 1) → ZMod 2 := v₀ ∘ e
    have hv : a₁ ⬝ᵥ v = 1 := by simpa [v, hdot_e] using hv₀
    obtain ⟨j₀, hj₀⟩ : v₀ ∈ Set.range S.col := hfull ▸ hv₀
    have hj₀' : S₁.col j₀ = v := by ext k; simpa [S₁, v] using congrFun hj₀ (e k)
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv; exact zero_ne_one hv
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hv_ne
    have hm1 : v m = 1 := zmod2_ne_zero_eq_one hm
    let δ : Fin 3 → ZMod 2 := K.col j₀
    have hΔ : labelDiffSet K S₁ v ⊆ {δ} := by rw [hΔ_empty v hv]; exact Set.empty_subset _
    have hvK : ∀ j : ι, S₁.col j = v → K.col j = δ := fun j hj ↦ by
      have heq : j = j₀ := (isProjective_generatedBy_iff.mp hproj₁).2 (hj.trans hj₀'.symm)
      subst heq; rfl
    have hP := projection_properties hrank₁ hproj₁ hCH₁ hm1 δ hΔ hvK
    dsimp only at hP
    let K_mid := projectedK K S₁ m δ
    let S_mid := projectedS S₁ v m
    have hG0 : (Matrix.fromRows K_mid S_mid).col j₀ = 0 := (hP.2.2.2.2.2.1 j₀).mpr hj₀'
    have hS0 : S_mid.col j₀ = 0 := funext fun l ↦ congrFun hG0 (Sum.inr l)
    let U : Finset ι := Finset.univ.erase j₀
    let eU : U ≃ ↑({j₀} : Set ι)ᶜ :=
      { toFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        invFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hstep := punctureCols_zero_col_properties hP.1 hP.2.2.2.1 hS0
    let K' : Matrix (Fin 3) U (ZMod 2) := K_mid.submatrix id (Subtype.val : U → ι)
    let S' : Matrix (Fin (s - 1)) U (ZMod 2) := S_mid.submatrix id (Subtype.val : U → ι)
    have hKe : K' = (punctureCols K_mid {j₀}).submatrix id eU := by
      ext i u; simp [K', punctureCols_apply, eU]
    have hSe : S' = (punctureCols S_mid {j₀}).submatrix id eU := by
      ext l u; simp [S', punctureCols_apply, eU]
    have hproj' : S'.generatedBy.IsProjective := by
      rw [isProjective_generatedBy_iff]
      refine ⟨fun u hu ↦ ?_, fun u₁ u₂ hu ↦ ?_⟩
      · have hne_mid : S₁.col u.1 ≠ v := fun h ↦
          (Finset.mem_erase.mp u.2).1
            ((isProjective_generatedBy_iff.mp hproj₁).2 (h.trans hj₀'.symm))
        have hzero_S : projVec v m (S₁.col u.1) = 0 := by
          change (projectedS S₁ v m).col u.1 = 0 at hu
          rwa [projectedS_col] at hu
        rcases (projVec_eq_zero_iff hm1).mp hzero_S with h0 | hv_eq
        · exact (isProjective_generatedBy_iff.mp hproj₁).1 u.1 h0
        · exact hne_mid hv_eq
      · by_contra hne_u
        have hne_val : u₁.1 ≠ u₂.1 := fun h ↦ hne_u (Subtype.ext h)
        have heq_S : projVec v m (S₁.col u₁.1) = projVec v m (S₁.col u₂.1) := by
          change (projectedS S₁ v m).col u₁.1 = (projectedS S₁ v m).col u₂.1 at hu
          rwa [projectedS_col, projectedS_col] at hu
        have hsum : S₁.col u₁.1 + S₁.col u₂.1 = v :=
          ((projVec_eq_iff hm1).mp heq_S).resolve_left fun h ↦
            hne_val ((isProjective_generatedBy_iff.mp hproj₁).2 h)
        have hd := congr_arg (a₁ ⬝ᵥ ·) hsum
        rw [dotProduct_add, hsub₁ ⟨u₁.1, rfl⟩, hsub₁ ⟨u₂.1, rfl⟩, hv] at hd
        exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hd
    have hCH' : SatisfiesCH K' S' := by
      rw [hKe, hSe, satisfiesCH_submatrix_equiv eU]
      exact hstep.2.1
    have hrank' : (NestedCSSCode.ofStacked K' S').xStabRank = s - 1 := by
      rw [hKe, hSe, xStabRank_submatrix_equiv eU, hstep.2.2.2.1, hP.2.2.1]
    have hmf' : IsMultiplicityFree K' S' := isMultiplicityFree_of_isProjective K' hproj'
    have hz3' : 3 ≤ (NestedCSSCode.ofStacked K' S').zDist :=
      (isMultiplicityFree_iff_three_le_zDist
        ((NestedCSSCode.c₂_lt_c₁_iff_pos_logicalDim _).mpr
          (by rw [hCH'.logicalDim_eq_three]; decide))).mp hmf'
    have hcard_eq : Fintype.card U = Fintype.card ι - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ]
    have hrange' : Set.range S'.col = Set.univ \ {(0 : Fin (s - 1) → ZMod 2)} := by
      ext y
      simp only [Set.mem_range, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨u, rfl⟩
        exact (isProjective_generatedBy_iff.mp hproj').1 u
      · intro hy0
        obtain ⟨β, hβH, hβproj⟩ := projVec_hyperplane_surjective hm1 hv y
        have hβ_orig : a ⬝ᵥ (fun k ↦ β (e.symm k)) = 1 := by
          rw [← hdot_e (fun k ↦ β (e.symm k))]
          simpa [Function.comp_def] using hβH
        obtain ⟨j, hj⟩ : (fun k ↦ β (e.symm k)) ∈ Set.range S.col := hfull ▸ hβ_orig
        have hj' : S₁.col j = β := by ext k; simpa [S₁] using congrFun hj (e k)
        have hne_j₀ : j ≠ j₀ := by
          rintro rfl
          apply hy0
          rw [← hβproj, ← hj', ← projectedS_col]
          exact hS0
        refine ⟨⟨j, Finset.mem_erase.mpr ⟨hne_j₀, Finset.mem_univ _⟩⟩, ?_⟩
        ext l
        change S_mid l j = y l
        rw [← Matrix.col_apply S_mid j l]
        change (projectedS S₁ v m).col j l = y l
        rw [projectedS_col, hj']
        exact congrFun hβproj l
    refine ⟨U, K', S', hproj', hCH', hCH'.logicalDim_eq_three, hz3', hrank', ?_, ?_⟩
    · intro hprop; exact absurd hfull hprop.ne
    · intro _; exact ⟨hcard_eq, hrange'⟩
  · have hprop : Set.range S.col ⊂ {β : Fin s → ZMod 2 | a ⬝ᵥ β = 1} :=
      ssubset_iff_subset_ne.mpr ⟨hsub, hfull⟩
    obtain ⟨v₀, hv₀, hv₀_nmem⟩ := Set.exists_of_ssubset hprop
    let v : Fin ((s - 1) + 1) → ZMod 2 := v₀ ∘ e
    have hv : a₁ ⬝ᵥ v = 1 := by simpa [v, hdot_e] using hv₀
    have hv_nmem : v ∉ Set.range S₁.col := fun ⟨j, hj⟩ ↦ hv₀_nmem ⟨j, funext fun k ↦ by
      have := congrFun hj (e.symm k)
      simpa [S₁, v] using this⟩
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv; exact zero_ne_one hv
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hv_ne
    have hm1 : v m = 1 := zmod2_ne_zero_eq_one hm
    have hΔ : labelDiffSet K S₁ v ⊆ {0} := by rw [hΔ_empty v hv]; exact Set.empty_subset _
    have hvK : ∀ j : ι, S₁.col j = v → K.col j = 0 := fun j hj ↦ absurd ⟨j, hj⟩ hv_nmem
    have hP := projection_properties hrank₁ hproj₁ hCH₁ hm1 0 hΔ hvK
    dsimp only at hP
    let K_mid := projectedK K S₁ m 0
    let S_mid := projectedS S₁ v m
    have hproj' : S_mid.generatedBy.IsProjective := by
      rw [isProjective_generatedBy_iff]
      refine ⟨fun j hj ↦ ?_, fun j j' hj ↦ ?_⟩
      · have hSv : S₁.col j = v := by
          have hz : projVec v m (S₁.col j) = 0 := by simpa [S_mid] using hj
          exact ((projVec_eq_zero_iff hm1).mp hz).resolve_left
            ((isProjective_generatedBy_iff.mp hproj₁).1 j)
        exact hv_nmem ⟨j, hSv⟩
      · by_contra hne
        have heq : projVec v m (S₁.col j) = projVec v m (S₁.col j') := by
          simpa [S_mid] using hj
        have hsum : S₁.col j + S₁.col j' = v :=
          ((projVec_eq_iff hm1).mp heq).resolve_left fun h ↦
            hne ((isProjective_generatedBy_iff.mp hproj₁).2 h)
        have hd := congr_arg (a₁ ⬝ᵥ ·) hsum
        rw [dotProduct_add, hsub₁ ⟨j, rfl⟩, hsub₁ ⟨j', rfl⟩, hv] at hd
        exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hd
    let U : Finset ι := Finset.univ
    let eU : U ≃ ι :=
      { toFun := Subtype.val
        invFun := fun j ↦ ⟨j, Finset.mem_univ j⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    let K' : Matrix (Fin 3) U (ZMod 2) := K_mid.submatrix id (Subtype.val : U → ι)
    let S' : Matrix (Fin (s - 1)) U (ZMod 2) := S_mid.submatrix id (Subtype.val : U → ι)
    have hKe : K' = K_mid.submatrix id eU := rfl
    have hSe : S' = S_mid.submatrix id eU := rfl
    have hprojU : S'.generatedBy.IsProjective := by
      rw [isProjective_generatedBy_iff]
      refine ⟨fun u hu ↦ (isProjective_generatedBy_iff.mp hproj').1 u.1 hu,
        fun u₁ u₂ hu ↦ Subtype.ext ((isProjective_generatedBy_iff.mp hproj').2 hu)⟩
    have hCHU : SatisfiesCH K' S' := by
      rw [hKe, hSe, satisfiesCH_submatrix_equiv eU]
      exact hP.1
    have hrankU : (NestedCSSCode.ofStacked K' S').xStabRank = s - 1 := by
      rw [hKe, hSe, xStabRank_submatrix_equiv eU, hP.2.2.1]
    have hmfU : IsMultiplicityFree K' S' := isMultiplicityFree_of_isProjective K' hprojU
    have hz3U : 3 ≤ (NestedCSSCode.ofStacked K' S').zDist :=
      (isMultiplicityFree_iff_three_le_zDist
        ((NestedCSSCode.c₂_lt_c₁_iff_pos_logicalDim _).mpr
          (by rw [hCHU.logicalDim_eq_three]; decide))).mp hmfU
    refine ⟨U, K', S', hprojU, hCHU, hCHU.logicalDim_eq_three, hz3U, hrankU, ?_, ?_⟩
    · intro _; simp [U]
    · intro heq; exact absurd heq hfull

/-! ### 3. Second-moment even bound and odd-to-even reduction (Theorem 4.5) -/

private lemma bitInd_quad_shift_sum (a b : ZMod 2) :
    bitInd a * bitInd b + bitInd (a + 1) * bitInd b +
      bitInd a * bitInd (b + 1) + bitInd (a + 1) * bitInd (b + 1) = 1 := by
  revert a b; decide

private lemma exists_coord_pair_basis_of_isProjective {ι σ : Type*} [Fintype σ]
    {S : Matrix σ ι (ZMod 2)} (hproj : S.generatedBy.IsProjective) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    ∃ v₁₀ v₀₁ : S.generatedBy,
      (v₁₀.1 j₁ = 1 ∧ v₁₀.1 j₂ = 0) ∧ (v₀₁.1 j₁ = 0 ∧ v₀₁.1 j₂ = 1) := by
  rw [TauCeti.LinearCode.isProjective_binary_iff] at hproj
  obtain ⟨hfull, hsep⟩ := hproj
  obtain ⟨c₁, hc₁, hc₁ne⟩ := hsep j₁ j₂ hne
  obtain ⟨c₂, hc₂, hc₂0⟩ := hfull j₁
  obtain ⟨c₃, hc₃, hc₃0⟩ := hfull j₂
  have hc₂_1 : c₂ j₁ = 1 := zmod2_ne_zero_eq_one hc₂0
  have hc₃_1 : c₃ j₂ = 1 := zmod2_ne_zero_eq_one hc₃0
  rcases zmod2_eq_zero_or_one (c₁ j₁) with h₁0 | h₁1
  · have h₂1 : c₁ j₂ = 1 := zmod2_ne_zero_eq_one (by rw [h₁0] at hc₁ne; exact hc₁ne.symm)
    rcases zmod2_eq_zero_or_one (c₂ j₂) with h20 | h21
    · exact ⟨⟨c₂, hc₂⟩, ⟨c₁, hc₁⟩, ⟨hc₂_1, h20⟩, ⟨h₁0, h₂1⟩⟩
    · refine ⟨⟨c₂ + c₁, S.generatedBy.add_mem hc₂ hc₁⟩, ⟨c₁, hc₁⟩, ⟨?_, ?_⟩, ⟨h₁0, h₂1⟩⟩
      · simp only [Pi.add_apply, hc₂_1, h₁0, add_zero]
      · simp only [Pi.add_apply, h21, h₂1]
        decide
  · have h₂0 : c₁ j₂ = 0 := by
      rcases zmod2_eq_zero_or_one (c₁ j₂) with h0 | h1
      · exact h0
      · exact absurd (h₁1.trans h1.symm) hc₁ne
    rcases zmod2_eq_zero_or_one (c₃ j₁) with h30 | h31
    · exact ⟨⟨c₁, hc₁⟩, ⟨c₃, hc₃⟩, ⟨h₁1, h₂0⟩, ⟨h30, hc₃_1⟩⟩
    · refine ⟨⟨c₁, hc₁⟩, ⟨c₁ + c₃, S.generatedBy.add_mem hc₁ hc₃⟩, ⟨h₁1, h₂0⟩, ⟨?_, ?_⟩⟩
      · simp only [Pi.add_apply, h₁1, h31]
        decide
      · simp only [Pi.add_apply, h₂0, hc₃_1, zero_add]

private lemma four_mul_sum_bitInd_pair_coset {ι σ : Type*} [Fintype σ]
    {S : Matrix σ ι (ZMod 2)} (hproj : S.generatedBy.IsProjective) [Fintype S.generatedBy]
    (w₀ : ι → ZMod 2) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    4 * ∑ u : S.generatedBy, bitInd ((w₀ + u.1) j₁) * bitInd ((w₀ + u.1) j₂) =
      Fintype.card S.generatedBy := by
  obtain ⟨v₁₀, v₀₁, ⟨h10_1, h10_2⟩, ⟨h01_1, h01_2⟩⟩ :=
    exists_coord_pair_basis_of_isProjective hproj hne
  let v₁₁ : S.generatedBy := v₁₀ + v₀₁
  have h11_1 : v₁₁.1 j₁ = 1 := by change v₁₀.1 j₁ + v₀₁.1 j₁ = 1; simp [h10_1, h01_1]
  have h11_2 : v₁₁.1 j₂ = 1 := by change v₁₀.1 j₂ + v₀₁.1 j₂ = 1; simp [h10_2, h01_2]
  let f : S.generatedBy → ℕ := fun u ↦ bitInd ((w₀ + u.1) j₁) * bitInd ((w₀ + u.1) j₂)
  have h10 : ∑ u : S.generatedBy, f (u + v₁₀) = ∑ u : S.generatedBy, f u :=
    Equiv.sum_comp (Equiv.addRight v₁₀) f
  have h01 : ∑ u : S.generatedBy, f (u + v₀₁) = ∑ u : S.generatedBy, f u :=
    Equiv.sum_comp (Equiv.addRight v₀₁) f
  have h11 : ∑ u : S.generatedBy, f (u + v₁₁) = ∑ u : S.generatedBy, f u :=
    Equiv.sum_comp (Equiv.addRight v₁₁) f
  have hquad : ∀ u : S.generatedBy,
      f u + f (u + v₁₀) + f (u + v₀₁) + f (u + v₁₁) = 1 := fun u ↦ by
    have e10 : (w₀ + (u + v₁₀).1) j₁ = (w₀ + u.1) j₁ + 1 := by simp [h10_1, add_assoc]
    have e10' : (w₀ + (u + v₁₀).1) j₂ = (w₀ + u.1) j₂ := by simp [h10_2]
    have e01 : (w₀ + (u + v₀₁).1) j₁ = (w₀ + u.1) j₁ := by simp [h01_1]
    have e01' : (w₀ + (u + v₀₁).1) j₂ = (w₀ + u.1) j₂ + 1 := by simp [h01_2, add_assoc]
    have e11 : (w₀ + (u + v₁₁).1) j₁ = (w₀ + u.1) j₁ + 1 := by simp [h11_1, add_assoc]
    have e11' : (w₀ + (u + v₁₁).1) j₂ = (w₀ + u.1) j₂ + 1 := by simp [h11_2, add_assoc]
    dsimp only [f]
    rw [e10, e10', e01, e01', e11, e11']
    exact bitInd_quad_shift_sum ((w₀ + u.1) j₁) ((w₀ + u.1) j₂)
  calc 4 * ∑ u : S.generatedBy, f u
      = (∑ u : S.generatedBy, f u) + (∑ u : S.generatedBy, f (u + v₁₀)) +
          (∑ u : S.generatedBy, f (u + v₀₁)) + ∑ u : S.generatedBy, f (u + v₁₁) := by
        rw [h10, h01, h11]; ring
    _ = ∑ u : S.generatedBy, (f u + f (u + v₁₀) + f (u + v₀₁) + f (u + v₁₁)) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ _u : S.generatedBy, 1 := Finset.sum_congr rfl fun u _ ↦ hquad u
    _ = Fintype.card S.generatedBy := by simp

private lemma four_mul_sum_sq_hammingNorm_coset {ι σ : Type*} [Fintype ι] [Fintype σ]
    {S : Matrix σ ι (ZMod 2)} (hproj : S.generatedBy.IsProjective) [Fintype S.generatedBy]
    (w₀ : ι → ZMod 2) :
    4 * ∑ u : S.generatedBy, (hammingNorm (w₀ + u.1)) ^ 2 =
      Fintype.card ι * (Fintype.card ι + 1) * Fintype.card S.generatedBy := by
  classical
  have hne : ∀ j : ι, S.col j ≠ 0 := (isProjective_generatedBy_iff.mp hproj).1
  have hsq : ∀ u : S.generatedBy, (hammingNorm (w₀ + u.1)) ^ 2 =
      ∑ j₁ : ι, ∑ j₂ : ι, bitInd ((w₀ + u.1) j₁) * bitInd ((w₀ + u.1) j₂) := fun u ↦ by
    rw [hammingNorm_eq_sum_bitInd, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ j₁ j₂ : ι,
      4 * ∑ u : S.generatedBy, bitInd ((w₀ + u.1) j₁) * bitInd ((w₀ + u.1) j₂) =
        Fintype.card S.generatedBy + if j₁ = j₂ then Fintype.card S.generatedBy else 0 := by
    intro j₁ j₂
    by_cases hij : j₁ = j₂
    · subst hij
      have hself : ∀ u : S.generatedBy,
          bitInd ((w₀ + u.1) j₁) * bitInd ((w₀ + u.1) j₁) = bitInd ((w₀ + u.1) j₁) := fun u ↦ by
        simp only [bitInd]; split_ifs <;> simp
      simp_rw [hself]
      have h1 := two_mul_sum_bitInd_coset hne w₀ j₁
      simp only [↓reduceIte]
      omega
    · simp only [hij, ↓reduceIte, add_zero]
      exact four_mul_sum_bitInd_pair_coset hproj w₀ hij
  have hinner : ∀ j₁ : ι,
      4 * ∑ u : S.generatedBy, ∑ j₂ : ι, bitInd ((w₀ + u.1) j₁) * bitInd ((w₀ + u.1) j₂) =
        Fintype.card ι * Fintype.card S.generatedBy + Fintype.card S.generatedBy := by
    intro j₁
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [hterm j₁, Finset.sum_add_distrib]
    have hsum_diag :
        (∑ j₂ : ι, if j₁ = j₂ then Fintype.card S.generatedBy else 0) =
          Fintype.card S.generatedBy := by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j₂ _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
    rw [hsum_diag, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- **Second-moment even-length lower bound**: every projective binary CSS code of **even** block
length satisfying the nine Campbell–Howard conditions has block length `39 ≤ Fintype.card ι'` (and
hence `40 ≤ Fintype.card ι'`). -/
theorem thirty_nine_le_card_of_isProjective_of_even {ι' σ' : Type*} [Fintype ι'] [Fintype σ']
    {K' : Matrix (Fin 3) ι' (ZMod 2)} {S' : Matrix σ' ι' (ZMod 2)}
    (hCH : SatisfiesCH K' S') (hproj : S'.generatedBy.IsProjective)
    (heven : Even (Fintype.card ι')) :
    39 ≤ Fintype.card ι' := by
  classical
  have h32 : 32 ≤ Fintype.card ι' := thirty_two_le_card_of_isProjective hCH hproj
  let onesMat : Matrix Unit ι' (ZMod 2) := Matrix.of fun _ _ ↦ 1
  let S'' : Matrix (σ' ⊕ Unit) ι' (ZMod 2) := Matrix.fromRows S' onesMat
  have hCH'' : SatisfiesCH K' S'' := hCH.fromRows_ones heven
  have hproj'' : S''.generatedBy.IsProjective := by
    rw [isProjective_generatedBy_iff]
    refine ⟨fun j hj0 ↦ ?_, fun j₁ j₂ hjj ↦ ?_⟩
    · exact one_ne_zero (congrFun hj0 (Sum.inr ()))
    · exact (isProjective_generatedBy_iff.mp hproj).2 (funext fun l ↦ congrFun hjj (Sum.inl l))
  have hmf'' : IsMultiplicityFree K' S'' := isMultiplicityFree_of_isProjective K' hproj''
  have hrow1 : S''.row (Sum.inr ()) = (1 : ι' → ZMod 2) := rfl
  have hones_mem : (1 : ι' → ZMod 2) ∈ S''.generatedBy :=
    hrow1 ▸ row_mem_generatedBy S'' (Sum.inr ())
  have hbounds : ∀ u : S''.generatedBy,
      16 ≤ hammingNorm (K'.row 0 + u.1) ∧
        hammingNorm (K'.row 0 + u.1) + 16 ≤ Fintype.card ι' := by
    intro u
    have hlow : 16 ≤ hammingNorm (K'.row 0 + u.1) :=
      sixteen_le_hammingNorm_of_mem_xLogicals hCH'' hmf'' (coset_row_zero_mem_xLogicals hCH'' u.2)
    have hadd_mem : u.1 + (1 : ι' → ZMod 2) ∈ S''.generatedBy :=
      S''.generatedBy.add_mem u.2 hones_mem
    have hhigh : 16 ≤ hammingNorm (K'.row 0 + (u.1 + 1)) :=
      sixteen_le_hammingNorm_of_mem_xLogicals hCH'' hmf''
        (coset_row_zero_mem_xLogicals hCH'' hadd_mem)
    have hid := hammingNorm_add_add_two_mul_mul (K'.row 0 + u.1) 1
    have h1norm : hammingNorm (1 : ι' → ZMod 2) = Fintype.card ι' := by simp [hammingNorm]
    rw [mul_one, h1norm] at hid
    have heq_assoc : K'.row 0 + (u.1 + 1) = (K'.row 0 + u.1) + 1 := (add_assoc _ _ _).symm
    rw [← heq_assoc] at hid
    omega
  have hmom1 := two_mul_sum_hammingNorm_coset (isProjective_generatedBy_iff.mp hproj'').1 (K'.row 0)
  rw [← card_generatedBy_eq_two_pow_finrank] at hmom1
  have hmom2 := four_mul_sum_sq_hammingNorm_coset hproj'' (K'.row 0)
  set n : ℤ := (Fintype.card ι' : ℤ)
  set M : ℤ := (Fintype.card S''.generatedBy : ℤ)
  have hM_pos : 0 < M := by
    dsimp only [M]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hmom1_z : 2 * ∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ) = n * M := by
    dsimp only [n, M]
    exact_mod_cast hmom1
  have hmom2_z : 4 * ∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ) ^ 2 =
      n * (n + 1) * M := by
    dsimp only [n, M]
    exact_mod_cast hmom2
  have hterm_nonpos : ∀ u : S''.generatedBy,
      4 * (hammingNorm (K'.row 0 + u.1) : ℤ) ^ 2 -
        4 * n * (hammingNorm (K'.row 0 + u.1) : ℤ) + 64 * (n - 16) ≤ 0 := by
    intro u
    obtain ⟨h1, h2⟩ := hbounds u
    have ha : 0 ≤ (hammingNorm (K'.row 0 + u.1) : ℤ) - 16 := by omega
    have hb : (hammingNorm (K'.row 0 + u.1) : ℤ) - (n - 16) ≤ 0 := by omega
    have hmul := mul_nonpos_of_nonneg_of_nonpos ha hb
    linarith
  have hsum_nonpos :
      4 * (∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ) ^ 2) -
        4 * n * (∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ)) +
        64 * (n - 16) * M ≤ 0 := by
    have heq :
        (∑ u : S''.generatedBy, (4 * (hammingNorm (K'.row 0 + u.1) : ℤ) ^ 2 -
          4 * n * (hammingNorm (K'.row 0 + u.1) : ℤ) + 64 * (n - 16))) =
        4 * (∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ) ^ 2) -
          4 * n * (∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ)) +
          64 * (n - 16) * M := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Finset.mul_sum, nsmul_eq_mul]
      dsimp only [M]
      ring
    rw [← heq]
    exact Finset.sum_nonpos fun u _ ↦ hterm_nonpos u
  have hquad_mul : (65 * n - n ^ 2 - 1024) * M ≤ 0 := by
    have hcalc : (65 * n - n ^ 2 - 1024) * M =
        4 * (∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ) ^ 2) -
          4 * n * (∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ)) +
          64 * (n - 16) * M := by
      rw [hmom2_z]
      have h4m1 : 4 * (∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ)) = 2 * n * M := by
        linarith
      rw [show 4 * n * ∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ) =
          n * (4 * ∑ u : S''.generatedBy, (hammingNorm (K'.row 0 + u.1) : ℤ)) by ring, h4m1]
      ring
    rw [hcalc]
    exact hsum_nonpos
  have hquad : 0 ≤ n ^ 2 - 65 * n + 1024 := by
    have hle0 : 65 * n - n ^ 2 - 1024 ≤ 0 := nonpos_of_mul_nonpos_left hquad_mul hM_pos
    linarith
  by_contra hlt
  have hrange : Fintype.card ι' = 32 ∨ Fintype.card ι' = 33 ∨ Fintype.card ι' = 34 ∨
      Fintype.card ι' = 35 ∨ Fintype.card ι' = 36 ∨ Fintype.card ι' = 37 ∨
      Fintype.card ι' = 38 := by omega
  rcases hrange with h | h | h | h | h | h | h <;>
    { dsimp only [n] at hquad; rw [h] at hquad; norm_num at hquad }

/-- **Projective odd-to-even reduction and length bound (`\label{thm:exp-floor38}`)**:
every projective binary CSS code satisfying the nine Campbell–Howard conditions has block length
`39 ≤ Fintype.card ι'`. -/
theorem thirty_nine_le_card_of_isProjective {ι' σ' : Type*} [Fintype ι'] [Fintype σ']
    {K' : Matrix (Fin 3) ι' (ZMod 2)} {S' : Matrix σ' ι' (ZMod 2)}
    (hCH : SatisfiesCH K' S') (hproj : S'.generatedBy.IsProjective) :
    39 ≤ Fintype.card ι' := by
  classical
  rcases Nat.even_or_odd (Fintype.card ι') with heven | hodd
  · exact thirty_nine_le_card_of_isProjective_of_even hCH hproj heven
  · by_contra hlt
    have hle38 : Fintype.card ι' ≤ 38 := by omega
    obtain ⟨I, _, hgenI, hliI⟩ := exists_rowBasis_submatrix S'
    have hprops := rowBasis_submatrix_properties K' hgenI hliI
    let s' := Module.finrank (ZMod 2) S'.generatedBy
    have hproj₀ : (S'.submatrix I id).generatedBy.IsProjective := hprops.2.1.mpr hproj
    have hCH₀ : SatisfiesCH K' (S'.submatrix I id) := hprops.2.2.mpr hCH
    have hs6 : 6 ≤ s' := by
      have hs_rank :=
        six_le_xStabRank_of_satisfiesCH hCH (isMultiplicityFree_of_isProjective K' hproj)
      rw [NestedCSSCode.xStabRank_def, NestedCSSCode.ofStacked_c₂] at hs_rank
      exact hs_rank
    obtain ⟨hnz₀, hinj₀⟩ := isProjective_generatedBy_iff.mp hproj₀
    obtain ⟨c, hc, hcol⟩ :=
      (satisfiesCHS_projective_iff hinj₀ hnz₀).mp (satisfiesCH_iff.mp hCH₀).2.2
    have hlen := card_eq_hammingNorm_sub_ite_of_colIndicator_eq hinj₀ hcol
    have heven_c : Even (hammingNorm c) := even_hammingNorm_of_mem_reedMullerCode_sub_four hc
    have hc0 : c 0 = 1 := by
      refine zmod2_ne_zero_eq_one fun h0 ↦ ?_
      simp only [h0, ↓reduceIte, Nat.sub_zero] at hlen
      rw [hlen] at hodd
      exact (Nat.not_odd_iff_even.mpr heven_c) hodd
    have hcard_c : hammingNorm c = Fintype.card ι' + 1 := by
      simp only [hc0, one_ne_zero, ↓reduceIte] at hlen
      have hc_pos : 1 ≤ hammingNorm c := by
        rw [hammingNorm]
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [hc0]⟩⟩
      omega
    have hle_c : hammingNorm c ≤ 38 := by
      obtain ⟨t, ht⟩ := heven_c
      omega
    have hpow64 : 64 ≤ Fintype.card (Fin s' → ZMod 2) := by
      rw [Fintype.card_pi]
      simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) hs6)
    have hex_zero : ∃ a₀ : Fin s' → ZMod 2, c a₀ = 0 := by
      by_contra hno
      push Not at hno
      have hfull : hammingNorm c = Fintype.card (Fin s' → ZMod 2) := by
        rw [hammingNorm, Finset.filter_true_of_mem fun a _ ↦ hno a, Finset.card_univ]
      omega
    obtain ⟨a₀, ha₀⟩ := hex_zero
    have hrange₀ : Set.range (S'.submatrix I id).col = translatedSupport c 0 := by
      rw [range_col_eq_of_colIndicator_eq_add_originIndicator hcol, translatedSupport_zero]
    have hex_K0 : ∃ K₀ : Matrix (Fin 3) (translatedSupport c a₀) (ZMod 2),
        SatisfiesCH K₀ (syndromeMatrix (translatedSupport c a₀)) := by
      by_contra hno
      exact not_satisfiesCH_of_range_col_eq_translatedSupport hc ha₀ hno hinj₀ hrange₀ K' hCH₀
    obtain ⟨K₀, hK₀⟩ := hex_K0
    have hproj_tr : (syndromeMatrix (translatedSupport c a₀)).generatedBy.IsProjective :=
      isProjective_syndromeMatrix_iff.mpr fun h ↦ (mem_translatedSupport_iff.mp h).1 rfl
    have hcard_tr : Fintype.card (translatedSupport c a₀) = hammingNorm c := by
      rw [card_translatedSupport c a₀, ha₀]
      simp
    have heven_tr : Even (Fintype.card (translatedSupport c a₀)) := by
      rw [hcard_tr]; exact heven_c
    have h39 := thirty_nine_le_card_of_isProjective_of_even hK₀ hproj_tr heven_tr
    omega

/-- **Theorem 4.5 (`\label{thm:exp-floor38}`, multiplicity-free form)**: every multiplicity-free
binary CSS code `G = [K; S]` satisfying the nine Campbell–Howard conditions has block length
`39 ≤ Fintype.card ι`. -/
theorem thirty_nine_le_card_of_satisfiesCH {ι σ : Type*} [Fintype ι] [Finite σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hmf : IsMultiplicityFree K S) :
    39 ≤ Fintype.card ι := by
  cases nonempty_fintype σ
  obtain ⟨U, hU⟩ := exists_projective_puncture hCH hmf
  dsimp only at hU
  have h39 := thirty_nine_le_card_of_isProjective hU.2.1 hU.1
  rw [Fintype.card_coe] at h39
  exact le_trans h39 (Finset.card_le_univ U)

/-- **Theorem 4.5 (`\label{thm:exp-floor38}`, `3 ≤ zDist` form)**: every binary CSS code
`G = [K; S]` satisfying the nine Campbell–Howard conditions with `3 ≤ zDist` has block length
`39 ≤ Fintype.card ι`. -/
theorem thirty_nine_le_card_of_satisfiesCH_of_three_le_zDist {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hz : 3 ≤ (NestedCSSCode.ofStacked K S).zDist) :
    39 ≤ Fintype.card ι :=
  thirty_nine_le_card_of_satisfiesCH hCH
    ((isMultiplicityFree_iff_three_le_zDist
      ((NestedCSSCode.c₂_lt_c₁_iff_pos_logicalDim _).mpr (by rw [hCH.logicalDim_eq_three]; decide))
      ).mpr hz)

/-- **Theorem 4.5 (`\label{thm:exp-floor38}`, `enatZDist` form)**: every binary CSS code
`G = [K; S]` satisfying the nine Campbell–Howard conditions with `(3 : ℕ∞) ≤ enatZDist` has block
length `39 ≤ Fintype.card ι`. -/
theorem thirty_nine_le_card_of_satisfiesCH_of_three_le_enatZDist {ι σ : Type*} [Fintype ι]
    [Fintype σ] {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) (hz : (3 : ℕ∞) ≤ (NestedCSSCode.ofStacked K S).enatZDist) :
    39 ≤ Fintype.card ι :=
  thirty_nine_le_card_of_satisfiesCH hCH (isMultiplicityFree_iff_three_le_enatZDist.mpr hz)

/-- **Theorem 4.5 (`\label{thm:exp-floor38}`, `CSSCode` form)**: any parity-check `CSSCode`
realized by a stacked generator matrix `(K, S)` satisfying `SatisfiesCH K S` with
`3 ≤ Q.zMinDistance` has block length `39 ≤ Fintype.card ι`. -/
theorem thirty_nine_le_card_of_cssCode_of_satisfiesCH {mX mZ ι σ : Type*} [Fintype mX]
    [Fintype mZ] [Fintype ι] [Fintype σ] (Q : CSSCode (ZMod 2) mX mZ ι)
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hQ : Q.toNestedCSSCode = NestedCSSCode.ofStacked K S)
    (hCH : SatisfiesCH K S) (hz : 3 ≤ Q.zMinDistance) :
    39 ≤ Fintype.card ι := by
  rw [← CSSCode.toNestedCSSCode_zDist, hQ] at hz
  exact thirty_nine_le_card_of_satisfiesCH_of_three_le_zDist hCH hz

end Papers.arxiv_2610_09341
