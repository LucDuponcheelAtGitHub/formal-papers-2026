module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, Denis Krotov, Minjia Shi,
   Wenhao Song, "Closed Expressions for the Weight Distributions of Codes Associated with
   Perfect Codes", arXiv:2605.12148v1, https://arxiv.org/abs/2605.12148v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12148.Defs

/-!
# Structural Theory and Weight-Distribution Uniqueness of Diamond Codes

This module develops the structural properties, parameter constraints, hypercube `4`-cycle
decomposition, parity-slice ENP1CC extraction, and weight-distribution uniqueness of diamond
codes (`IsDiamondCode`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms:

1. **Quotient matrices, translation invariance, covering radius, and complete regularity**:
   `codeNeighborCount_add_noncodeNeighborCount`, `hasQuotientMatrix_codeTranslate`,
   `isDiamondCode_codeTranslate`, `three_le_of_isDiamondCode`, `lem_SCRcover`, and
   `isDiamondCode_iff_isCompletelyRegularCode`.
2. **Parameter determination via bipartite edge counting**:
   `two_pow_eq_pred_mul_natCard_of_isDiamondCode`, `lem_paramSCR_general`, `lem_paramSCR`, and
   `natCard_eq_of_isDiamondCode_pow`.
3. **Hypercube `4`-cycle decomposition and reverse parity-slice ENP1CC correspondence**:
   `diamondCycleOf`, `cor_CodeCycles`, `midwordSet_evenSlice_of_isDiamondCode`,
   `midwordSet_oddSlice_of_isDiamondCode`, `isENP1CC_evenSlice_of_isDiamondCode`, and
   `isENP1CC_oddSlice_of_isDiamondCode`.
4. **Weight-shell neighbor recurrence and uniqueness of diamond weight distributions**:
   `diamond_weightDistribution_recurrence`, `weightDistribution_diamond_zeroed_low`,
   `weightDistribution_diamond_nonzeroed_low`, `thm_WD_SR_zeroed`, `thm_WD_SR_nonzeroed`, and
   `thm_WD_SR`.

## Main declarations

* `Papers.arxiv_2605_12148.codeNeighborCount_add_noncodeNeighborCount`,
  `Papers.arxiv_2605_12148.hasQuotientMatrix_codeTranslate`,
  `Papers.arxiv_2605_12148.isDiamondCode_codeTranslate`,
  `Papers.arxiv_2605_12148.three_le_of_isDiamondCode`,
  `Papers.arxiv_2605_12148.lem_SCRcover`,
  `Papers.arxiv_2605_12148.isDiamondCode_iff_isCompletelyRegularCode`.
* `Papers.arxiv_2605_12148.two_pow_eq_pred_mul_natCard_of_isDiamondCode`,
  `Papers.arxiv_2605_12148.lem_paramSCR_general`,
  `Papers.arxiv_2605_12148.lem_paramSCR`,
  `Papers.arxiv_2605_12148.natCard_eq_of_isDiamondCode_pow`.
* `Papers.arxiv_2605_12148.diamondCycleOf`,
  `Papers.arxiv_2605_12148.cor_CodeCycles`,
  `Papers.arxiv_2605_12148.midwordSet_evenSlice_of_isDiamondCode`,
  `Papers.arxiv_2605_12148.midwordSet_oddSlice_of_isDiamondCode`,
  `Papers.arxiv_2605_12148.isENP1CC_evenSlice_of_isDiamondCode`,
  `Papers.arxiv_2605_12148.isENP1CC_oddSlice_of_isDiamondCode`.
* `Papers.arxiv_2605_12148.diamond_weightDistribution_recurrence`,
  `Papers.arxiv_2605_12148.weightDistribution_diamond_zeroed_low`,
  `Papers.arxiv_2605_12148.weightDistribution_diamond_nonzeroed_low`,
  `Papers.arxiv_2605_12148.thm_WD_SR_zeroed`,
  `Papers.arxiv_2605_12148.thm_WD_SR_nonzeroed`,
  `Papers.arxiv_2605_12148.thm_WD_SR`.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`, `WD_PC_AR.tex:287–412`):
  * Lemma 4 (`WD_PC_AR.tex:328–331`): `lem_SCRcover`, `isDiamondCode_iff_isCompletelyRegularCode`.
  * Lemma 5 (`WD_PC_AR.tex:335–350`): `two_pow_eq_pred_mul_natCard_of_isDiamondCode`,
    `lem_paramSCR_general`, `lem_paramSCR`, `natCard_eq_of_isDiamondCode_pow`.
  * Proposition 1 (`WD_PC_AR.tex:352–375`, diamond-to-ENP1CC direction):
    `midwordSet_evenSlice_of_isDiamondCode`, `midwordSet_oddSlice_of_isDiamondCode`,
    `isENP1CC_evenSlice_of_isDiamondCode`, `isENP1CC_oddSlice_of_isDiamondCode`.
  * Corollary 1 (`WD_PC_AR.tex:380–385`): `diamondCycleOf`, `cor_CodeCycles`.
  * Theorem 2 (`WD_PC_AR.tex:390–394`): `diamond_weightDistribution_recurrence`, `thm_WD_SR_zeroed`,
    `thm_WD_SR_nonzeroed`, `thm_WD_SR`.

## Formalization Notes

At `m = 3` (`r = 1`), `{x : Fin 3 → ZMod 2 | x 2 = 0}` (formalized as `diamondCode3` in
`ErrataAndNonVacuity`) and its translates are `(3, 4)` diamond codes (`2 ^ 3 = (3 - 1) * 4`), so
`lem_paramSCR_general` holds unconditionally with `1 ≤ r`, while `lem_paramSCR` adds the implicit
standing length hypothesis `4 ≤ m` (`2 ≤ r`).
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set SimpleGraph TauCeti PaperLib.InformationTheory.Coding

/-! ### 1. Quotient Matrix, Translation Invariance, Covering Radius, and Complete Regularity -/

private theorem zmod2_add_self_val (a : ZMod 2) : a + a = 0 :=
  CharTwo.add_self_eq_zero a

private theorem zmod2_eq_zero_or_one_val (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private theorem zmod2_add_self_vec {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self_val (x i)

private theorem zmod2_add_cancel_vec {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self_vec, zero_add]

private theorem add_single_one_injective {ι : Type*} [DecidableEq ι] (x : ι → ZMod 2) :
    Function.Injective (fun i : ι ↦ x + Pi.single i (1 : ZMod 2)) := by
  intro i j hij
  dsimp only at hij
  have hsingle : (Pi.single i 1 : ι → ZMod 2) = Pi.single j 1 := by
    rw [← zmod2_add_cancel_vec x (Pi.single i 1), hij, zmod2_add_cancel_vec]
  by_contra hne
  have hval := congrFun hsingle i
  simp [hne] at hval

private theorem ncard_unitSphere_zmod2 {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    ({y : ι → ZMod 2 | hammingDist x y = 1}).ncard = Fintype.card ι := by
  classical
  have hset : {y : ι → ZMod 2 | hammingDist x y = 1} =
      Set.range (fun i : ι ↦ x + Pi.single i (1 : ZMod 2)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_range, hammingDist_eq_one_iff_exists_single]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [hset, Set.ncard_range_of_injective (add_single_one_injective x), Nat.card_eq_fintype_card]

/-- For every binary code `C` and word `x`, the numbers of codeword and non-codeword neighbors at
Hamming distance `1` from `x` sum to `Fintype.card ι`. -/
theorem codeNeighborCount_add_noncodeNeighborCount {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) :
    codeNeighborCount C x + noncodeNeighborCount C x = Fintype.card ι := by
  rw [codeNeighborCount_def, noncodeNeighborCount_def, ← ncard_unitSphere_zmod2 x]
  have hdisj : Disjoint {y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C}
      {y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∉ C} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hunion : {y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C} ∪
      {y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∉ C} =
      {y : ι → ZMod 2 | hammingDist x y = 1} := by
    ext y; by_cases hy : y ∈ C <;> simp [hy]
  rw [← Set.ncard_union_eq hdisj, hunion]

/-- Codeword neighbor counts commute with code translation via `x ↦ v + x`. -/
@[simp]
theorem codeNeighborCount_codeTranslate {ι : Type*} [Fintype ι] (v : ι → ZMod 2)
    (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) :
    codeNeighborCount (codeTranslate v C) x = codeNeighborCount C (v + x) := by
  rw [codeNeighborCount_def, codeNeighborCount_def]
  have himg : {y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∈ codeTranslate v C} =
      translateEquiv v '' {z : ι → ZMod 2 | hammingDist (v + x) z = 1 ∧ z ∈ C} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_codeTranslate, Set.mem_image, translateEquiv_apply]
    exact ⟨fun ⟨hd, hy⟩ ↦ ⟨v + y, ⟨by rwa [hammingDist_add_left_zmod2], hy⟩,
      zmod2_add_cancel_vec v y⟩,
      fun ⟨z, ⟨hd, hz⟩, hyz⟩ ↦ hyz ▸ ⟨by rwa [← hammingDist_add_left_zmod2 v x (v + z),
        zmod2_add_cancel_vec], by rwa [zmod2_add_cancel_vec]⟩⟩
  rw [himg, Set.ncard_image_of_injective _ (translateEquiv v).injective]

/-- Non-codeword neighbor counts commute with code translation via `x ↦ v + x`. -/
@[simp]
theorem noncodeNeighborCount_codeTranslate {ι : Type*} [Fintype ι] (v : ι → ZMod 2)
    (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) :
    noncodeNeighborCount (codeTranslate v C) x = noncodeNeighborCount C (v + x) := by
  have h1 := codeNeighborCount_add_noncodeNeighborCount (codeTranslate v C) x
  have h2 := codeNeighborCount_add_noncodeNeighborCount C (v + x)
  rw [codeNeighborCount_codeTranslate] at h1; omega

/-- Having quotient matrix `S` is invariant under translation of a binary code. -/
@[simp]
theorem hasQuotientMatrix_codeTranslate {ι : Type*} [Fintype ι] (v : ι → ZMod 2)
    {C : Set (ι → ZMod 2)} {S : Matrix (Fin 2) (Fin 2) ℕ} :
    HasQuotientMatrix (codeTranslate v C) S ↔ HasQuotientMatrix C S := by
  have hdir : ∀ (u : ι → ZMod 2) {D : Set (ι → ZMod 2)},
      HasQuotientMatrix D S → HasQuotientMatrix (codeTranslate u D) S := by
    intro u D hD
    rw [hasQuotientMatrix_def] at hD ⊢
    rcases hD with ⟨⟨c₀, hc₀⟩, ⟨x₀, hx₀⟩, hcode, hnon⟩
    refine ⟨⟨u + c₀, by rwa [mem_codeTranslate, zmod2_add_cancel_vec]⟩,
      ⟨u + x₀, fun h ↦ hx₀ (by rwa [mem_codeTranslate, zmod2_add_cancel_vec] at h)⟩,
      fun c hc ↦ ?_, fun x hx ↦ ?_⟩
    · rw [mem_codeTranslate] at hc
      simpa using hcode (u + c) hc
    · rw [mem_codeTranslate] at hx
      simpa using hnon (u + x) hx
  exact ⟨fun h ↦ by
    have h' := hdir v h
    rwa [codeTranslate_codeTranslate, zmod2_add_self_vec, codeTranslate_zero] at h', hdir v⟩

/-- Being a diamond code is invariant under code translation. -/
@[simp]
theorem isDiamondCode_codeTranslate {m : ℕ} (v : Fin m → ZMod 2)
    {C_hat : Set (Fin m → ZMod 2)} :
    IsDiamondCode (codeTranslate v C_hat) ↔ IsDiamondCode C_hat := by
  rw [isDiamondCode_def, isDiamondCode_def, hasQuotientMatrix_codeTranslate]

/-- Every diamond code in `Fin m → ZMod 2` has coordinate length `3 ≤ m`. -/
theorem three_le_of_isDiamondCode {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) : 3 ≤ m := by
  rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
  rcases hD with ⟨_, ⟨x, hx⟩, hcode, hnon⟩
  have hx_cnt : ({y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C_hat}).ncard ≠ 0 := by
    have h1 : ({y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C_hat}).ncard = 1 := by
      simpa [codeNeighborCount_def] using (hnon x hx).1
    omega
  obtain ⟨c, hxc, hc⟩ := Set.nonempty_of_ncard_ne_zero hx_cnt
  have hpos : 0 < noncodeNeighborCount C_hat c := by
    rw [noncodeNeighborCount_def]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, by rwa [hammingDist_comm], hx⟩
  have hc_non : noncodeNeighborCount C_hat c = m - 2 := by simpa using (hcode c hc).2
  omega

/-- Every diamond code has covering radius `1`. -/
theorem lem_SCRcover {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) : TauCeti.coveringRadius C_hat = 1 := by
  rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
  rcases hD with ⟨hne, ⟨x₀, hx₀⟩, _, hnon⟩
  refine le_antisymm ((coveringRadius_le_iff hne).mpr fun y ↦ ?_) ?_
  · by_cases hy : y ∈ C_hat
    · exact ⟨y, hy, self_mem_hammingBall y 1⟩
    · have hy_cnt : ({c : Fin m → ZMod 2 | hammingDist y c = 1 ∧ c ∈ C_hat}).ncard ≠ 0 := by
        have h1 : ({c : Fin m → ZMod 2 | hammingDist y c = 1 ∧ c ∈ C_hat}).ncard = 1 := by
          simpa [codeNeighborCount_def] using (hnon y hy).1
        omega
      obtain ⟨c, hyc, hc⟩ := Set.nonempty_of_ncard_ne_zero hy_cnt
      exact ⟨c, hc, mem_hammingBall.mpr (by rw [hammingDist_comm]; omega)⟩
  · obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf x₀ hne
    have hpos : 1 ≤ hammingDist x₀ c :=
      Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr fun h ↦ hx₀ (h ▸ hc))
    exact (hdc ▸ hpos).trans (hammingDistInf_le_coveringRadius hne x₀)

private theorem hammingDistInf_eq_zero_iff_mem {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} (hC : C.Nonempty) {x : ι → ZMod 2} :
    hammingDistInf x C = 0 ↔ x ∈ C := by
  refine ⟨fun h0 ↦ ?_, hammingDistInf_eq_zero_of_mem⟩
  obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
  rw [h0, hammingDist_eq_zero] at hdc; exact hdc ▸ hc

private theorem hammingDistInf_eq_one_iff_notMem {m : ℕ} {C : Set (Fin m → ZMod 2)}
    (hne : C.Nonempty) (hcov : coveringRadius C = 1) (y : Fin m → ZMod 2) :
    hammingDistInf y C = 1 ↔ y ∉ C := by
  have hle : hammingDistInf y C ≤ 1 := (hammingDistInf_le_coveringRadius hne y).trans_eq hcov
  refine ⟨fun h1 hy ↦ ?_, fun hy ↦ ?_⟩
  · have h0 := (hammingDistInf_eq_zero_iff_mem hne).mpr hy; omega
  · have hne0 : hammingDistInf y C ≠ 0 := fun h0 ↦ hy ((hammingDistInf_eq_zero_iff_mem hne).mp h0)
    omega

/-- For `2 ≤ m`, a binary code in `Fin m → ZMod 2` is a diamond code if and only if it is
completely regular of covering radius `1` with intersection array `(m - 2; 1)`. -/
theorem isDiamondCode_iff_isCompletelyRegularCode {m : ℕ} (hm : 2 ≤ m)
    {C_hat : Set (Fin m → ZMod 2)} :
    IsDiamondCode C_hat ↔
      PaperLib.InformationTheory.Coding.IsCompletelyRegularCode C_hat 1
        ⟨fun _ ↦ m - 2, fun _ ↦ 1⟩ := by
  constructor
  · intro hD
    have hcov := lem_SCRcover hD
    rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
    rcases hD with ⟨hne, _, hcode, hnon⟩
    have hshell1 := hammingDistInf_eq_one_iff_notMem hne hcov
    refine ⟨hne, hcov, fun l x hl hx ↦ ?_, fun l x hx ↦ ?_⟩
    · rw [mem_codeDistShell] at hx
      have hl1 : l = 1 :=
        le_antisymm (hx ▸ (hammingDistInf_le_coveringRadius hne x).trans_eq hcov) hl
      subst hl1
      rw [IntersectionArray.cVal_def]
      simp only [zero_lt_one, le_refl, ↓reduceDIte, neighborShellCount]
      have hset : ({y : Fin m → ZMod 2 | hammingDist x y = 1} ∩ codeDistShell C_hat 0) =
          {y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C_hat} := by
        ext y; simp [mem_codeDistShell, hammingDistInf_eq_zero_iff_mem hne]
      rw [hset, ← codeNeighborCount_def]
      simpa using (hnon x ((hshell1 x).mp hx)).1
    · rw [mem_codeDistShell] at hx
      by_cases hl0 : l = 0
      · subst hl0
        rw [IntersectionArray.bVal_eq_of_lt _ zero_lt_one]
        dsimp only [neighborShellCount]
        have hset : ({y : Fin m → ZMod 2 | hammingDist x y = 1} ∩ codeDistShell C_hat 1) =
            {y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∉ C_hat} := by
          ext y; simp [mem_codeDistShell, hshell1]
        rw [hset, ← noncodeNeighborCount_def]
        simpa using (hcode x ((hammingDistInf_eq_zero_iff_mem hne).mp hx)).2
      · rw [IntersectionArray.bVal_eq_zero_of_le _ (by omega)]
        dsimp only [neighborShellCount]
        rw [Set.ncard_eq_zero]
        ext y
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_codeDistShell,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hy
        have hle := (hammingDistInf_le_coveringRadius hne y).trans_eq hcov; omega
  · rintro ⟨hne, hcov, hc_spec, hb_spec⟩
    have hshell1 := hammingDistInf_eq_one_iff_notMem hne hcov
    have hcompl_ne : C_hatᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
      have hcov0 : coveringRadius C_hat ≤ 0 :=
        (coveringRadius_le_iff hne).mpr fun y ↦
          ⟨y, hempty ▸ Set.mem_univ y, self_mem_hammingBall y 0⟩
      omega
    rw [isDiamondCode_def, hasQuotientMatrix_def]
    refine ⟨hne, hcompl_ne, fun c hc ↦ ?_, fun x hx ↦ ?_⟩
    · have hb := hb_spec (mem_codeDistShell.mpr ((hammingDistInf_eq_zero_iff_mem hne).mpr hc))
      rw [IntersectionArray.bVal_eq_of_lt _ zero_lt_one] at hb
      dsimp only [neighborShellCount] at hb
      have hset : ({y : Fin m → ZMod 2 | hammingDist c y = 1} ∩ codeDistShell C_hat 1) =
          {y : Fin m → ZMod 2 | hammingDist c y = 1 ∧ y ∉ C_hat} := by
        ext y; simp [mem_codeDistShell, hshell1]
      rw [hset, ← noncodeNeighborCount_def] at hb
      have hsum := codeNeighborCount_add_noncodeNeighborCount C_hat c
      rw [Fintype.card_fin] at hsum; simp; omega
    · have hc1 := hc_spec le_rfl (mem_codeDistShell.mpr ((hshell1 x).mpr hx))
      rw [IntersectionArray.cVal_def] at hc1
      simp only [zero_lt_one, le_refl, ↓reduceDIte, neighborShellCount] at hc1
      have hset : ({y : Fin m → ZMod 2 | hammingDist x y = 1} ∩ codeDistShell C_hat 0) =
          {y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C_hat} := by
        ext y; simp [mem_codeDistShell, hammingDistInf_eq_zero_iff_mem hne]
      rw [hset, ← codeNeighborCount_def] at hc1
      have hsum := codeNeighborCount_add_noncodeNeighborCount C_hat x
      rw [Fintype.card_fin] at hsum; simp; omega

/-! ### 2. Parameter Determination via Double Counting -/

private theorem card_toFinset_eq_natCard {α : Type*} (s : Set α) [Fintype s] :
    s.toFinset.card = Nat.card s := by
  rw [Set.toFinset_card, Nat.card_eq_fintype_card]

/-- Double-counting edges between `C_hat` and `C_hatᶜ` yields `2 ^ m = (m - 1) * Nat.card C_hat`
for every diamond code `C_hat` of length `m`. -/
theorem two_pow_eq_pred_mul_natCard_of_isDiamondCode {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) : 2 ^ m = (m - 1) * Nat.card C_hat := by
  classical
  have hm3 : 3 ≤ m := three_le_of_isDiamondCode hD
  rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
  rcases hD with ⟨_, _, hcode, hnon⟩
  let Sc : Finset (Fin m → ZMod 2) := C_hat.toFinset
  let Sn : Finset (Fin m → ZMod 2) := (C_hatᶜ).toFinset
  have hdisj : Disjoint Sc Sn :=
    Finset.disjoint_left.mpr fun _ hxc hxn ↦ (Set.mem_toFinset.mp hxn) (Set.mem_toFinset.mp hxc)
  have hunion : Sc ∪ Sn = Finset.univ := by ext x; by_cases hx : x ∈ C_hat <;> simp [Sc, Sn]
  have htot : Sc.card + Sn.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  have hleft : (∑ c ∈ Sc, ∑ x ∈ Sn, if hammingDist c x = 1 then (1 : ℕ) else 0) =
      Sc.card * (m - 2) := by
    refine Finset.sum_const_nat fun c hc ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : ((Sn.filter fun x ↦ hammingDist c x = 1) : Set (Fin m → ZMod 2)) =
        {x : Fin m → ZMod 2 | hammingDist c x = 1 ∧ x ∉ C_hat} := by ext x; simp [Sn, and_comm]
    rw [← Set.ncard_coe_finset, hfilt, ← noncodeNeighborCount_def]
    simpa using (hcode c (Set.mem_toFinset.mp hc)).2
  have hright : (∑ x ∈ Sn, ∑ c ∈ Sc, if hammingDist c x = 1 then (1 : ℕ) else 0) = Sn.card := by
    have h1 : (∑ x ∈ Sn, ∑ c ∈ Sc, if hammingDist c x = 1 then (1 : ℕ) else 0) = Sn.card * 1 := by
      refine Finset.sum_const_nat fun x hx ↦ ?_
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : ((Sc.filter fun c ↦ hammingDist c x = 1) : Set (Fin m → ZMod 2)) =
          {c : Fin m → ZMod 2 | hammingDist x c = 1 ∧ c ∈ C_hat} := by
        ext c; simp [Sc, hammingDist_comm, and_comm]
      rw [← Set.ncard_coe_finset, hfilt, ← codeNeighborCount_def]
      simpa using (hnon x (Set.mem_toFinset.mp hx)).1
    omega
  have hedge : Sc.card * (m - 2) = Sn.card := by rw [← hleft, Finset.sum_comm, hright]
  calc
    2 ^ m = Sc.card + Sc.card * (m - 2) := by rw [← htot, hedge]
    _ = Sc.card * (1 + (m - 2)) := by ring
    _ = (m - 1) * Nat.card C_hat := by
      rw [show 1 + (m - 2) = m - 1 by omega, mul_comm, card_toFinset_eq_natCard]

/-- Every `(m, M')` diamond code satisfies `m = 2 ^ r + 1` and `M' = 2 * 2 ^ (2 ^ r - r)` for some
`1 ≤ r`. -/
theorem lem_paramSCR_general {m M' : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) (hM : Nat.card C_hat = M') :
    ∃ r : ℕ, 1 ≤ r ∧ m = 2 ^ r + 1 ∧ M' = 2 * 2 ^ (2 ^ r - r) := by
  have hm3 : 3 ≤ m := three_le_of_isDiamondCode hD
  have heq := two_pow_eq_pred_mul_natCard_of_isDiamondCode hD
  rw [hM] at heq
  obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨M', heq⟩
  have hr1 : 1 ≤ r := by
    rcases r with _ | r
    · simp at hr_eq; omega
    · omega
  have hm_eq : m = 2 ^ r + 1 := by omega
  have hr_le : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
  have hpow : 2 ^ (2 ^ r + 1) = 2 ^ r * (2 * 2 ^ (2 ^ r - r)) := by
    rw [show 2 ^ r + 1 = r + (1 + (2 ^ r - r)) by omega, pow_add, pow_add, pow_one]
  rw [hr_eq, hm_eq, hpow] at heq
  exact ⟨r, hr1, hm_eq, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r) heq.symm⟩

/-- Every `(m, M')` diamond code of length `4 ≤ m` satisfies `m = 2 ^ r + 1` and
`M' = 2 * 2 ^ (2 ^ r - r)` for some `2 ≤ r`. -/
theorem lem_paramSCR {m M' : ℕ} (hm : 4 ≤ m) {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) (hM : Nat.card C_hat = M') :
    ∃ r : ℕ, 2 ≤ r ∧ m = 2 ^ r + 1 ∧ M' = 2 * 2 ^ (2 ^ r - r) := by
  obtain ⟨r, hr1, hm_eq, hM_eq⟩ := lem_paramSCR_general hD hM
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr_one : r = 1 := by omega
    subst hr_one; norm_num at hm_eq; omega
  exact ⟨r, hr2, hm_eq, hM_eq⟩

/-- Every diamond code of length `2 ^ r + 1` has cardinality `2 * 2 ^ (2 ^ r - r)`. -/
theorem natCard_eq_of_isDiamondCode_pow {r : ℕ} {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hD : IsDiamondCode C_hat) : Nat.card C_hat = 2 * 2 ^ (2 ^ r - r) := by
  have heq := two_pow_eq_pred_mul_natCard_of_isDiamondCode hD
  have hr_le : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
  have hpow : 2 ^ (2 ^ r + 1) = 2 ^ r * (2 * 2 ^ (2 ^ r - r)) := by
    rw [show 2 ^ r + 1 = r + (1 + (2 ^ r - r)) by omega, pow_add, pow_add, pow_one]
  rw [Nat.add_sub_cancel, hpow] at heq
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r) heq.symm

/-! ### 3. Hypercube `4`-Cycles and Reverse Parity-Slice ENP1CC Correspondence -/

/-- The `4`-cycle component `{u ∈ C_hat | hammingDist c u ≤ 2}` of a codeword `c` in `C_hat`. -/
def diamondCycleOf {m : ℕ} (C_hat : Set (Fin m → ZMod 2)) (c : Fin m → ZMod 2) :
    Set (Fin m → ZMod 2) :=
  {u ∈ C_hat | hammingDist c u ≤ 2}

theorem diamondCycleOf_def {m : ℕ} (C_hat : Set (Fin m → ZMod 2)) (c : Fin m → ZMod 2) :
    diamondCycleOf C_hat c = {u ∈ C_hat | hammingDist c u ≤ 2} := by rfl

@[simp]
theorem mem_diamondCycleOf {m : ℕ} {C_hat : Set (Fin m → ZMod 2)} {c u : Fin m → ZMod 2} :
    u ∈ diamondCycleOf C_hat c ↔ u ∈ C_hat ∧ hammingDist c u ≤ 2 := by rfl

private theorem hammingDist_add_single_one {m : ℕ} (x : Fin m → ZMod 2) (a : Fin m) :
    hammingDist x (x + Pi.single a 1) = 1 :=
  (hammingDist_eq_one_iff_exists_single x _).mpr ⟨a, rfl⟩

private theorem hammingDist_add_two_single {m : ℕ} (x : Fin m → ZMod 2) {a b : Fin m}
    (hab : a ≠ b) :
    hammingDist x (x + Pi.single a 1 + Pi.single b 1) = 2 := by
  let ea : Fin m → ZMod 2 := Pi.single a 1
  let eb : Fin m → ZMod 2 := Pi.single b 1
  change hammingDist x (x + ea + eb) = 2
  rw [add_assoc, ← add_zero x, add_assoc x 0 _, zero_add, hammingDist_add_left_zmod2,
    hammingDist_zero_left]
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (ea + eb) i ≠ 0) = {a, b} := by
    ext i
    by_cases hia : i = a
    · subst hia; simp [ea, eb, hab]
    · by_cases hib : i = b
      · subst hib; simp [ea, eb, hia]
      · simp [ea, eb, hia, hib]
  change (Finset.univ.filter fun i : Fin m ↦ (ea + eb) i ≠ 0).card = 2
  rw [hfilt, Finset.card_pair hab]

private theorem hammingDist_pair_single {m : ℕ} (x : Fin m → ZMod 2) {a b : Fin m}
    (hab : a ≠ b) :
    hammingDist (x + Pi.single a 1) (x + Pi.single b 1) = 2 := by
  have hsum : x + Pi.single b 1 = (x + Pi.single a 1) + Pi.single a 1 + Pi.single b 1 := by
    rw [add_assoc x (Pi.single a 1) (Pi.single a 1), zmod2_add_self_vec, add_zero]
  rw [hsum]; exact hammingDist_add_two_single (x + Pi.single a 1) hab

private theorem exists_diamond_square {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) {c : Fin m → ZMod 2} (hc : c ∈ C_hat) :
    ∃ a b : Fin m, a ≠ b ∧
      diamondCycleOf C_hat c =
        {c, c + Pi.single a 1, c + Pi.single a 1 + Pi.single b 1, c + Pi.single b 1} ∧
      (∀ u ∈ diamondCycleOf C_hat c, ∀ d ∈ C_hat, d ∉ diamondCycleOf C_hat c →
        3 ≤ hammingDist u d) := by
  rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
  rcases hD with ⟨_, _, hcode, hnon⟩
  have hcnt2 : ({y : Fin m → ZMod 2 | hammingDist c y = 1 ∧ y ∈ C_hat}).ncard = 2 := by
    simpa [codeNeighborCount_def] using (hcode c hc).1
  obtain ⟨u₁, u₂, hu12, hN_c⟩ := Set.ncard_eq_two.mp hcnt2
  have hu₁_mem : hammingDist c u₁ = 1 ∧ u₁ ∈ C_hat := by
    change u₁ ∈ {y : Fin m → ZMod 2 | hammingDist c y = 1 ∧ y ∈ C_hat}
    rw [hN_c]; simp
  have hu₂_mem : hammingDist c u₂ = 1 ∧ u₂ ∈ C_hat := by
    change u₂ ∈ {y : Fin m → ZMod 2 | hammingDist c y = 1 ∧ y ∈ C_hat}
    rw [hN_c]; simp
  obtain ⟨a, rfl⟩ := (hammingDist_eq_one_iff_exists_single c u₁).mp hu₁_mem.1
  obtain ⟨b, rfl⟩ := (hammingDist_eq_one_iff_exists_single c u₂).mp hu₂_mem.1
  have hab : a ≠ b := fun h ↦ hu12 (by rw [h])
  let ea : Fin m → ZMod 2 := Pi.single a 1
  let eb : Fin m → ZMod 2 := Pi.single b 1
  let c' : Fin m → ZMod 2 := c + ea + eb
  have hd_u1_c' : hammingDist (c + ea) c' = 1 := hammingDist_add_single_one (c + ea) b
  have hd_u2_c' : hammingDist (c + eb) c' = 1 := by
    have halt : c' = (c + eb) + ea := by simp [c', add_assoc, add_comm ea eb]
    exact halt ▸ hammingDist_add_single_one (c + eb) a
  have hc'_in : c' ∈ C_hat := by
    by_contra hc'_not
    have hsub : ({c + ea, c + eb} : Set (Fin m → ZMod 2)) ⊆
        {y : Fin m → ZMod 2 | hammingDist c' y = 1 ∧ y ∈ C_hat} := by
      intro y hy; rcases hy with rfl | rfl
      · exact ⟨by rwa [hammingDist_comm], hu₁_mem.2⟩
      · exact ⟨by rwa [hammingDist_comm], hu₂_mem.2⟩
    have hle_nc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hu12, ← codeNeighborCount_def] at hle_nc
    have h1 : codeNeighborCount C_hat c' = 1 := by simpa using (hnon c' hc'_not).1
    omega
  let Q : Set (Fin m → ZMod 2) := {c, c + ea, c', c + eb}
  have hQ_sub : Q ⊆ C_hat := by
    intro v hvQ; rcases hvQ with hv | hv | hv | hv <;> subst v
    exacts [hc, hu₁_mem.2, hc'_in, hu₂_mem.2]
  have hd_c_c' : hammingDist c c' = 2 := hammingDist_add_two_single c hab
  have hcc'_ne : c ≠ c' := fun h ↦ by rw [← h, hammingDist_self] at hd_c_c'; omega
  have hQ_closed_one : ∀ v ∈ Q, ∀ y ∈ C_hat, hammingDist v y = 1 → y ∈ Q := by
    have haux : ∀ v w₁ w₂ : Fin m → ZMod 2, v ∈ C_hat → w₁ ∈ Q → w₂ ∈ Q → w₁ ≠ w₂ →
        hammingDist v w₁ = 1 → hammingDist v w₂ = 1 →
        ∀ y ∈ C_hat, hammingDist v y = 1 → y ∈ Q := by
      intro v w₁ w₂ hv hw₁ hw₂ hw12 hd1 hd2 y hy hvy
      have hpair_sub : ({w₁, w₂} : Set (Fin m → ZMod 2)) ⊆
          {z : Fin m → ZMod 2 | hammingDist v z = 1 ∧ z ∈ C_hat} := by
        intro z hz; rcases hz with rfl | rfl
        exacts [⟨hd1, hQ_sub hw₁⟩, ⟨hd2, hQ_sub hw₂⟩]
      have hcnt_v : ({z : Fin m → ZMod 2 | hammingDist v z = 1 ∧ z ∈ C_hat}).ncard = 2 := by
        simpa [codeNeighborCount_def] using (hcode v hv).1
      have heq_pair := Set.eq_of_subset_of_ncard_le hpair_sub
        (by rw [hcnt_v, Set.ncard_pair hw12]) (Set.toFinite _)
      have hy_mem : y ∈ ({w₁, w₂} : Set (Fin m → ZMod 2)) := heq_pair ▸ ⟨hvy, hy⟩
      rcases hy_mem with rfl | rfl <;> assumption
    intro v hvQ y hy hvy; rcases hvQ with hv | hv | hv | hv <;> subst v
    · exact haux c (c + ea) (c + eb) hc (by simp [Q]) (by simp [Q]) hu12
        hu₁_mem.1 hu₂_mem.1 y hy hvy
    · exact haux (c + ea) c c' hu₁_mem.2 (by simp [Q]) (by simp [Q]) hcc'_ne
        (by rw [hammingDist_comm]; exact hu₁_mem.1) hd_u1_c' y hy hvy
    · exact haux c' (c + ea) (c + eb) hc'_in (by simp [Q]) (by simp [Q]) hu12
        (by rwa [hammingDist_comm]) (by rwa [hammingDist_comm]) y hy hvy
    · exact haux (c + eb) c c' hu₂_mem.2 (by simp [Q]) (by simp [Q]) hcc'_ne
        (by rw [hammingDist_comm]; exact hu₂_mem.1) hd_u2_c' y hy hvy
  have hQ_dist3 : ∀ u ∈ Q, ∀ d ∈ C_hat, d ∉ Q → 3 ≤ hammingDist u d := by
    intro u hu d hd hd_not
    by_contra hlt3
    have hne0 : hammingDist u d ≠ 0 := fun h0 ↦ hd_not (hammingDist_eq_zero.mp h0 ▸ hu)
    have hne1 : hammingDist u d ≠ 1 := fun h1 ↦ hd_not (hQ_closed_one u hu d hd h1)
    have hd2 : hammingDist u d = 2 := by omega
    have hnorm2 : hammingNorm (u + d) = 2 := by
      have : u + d = u - d := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply]
        generalize u i = p; generalize d i = q; revert p q; decide
      rwa [this, ← hammingDist_eq_hammingNorm_sub]
    obtain ⟨i, j, _, hij_eq⟩ := eq_single_add_single_of_hammingNorm_eq_two hnorm2
    have hd_eq : d = u + Pi.single i 1 + Pi.single j 1 := by
      rw [← zmod2_add_cancel_vec u d, hij_eq, add_assoc]
    let z : Fin m → ZMod 2 := u + Pi.single i 1
    have huz : hammingDist u z = 1 := hammingDist_add_single_one u i
    have hzd : hammingDist z d = 1 := hd_eq ▸ hammingDist_add_single_one z j
    by_cases hz : z ∈ C_hat
    · exact hd_not (hQ_closed_one z (hQ_closed_one u hu z hz huz) d hd hzd)
    · have hud_ne : u ≠ d := fun h ↦ by rw [h, hammingDist_self] at hd2; omega
      have hsub : ({u, d} : Set (Fin m → ZMod 2)) ⊆
          {y : Fin m → ZMod 2 | hammingDist z y = 1 ∧ y ∈ C_hat} := by
        intro y hy; rcases hy with rfl | rfl
        exacts [⟨by rwa [hammingDist_comm], hQ_sub hu⟩, ⟨hzd, hd⟩]
      have hle_nc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hud_ne, ← codeNeighborCount_def] at hle_nc
      have h1 : codeNeighborCount C_hat z = 1 := by simpa using (hnon z hz).1
      omega
  have hQ_eq : diamondCycleOf C_hat c = Q := by
    ext u; rw [mem_diamondCycleOf]
    refine ⟨fun ⟨huC, hdu⟩ ↦ ?_, fun huQ ↦ ⟨hQ_sub huQ, ?_⟩⟩
    · by_contra hu_not; have := hQ_dist3 c (by simp [Q]) u huC hu_not; omega
    · rcases huQ with hu | hu | hu | hu <;> subst u
      · simp
      · exact hu₁_mem.1.le.trans (by omega)
      · exact hd_c_c'.le
      · exact hu₂_mem.1.le.trans (by omega)
  exact ⟨a, b, hab, hQ_eq, by rwa [hQ_eq]⟩

/-- Every codeword of a diamond code lies in a hypercube `4`-cycle `diamondCycleOf C_hat c`
contained in `C_hat`. -/
theorem isHypercubeFourCycle_diamondCycleOf {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) {c : Fin m → ZMod 2} (hc : c ∈ C_hat) :
    IsHypercubeFourCycle (diamondCycleOf C_hat c) ∧
      diamondCycleOf C_hat c ⊆ C_hat ∧
      c ∈ diamondCycleOf C_hat c := by
  obtain ⟨a, b, hab, hQ, _⟩ := exists_diamond_square hD hc
  let ea : Fin m → ZMod 2 := Pi.single a 1
  let eb : Fin m → ZMod 2 := Pi.single b 1
  refine ⟨?_, fun u hu ↦ (mem_diamondCycleOf.mp hu).1, mem_diamondCycleOf.mpr ⟨hc, by simp⟩⟩
  rw [isHypercubeFourCycle_def]
  refine ⟨c, c + ea, c + ea + eb, c + eb, hQ, hammingDist_add_single_one c a,
    hammingDist_add_single_one (c + ea) b, ?_,
    by rw [hammingDist_comm]; exact hammingDist_add_single_one c b,
    hammingDist_add_two_single c hab, hammingDist_pair_single c hab⟩
  have halt : c + ea + eb = (c + eb) + ea := by simp [add_assoc, add_comm ea eb]
  rw [halt, hammingDist_comm]; exact hammingDist_add_single_one (c + eb) a

private theorem hammingNorm_add_single_of_eq_zero {m : ℕ} {w : Fin m → ZMod 2} {a : Fin m}
    (hwa : w a = 0) :
    hammingNorm (w + Pi.single a 1) = hammingNorm w + 1 := by
  let ea : Fin m → ZMod 2 := Pi.single a 1
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (w + ea) i ≠ 0) =
      insert a (Finset.univ.filter fun i : Fin m ↦ w i ≠ 0) := by
    ext i; by_cases hi : i = a
    · subst hi; simp [ea, hwa]
    · simp [ea, hi]
  have hnot_mem : a ∉ Finset.univ.filter (fun i : Fin m ↦ w i ≠ 0) := by simp [hwa]
  change (Finset.univ.filter fun i : Fin m ↦ (w + ea) i ≠ 0).card = hammingNorm w + 1
  rw [hfilt, Finset.card_insert_of_notMem hnot_mem]; rfl

private theorem weightDistribution_four_square {m : ℕ} {w₀ : Fin m → ZMod 2} {a b : Fin m}
    (hab : a ≠ b) (ha : w₀ a = 0) (hb : w₀ b = 0) :
    let ea : Fin m → ZMod 2 := Pi.single a 1
    let eb : Fin m → ZMod 2 := Pi.single b 1
    let Q : Set (Fin m → ZMod 2) := {w₀, w₀ + ea, w₀ + ea + eb, w₀ + eb}
    hammingNorm w₀ ≤ m - 2 ∧
      Q.weightDistribution (hammingNorm w₀) = 1 ∧
      Q.weightDistribution (hammingNorm w₀ + 1) = 2 ∧
      Q.weightDistribution (hammingNorm w₀ + 2) = 1 := by
  intro ea eb Q
  have hsub : (Finset.univ.filter fun i : Fin m ↦ w₀ i ≠ 0) ⊆ (Finset.univ.erase a).erase b := by
    intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun hbi ↦ hi.2 (hbi ▸ hb), fun hai ↦ hi.2 (hai ▸ ha), Finset.mem_univ i⟩
  have hk_le : hammingNorm w₀ ≤ m - 2 := by
    have hle := Finset.card_le_card hsub
    have hb_mem : b ∈ (Finset.univ : Finset (Fin m)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hwt_ea : hammingNorm (w₀ + ea) = hammingNorm w₀ + 1 := hammingNorm_add_single_of_eq_zero ha
  have hwt_eb : hammingNorm (w₀ + eb) = hammingNorm w₀ + 1 := hammingNorm_add_single_of_eq_zero hb
  have hwt_eab : hammingNorm (w₀ + ea + eb) = hammingNorm w₀ + 2 := by
    rw [hammingNorm_add_single_of_eq_zero (by simp [ea, hab.symm, hb]), hwt_ea]
  have hne_ab : w₀ + ea ≠ w₀ + eb := fun h ↦ hab (add_single_one_injective w₀ h)
  refine ⟨hk_le, ?_, ?_, ?_⟩
  · rw [Set.weightDistribution_def]
    change Nat.card ↑{x : Fin m → ZMod 2 | x ∈ Q ∧ hammingNorm x = hammingNorm w₀} = 1
    rw [Nat.card_coe_set_eq]
    have hset : {x : Fin m → ZMod 2 | x ∈ Q ∧ hammingNorm x = hammingNorm w₀} = {w₀} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxQ, hwx⟩ ↦ ?_, ?_⟩
      · rcases hxQ with rfl | rfl | rfl | rfl <;> first | rfl | omega
      · rintro rfl; exact ⟨by simp [Q], rfl⟩
    rw [hset, Set.ncard_singleton]
  · rw [Set.weightDistribution_def]
    change Nat.card ↑{x : Fin m → ZMod 2 | x ∈ Q ∧ hammingNorm x = hammingNorm w₀ + 1} = 2
    rw [Nat.card_coe_set_eq]
    have hset : {x : Fin m → ZMod 2 | x ∈ Q ∧ hammingNorm x = hammingNorm w₀ + 1} =
        {w₀ + ea, w₀ + eb} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxQ, hwx⟩ ↦ ?_, ?_⟩
      · rcases hxQ with rfl | rfl | rfl | rfl
        · omega
        · exact Or.inl rfl
        · omega
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> [exact ⟨by simp [Q], hwt_ea⟩; exact ⟨by simp [Q], hwt_eb⟩]
    rw [hset, Set.ncard_pair hne_ab]
  · rw [Set.weightDistribution_def]
    change Nat.card ↑{x : Fin m → ZMod 2 | x ∈ Q ∧ hammingNorm x = hammingNorm w₀ + 2} = 1
    rw [Nat.card_coe_set_eq]
    have hset : {x : Fin m → ZMod 2 | x ∈ Q ∧ hammingNorm x = hammingNorm w₀ + 2} =
        {w₀ + ea + eb} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxQ, hwx⟩ ↦ ?_, ?_⟩
      · rcases hxQ with rfl | rfl | rfl | rfl <;> first | rfl | omega
      · rintro rfl; exact ⟨by simp [Q], hwt_eab⟩
    rw [hset, Set.ncard_singleton]

/-- Each `4`-cycle `diamondCycleOf C_hat c` in a diamond code of length `m` has weight profile
`(1, 2, 1)` on `(k, k + 1, k + 2)` for some `k ≤ m - 2`. -/
theorem weightDistribution_diamondCycleOf {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) {c : Fin m → ZMod 2} (hc : c ∈ C_hat) :
    ∃ k ≤ m - 2,
      (diamondCycleOf C_hat c).weightDistribution k = 1 ∧
      (diamondCycleOf C_hat c).weightDistribution (k + 1) = 2 ∧
      (diamondCycleOf C_hat c).weightDistribution (k + 2) = 1 := by
  obtain ⟨a, b, hab, hQ, _⟩ := exists_diamond_square hD hc
  let ea : Fin m → ZMod 2 := Pi.single a 1
  let eb : Fin m → ZMod 2 := Pi.single b 1
  let w₀ : Fin m → ZMod 2 := c + (if c a = 1 then ea else 0) + (if c b = 1 then eb else 0)
  have hw₀a : w₀ a = 0 := by
    rcases zmod2_eq_zero_or_one_val (c a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one_val (c b) with hb | hb <;>
      simp [w₀, ea, eb, ha, hb, hab, zmod2_add_self_val]
  have hw₀b : w₀ b = 0 := by
    rcases zmod2_eq_zero_or_one_val (c a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one_val (c b) with hb | hb <;>
      simp [w₀, ea, eb, ha, hb, hab.symm, zmod2_add_self_val]
  have hQ_eq : diamondCycleOf C_hat c = {w₀, w₀ + ea, w₀ + ea + eb, w₀ + eb} := by
    rw [hQ]
    change ({c, c + ea, c + ea + eb, c + eb} : Set _) = {w₀, w₀ + ea, w₀ + ea + eb, w₀ + eb}
    have hea2 : ea + ea = 0 := zmod2_add_self_vec ea
    have heb2 : eb + eb = 0 := zmod2_add_self_vec eb
    rcases zmod2_eq_zero_or_one_val (c a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one_val (c b) with hb | hb
    · have hw1 : w₀ = c := by simp [w₀, ha, hb]
      rw [hw1]
    · have hw1 : w₀ = c + eb := by simp [w₀, ha, hb]
      have hw2 : w₀ + ea = c + ea + eb := by rw [hw1]; abel
      have hw3 : w₀ + ea + eb = c + ea := by rw [hw2, add_assoc (c + ea) eb eb, heb2, add_zero]
      have hw4 : w₀ + eb = c := by rw [hw1, add_assoc, heb2, add_zero]
      rw [hw3, hw2, hw4, hw1]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · have hw1 : w₀ = c + ea := by simp [w₀, ha, hb]
      have hw2 : w₀ + ea = c := by rw [hw1, add_assoc, hea2, add_zero]
      have hw3 : w₀ + ea + eb = c + eb := by rw [hw2]
      have hw4 : w₀ + eb = c + ea + eb := by rw [hw1]
      rw [hw3, hw2, hw4, hw1]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · have hw1 : w₀ = c + ea + eb := by simp [w₀, ha, hb]
      have hw2 : w₀ + ea = c + eb := by
        calc
          w₀ + ea = c + ea + eb + ea := by rw [hw1]
          _ = c + eb + (ea + ea) := by abel
          _ = c + eb := by rw [hea2, add_zero]
      have hw3 : w₀ + ea + eb = c := by rw [hw2, add_assoc, heb2, add_zero]
      have hw4 : w₀ + eb = c + ea := by rw [hw1, add_assoc (c + ea) eb eb, heb2, add_zero]
      rw [hw3, hw2, hw4, hw1]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  obtain ⟨hk, h0, h1, h2⟩ := weightDistribution_four_square hab hw₀a hw₀b
  rw [← hQ_eq] at h0 h1 h2
  exact ⟨hammingNorm w₀, hk, h0, h1, h2⟩

/-- Every codeword outside `diamondCycleOf C_hat c` has Hamming distance at least `3` from every
word in `diamondCycleOf C_hat c`. -/
theorem three_le_hammingDist_of_notMem_diamondCycleOf {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) {c u d : Fin m → ZMod 2} (hc : c ∈ C_hat)
    (hu : u ∈ diamondCycleOf C_hat c) (hd : d ∈ C_hat) (hd_not : d ∉ diamondCycleOf C_hat c) :
    3 ≤ hammingDist u d := by
  exact (exists_diamond_square hD hc).choose_spec.choose_spec.2.2 u hu d hd hd_not

/-- Two `4`-cycles in a diamond code are either equal or disjoint. -/
theorem eq_or_disjoint_diamondCycleOf {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) {c₁ c₂ : Fin m → ZMod 2} (hc₁ : c₁ ∈ C_hat) (hc₂ : c₂ ∈ C_hat) :
    diamondCycleOf C_hat c₁ = diamondCycleOf C_hat c₂ ∨
      Disjoint (diamondCycleOf C_hat c₁) (diamondCycleOf C_hat c₂) := by
  have htrans : ∀ {x y : Fin m → ZMod 2}, x ∈ C_hat → y ∈ diamondCycleOf C_hat x →
      diamondCycleOf C_hat y = diamondCycleOf C_hat x := by
    intro x y hx hy
    obtain ⟨a, b, hab, hQx, hdistx⟩ := exists_diamond_square hD hx
    let ea : Fin m → ZMod 2 := Pi.single a 1
    let eb : Fin m → ZMod 2 := Pi.single b 1
    have hagree : ∀ w ∈ ({x, x + ea, x + ea + eb, x + eb} : Set (Fin m → ZMod 2)),
        ∀ i : Fin m, i ≠ a → i ≠ b → w i = x i := by
      intro w hw i hia hib
      rcases hw with rfl | rfl | rfl | rfl <;> simp [ea, eb, hia, hib]
    ext z; rw [mem_diamondCycleOf]
    refine ⟨fun ⟨hzC, hzy⟩ ↦ ?_, fun hzQ ↦ ⟨(mem_diamondCycleOf.mp hzQ).1, ?_⟩⟩
    · by_contra hz_not; have := hdistx y hy z hzC hz_not; omega
    · rw [hQx] at hy hzQ
      have hsub : (Finset.univ.filter fun i : Fin m ↦ y i ≠ z i) ⊆ {a, b} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact hi.2 (by rw [hagree y hy i hnot.1 hnot.2, hagree z hzQ i hnot.1 hnot.2])
      exact (Finset.card_le_card hsub).trans (Finset.card_pair hab).le
  by_cases hdisj : Disjoint (diamondCycleOf C_hat c₁) (diamondCycleOf C_hat c₂)
  · exact Or.inr hdisj
  · left
    obtain ⟨u, hu₁, hu₂⟩ := Set.not_disjoint_iff.mp hdisj
    rw [← htrans hc₁ hu₁, ← htrans hc₂ hu₂]

/-- Decomposition of an `(n + 1, 2M)` diamond code (`n = 2 ^ r`) into pairwise disjoint
hypercube `4`-cycles at pairwise distance at least `3` with consecutive weight profile
`(1, 2, 1)`. -/
theorem cor_CodeCycles {r : ℕ} {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hD : IsDiamondCode C_hat) :
    (∀ c ∈ C_hat,
      IsHypercubeFourCycle (diamondCycleOf C_hat c) ∧
        diamondCycleOf C_hat c ⊆ C_hat ∧
        c ∈ diamondCycleOf C_hat c) ∧
    (∀ c ∈ C_hat,
      ∃ k ≤ 2 ^ r - 1,
        (diamondCycleOf C_hat c).weightDistribution k = 1 ∧
        (diamondCycleOf C_hat c).weightDistribution (k + 1) = 2 ∧
        (diamondCycleOf C_hat c).weightDistribution (k + 2) = 1) ∧
    (∀ c ∈ C_hat, ∀ u ∈ diamondCycleOf C_hat c, ∀ d ∈ C_hat,
      d ∉ diamondCycleOf C_hat c → 3 ≤ hammingDist u d) ∧
    (∀ c₁ ∈ C_hat, ∀ c₂ ∈ C_hat,
      diamondCycleOf C_hat c₁ = diamondCycleOf C_hat c₂ ∨
        Disjoint (diamondCycleOf C_hat c₁) (diamondCycleOf C_hat c₂)) := by
  refine ⟨fun c hc ↦ isHypercubeFourCycle_diamondCycleOf hD hc, fun c hc ↦ ?_,
    fun c hc u hu d hd hd_not ↦ three_le_hammingDist_of_notMem_diamondCycleOf hD hc hu hd hd_not,
    fun c₁ hc₁ c₂ hc₂ ↦ eq_or_disjoint_diamondCycleOf hD hc₁ hc₂⟩
  obtain ⟨k, hk, hk0, hk1, hk2⟩ := weightDistribution_diamondCycleOf hD hc
  exact ⟨k, by omega, hk0, hk1, hk2⟩

private theorem wordParity_single_one {m : ℕ} (i : Fin m) :
    wordParity (Pi.single i (1 : ZMod 2)) = 1 := by
  rw [wordParity_def, Fintype.sum_eq_single i] <;> simp +contextual

private theorem wordParity_of_hammingDist_eq_one {m : ℕ} {x y : Fin m → ZMod 2}
    (hd : hammingDist x y = 1) : wordParity y = wordParity x + 1 := by
  obtain ⟨i, rfl⟩ := (hammingDist_eq_one_iff_exists_single x y).mp hd
  rw [wordParity_add, wordParity_single_one]

private theorem midwordSet_paritySlice {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) (p : ZMod 2) :
    midwordSet {c ∈ C_hat | wordParity c = p} = {c ∈ C_hat | wordParity c = p + 1} := by
  rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
  rcases hD with ⟨_, _, hcode, hnon⟩
  ext x; rw [mem_midwordSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c₁, ⟨hc₁, hp₁⟩, c₂, ⟨hc₂, _⟩, hmid⟩
    rw [isMidwordOfPair_def] at hmid
    rcases hmid with ⟨hd12, hd1x, hd2x⟩
    refine ⟨?_, by rw [wordParity_of_hammingDist_eq_one hd1x, hp₁]⟩
    by_contra hx_not
    have hc12_ne : c₁ ≠ c₂ := fun h ↦ by rw [h, hammingDist_self] at hd12; omega
    have hsub : ({c₁, c₂} : Set (Fin m → ZMod 2)) ⊆
        {y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C_hat} := by
      intro y hy; rcases hy with rfl | rfl
      exacts [⟨by rwa [hammingDist_comm], hc₁⟩, ⟨by rwa [hammingDist_comm], hc₂⟩]
    have hle_nc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hc12_ne, ← codeNeighborCount_def] at hle_nc
    have h1 : codeNeighborCount C_hat x = 1 := by simpa using (hnon x hx_not).1
    omega
  · rintro ⟨hx, hpx⟩
    have hcnt2 : ({y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C_hat}).ncard = 2 := by
      simpa [codeNeighborCount_def] using (hcode x hx).1
    obtain ⟨u₁, u₂, hu12, hN⟩ := Set.ncard_eq_two.mp hcnt2
    have hu₁ : hammingDist x u₁ = 1 ∧ u₁ ∈ C_hat := by
      change u₁ ∈ {y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C_hat}
      rw [hN]; simp
    have hu₂ : hammingDist x u₂ = 1 ∧ u₂ ∈ C_hat := by
      change u₂ ∈ {y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C_hat}
      rw [hN]; simp
    obtain ⟨a, rfl⟩ := (hammingDist_eq_one_iff_exists_single x u₁).mp hu₁.1
    obtain ⟨b, rfl⟩ := (hammingDist_eq_one_iff_exists_single x u₂).mp hu₂.1
    have hab : a ≠ b := fun h ↦ hu12 (by rw [h])
    have hp_step : p + 1 + 1 = p := by rw [add_assoc, zmod2_add_self_val, add_zero]
    refine ⟨x + Pi.single a 1,
      ⟨hu₁.2, by rw [wordParity_of_hammingDist_eq_one hu₁.1, hpx, hp_step]⟩,
      x + Pi.single b 1,
      ⟨hu₂.2, by rw [wordParity_of_hammingDist_eq_one hu₂.1, hpx, hp_step]⟩, ?_⟩
    rw [isMidwordOfPair_def]
    exact ⟨hammingDist_pair_single x hab,
      by rw [hammingDist_comm]; exact hu₁.1, by rw [hammingDist_comm]; exact hu₂.1⟩

/-- The midword set of the even-weight slice of a diamond code equals its odd-weight slice. -/
theorem midwordSet_evenSlice_of_isDiamondCode {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) :
    midwordSet {c ∈ C_hat | Even (hammingNorm c)} = {c ∈ C_hat | Odd (hammingNorm c)} := by
  simp_rw [← wordParity_eq_zero_iff_even, ← wordParity_eq_one_iff_odd]
  simpa using midwordSet_paritySlice hD 0

/-- The midword set of the odd-weight slice of a diamond code equals its even-weight slice. -/
theorem midwordSet_oddSlice_of_isDiamondCode {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) :
    midwordSet {c ∈ C_hat | Odd (hammingNorm c)} = {c ∈ C_hat | Even (hammingNorm c)} := by
  simp_rw [← wordParity_eq_zero_iff_even, ← wordParity_eq_one_iff_odd]
  simpa [zmod2_add_self_val] using midwordSet_paritySlice hD 1

/-- In any diamond code, the even-weight and odd-weight slices have equal cardinality. -/
theorem natCard_evenSlice_eq_oddSlice_of_isDiamondCode {m : ℕ}
    {C_hat : Set (Fin m → ZMod 2)} (hD : IsDiamondCode C_hat) :
    Nat.card {c ∈ C_hat | Even (hammingNorm c)} =
      Nat.card {c ∈ C_hat | Odd (hammingNorm c)} := by
  classical
  rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
  rcases hD with ⟨_, _, hcode, _⟩
  let Se : Finset (Fin m → ZMod 2) := {c ∈ C_hat | Even (hammingNorm c)}.toFinset
  let So : Finset (Fin m → ZMod 2) := {c ∈ C_hat | Odd (hammingNorm c)}.toFinset
  have hleft : (∑ c ∈ Se, ∑ y ∈ So, if hammingDist c y = 1 then (1 : ℕ) else 0) =
      Se.card * 2 := by
    refine Finset.sum_const_nat fun c hc ↦ ?_
    rw [Set.mem_toFinset] at hc; rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : ((So.filter fun y ↦ hammingDist c y = 1) : Set (Fin m → ZMod 2)) =
        {y : Fin m → ZMod 2 | hammingDist c y = 1 ∧ y ∈ C_hat} := by
      ext y; simp only [Finset.coe_filter, Set.mem_toFinset, Set.mem_ofPred_eq, So]
      refine ⟨fun ⟨⟨hyC, _⟩, hd⟩ ↦ ⟨hd, hyC⟩, fun ⟨hd, hyC⟩ ↦ ⟨⟨hyC, ?_⟩, hd⟩⟩
      rw [← wordParity_eq_one_iff_odd, wordParity_of_hammingDist_eq_one hd,
        wordParity_eq_zero_iff_even.mpr hc.2, zero_add]
    rw [← Set.ncard_coe_finset, hfilt, ← codeNeighborCount_def]
    simpa using (hcode c hc.1).1
  have hright : (∑ y ∈ So, ∑ c ∈ Se, if hammingDist c y = 1 then (1 : ℕ) else 0) =
      So.card * 2 := by
    refine Finset.sum_const_nat fun y hy ↦ ?_
    rw [Set.mem_toFinset] at hy; rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : ((Se.filter fun c ↦ hammingDist c y = 1) : Set (Fin m → ZMod 2)) =
        {c : Fin m → ZMod 2 | hammingDist y c = 1 ∧ c ∈ C_hat} := by
      ext c; simp only [Finset.coe_filter, Set.mem_toFinset, Set.mem_ofPred_eq, Se,
        hammingDist_comm c y]
      refine ⟨fun ⟨⟨hcC, _⟩, hd⟩ ↦ ⟨hd, hcC⟩, fun ⟨hd, hcC⟩ ↦ ⟨⟨hcC, ?_⟩, hd⟩⟩
      rw [← wordParity_eq_zero_iff_even, wordParity_of_hammingDist_eq_one hd,
        wordParity_eq_one_iff_odd.mpr hy.2, zmod2_add_self_val]
    rw [← Set.ncard_coe_finset, hfilt, ← codeNeighborCount_def]
    simpa using (hcode y hy.1).1
  have heq : Se.card * 2 = So.card * 2 := by rw [← hleft, Finset.sum_comm, hright]
  have hcard : Se.card = So.card := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) heq
  dsimp only [Se, So] at hcard
  rwa [card_toFinset_eq_natCard, card_toFinset_eq_natCard] at hcard

/-- For a diamond code of length `2 ^ r + 1`, both the even-weight and odd-weight slices have
cardinality `2 ^ (2 ^ r - r)`. -/
theorem natCard_slices_of_isDiamondCode_pow {r : ℕ}
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD : IsDiamondCode C_hat) :
    Nat.card {c ∈ C_hat | Even (hammingNorm c)} = 2 ^ (2 ^ r - r) ∧
      Nat.card {c ∈ C_hat | Odd (hammingNorm c)} = 2 ^ (2 ^ r - r) := by
  have htot := natCard_eq_of_isDiamondCode_pow hD
  have heq := natCard_evenSlice_eq_oddSlice_of_isDiamondCode hD
  have hdisj : Disjoint {c ∈ C_hat | Even (hammingNorm c)} {c ∈ C_hat | Odd (hammingNorm c)} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (Nat.not_even_iff_odd.mpr h₂.2) h₁.2
  have hunion :
      {c ∈ C_hat | Even (hammingNorm c)} ∪ {c ∈ C_hat | Odd (hammingNorm c)} = C_hat := by
    ext c; simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases Nat.even_or_odd (hammingNorm c) with h | h <;> tauto
  have hsum : Nat.card {c ∈ C_hat | Even (hammingNorm c)} +
      Nat.card {c ∈ C_hat | Odd (hammingNorm c)} = Nat.card C_hat := by
    simp only [Nat.card_coe_set_eq]
    rw [← Set.ncard_union_eq hdisj, hunion]
  omega

private theorem wordParity_snoc {m : ℕ} (x : Fin m → ZMod 2) (b : ZMod 2) :
    wordParity (Fin.snoc (α := fun _ ↦ ZMod 2) x b) = wordParity x + b := by
  rw [wordParity_def, wordParity_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem snoc_punctureLastWord_of_wordParity {m : ℕ} {z : Fin (m + 1) → ZMod 2}
    {b : ZMod 2} (h : wordParity z = b) :
    Fin.snoc (α := fun _ ↦ ZMod 2) (punctureLastWord z)
      (wordParity (punctureLastWord z) + b) = z := by
  have hsnoc : Fin.snoc (α := fun _ ↦ ZMod 2) (punctureLastWord z) (z (Fin.last m)) = z := by
    rw [punctureLastWord_def, Fin.snoc_init_self]
  have hpar := wordParity_snoc (punctureLastWord z) (z (Fin.last m))
  rw [hsnoc, h] at hpar
  have hlast : wordParity (punctureLastWord z) + b = z (Fin.last m) := by
    rw [hpar, ← add_assoc, zmod2_add_self_val, zero_add]
  rw [hlast, hsnoc]

private theorem hammingDist_punctureLastWord_le {m : ℕ} (y z : Fin (m + 1) → ZMod 2) :
    hammingDist (punctureLastWord y) (punctureLastWord z) ≤ hammingDist y z := by
  rw [punctureLastWord_def, punctureLastWord_def, hammingDist, hammingDist]
  have hsub : (Finset.univ.filter fun i : Fin m ↦ Fin.init y i ≠ Fin.init z i).map
      Fin.castSuccEmb ⊆ Finset.univ.filter fun j : Fin (m + 1) ↦ y j ≠ z j := by
    intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  simpa using Finset.card_le_card hsub

/-- Every even-weight subcode of `Fin (m + 1) → ZMod 2` equals the even-parity extension of its
last-coordinate puncturing. -/
theorem evenExtendCode_punctureLast_of_even {m : ℕ} {S : Set (Fin (m + 1) → ZMod 2)}
    (hS : ∀ z ∈ S, Even (hammingNorm z)) :
    evenExtendCode (punctureLast S) = S := by
  ext z; simp only [evenExtendCode_def, punctureLast_def, Set.mem_image]
  refine ⟨?_, fun hz ↦ ⟨punctureLastWord z, ⟨z, hz, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨w, hwS, rfl⟩, rfl⟩
    have hw := snoc_punctureLastWord_of_wordParity (wordParity_eq_zero_iff_even.mpr (hS w hwS))
    rw [add_zero] at hw; rwa [evenExtendWord_def, hw]
  · have hz' := snoc_punctureLastWord_of_wordParity (wordParity_eq_zero_iff_even.mpr (hS z hz))
    rw [add_zero] at hz'; rw [evenExtendWord_def, hz']

/-- Every odd-weight subcode of `Fin (m + 1) → ZMod 2` equals the odd-parity extension of its
last-coordinate puncturing. -/
theorem oddExtendCode_punctureLast_of_odd {m : ℕ} {S : Set (Fin (m + 1) → ZMod 2)}
    (hS : ∀ z ∈ S, Odd (hammingNorm z)) :
    oddExtendCode (punctureLast S) = S := by
  ext z; simp only [oddExtendCode_def, punctureLast_def, Set.mem_image]
  refine ⟨?_, fun hz ↦ ⟨punctureLastWord z, ⟨z, hz, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨w, hwS, rfl⟩, rfl⟩
    have hw := snoc_punctureLastWord_of_wordParity (wordParity_eq_one_iff_odd.mpr (hS w hwS))
    rwa [oddExtendWord_def, hw]
  · have hz' := snoc_punctureLastWord_of_wordParity (wordParity_eq_one_iff_odd.mpr (hS z hz))
    rw [oddExtendWord_def, hz']

private theorem isNP1CC_punctureLast_paritySlice {r : ℕ} (hr : 2 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD : IsDiamondCode C_hat) (p : ZMod 2)
    (hcard : Nat.card (punctureLast {c ∈ C_hat | wordParity c = p}) = 2 ^ (2 ^ r - r)) :
    IsNP1CC r (punctureLast {c ∈ C_hat | wordParity c = p}) := by
  let S : Set (Fin (2 ^ r + 1) → ZMod 2) := {c ∈ C_hat | wordParity c = p}
  let C : Set (Fin (2 ^ r) → ZMod 2) := punctureLast S
  have hC_ne : C.Nonempty := by
    rw [← Set.ncard_pos, ← Nat.card_coe_set_eq, hcard]; positivity
  have hcov_le : TauCeti.coveringRadius C ≤ 1 := by
    rw [coveringRadius_le_iff hC_ne]
    intro x
    let y : Fin (2 ^ r + 1) → ZMod 2 :=
      Fin.snoc (α := fun _ ↦ ZMod 2) x (wordParity x + p + 1)
    have hy_par : wordParity y = p + 1 := by
      dsimp only [y]
      rw [wordParity_snoc, add_assoc (wordParity x) p 1, ← add_assoc,
        zmod2_add_self_val, zero_add]
    have hy_ne :
        ({z : Fin (2 ^ r + 1) → ZMod 2 | hammingDist y z = 1 ∧ z ∈ C_hat}).ncard ≠ 0 := by
      rw [← codeNeighborCount_def]
      rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
      rcases hD with ⟨_, _, hcode, hnon⟩
      by_cases hyC : y ∈ C_hat
      · have h2 : codeNeighborCount C_hat y = 2 := by simpa using (hcode y hyC).1
        omega
      · have h1 : codeNeighborCount C_hat y = 1 := by simpa using (hnon y hyC).1
        omega
    obtain ⟨z, hyz, hzC⟩ := Set.nonempty_of_ncard_ne_zero hy_ne
    have hz_S : z ∈ S := by
      refine ⟨hzC, ?_⟩
      rw [wordParity_of_hammingDist_eq_one hyz, hy_par, add_assoc, zmod2_add_self_val, add_zero]
    have hmem_C : punctureLastWord z ∈ C := by
      dsimp only [C]; rw [punctureLast_def]; exact ⟨z, hz_S, rfl⟩
    refine ⟨punctureLastWord z, hmem_C, mem_hammingBall.mpr ?_⟩
    have hpx : punctureLastWord y = x := punctureLastWord_snoc x _
    calc
      hammingDist (punctureLastWord z) x =
          hammingDist (punctureLastWord y) (punctureLastWord z) := by rw [hpx, hammingDist_comm]
      _ ≤ hammingDist y z := hammingDist_punctureLastWord_le y z
      _ = 1 := hyz
  have hcov_ge : 1 ≤ TauCeti.coveringRadius C := by
    have hlt_univ : Nat.card C < 2 ^ (2 ^ r) := by
      rw [hcard]
      exact Nat.pow_lt_pow_right (by omega) (by have := Nat.lt_two_pow_self (n := r); omega)
    have hcompl : Cᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
      rw [hemp, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ZMod.card] at hlt_univ
      exact lt_irrefl _ hlt_univ
    obtain ⟨x₀, hx₀⟩ := hcompl
    obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf x₀ hC_ne
    have hpos : 1 ≤ hammingDist x₀ c :=
      Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr fun h ↦ hx₀ (h ▸ hc))
    exact (hdc ▸ hpos).trans (hammingDistInf_le_coveringRadius hC_ne x₀)
  rw [isNP1CC_def]
  exact ⟨hr, le_antisymm hcov_le hcov_ge, hcard⟩

/-- For `2 ≤ r`, the even-weight slice of any diamond code of length `2 ^ r + 1` is an
`(n + 1, M)` ENP1CC (`n = 2 ^ r`, `M = 2 ^ (2 ^ r - r)`). -/
theorem isENP1CC_evenSlice_of_isDiamondCode {r : ℕ} (hr : 2 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD : IsDiamondCode C_hat) :
    IsENP1CC r {c ∈ C_hat | Even (hammingNorm c)} := by
  let C_ev : Set (Fin (2 ^ r + 1) → ZMod 2) := {c ∈ C_hat | Even (hammingNorm c)}
  have hext : evenExtendCode (punctureLast C_ev) = C_ev :=
    evenExtendCode_punctureLast_of_even fun _ hz ↦ hz.2
  have hcard : Nat.card (punctureLast C_ev) = 2 ^ (2 ^ r - r) := by
    rw [← natCard_evenExtendCode, hext]; exact (natCard_slices_of_isDiamondCode_pow hD).1
  have hS_eq : C_ev = {c ∈ C_hat | wordParity c = 0} := by
    ext c; simp [C_ev, wordParity_eq_zero_iff_even]
  rw [isENP1CC_def]
  refine ⟨punctureLast C_ev, ?_, Or.inl hext.symm⟩
  rw [hS_eq] at hcard ⊢
  exact isNP1CC_punctureLast_paritySlice hr hD 0 hcard

/-- For `2 ≤ r`, the odd-weight slice of any diamond code of length `2 ^ r + 1` is an
`(n + 1, M)` ENP1CC (`n = 2 ^ r`, `M = 2 ^ (2 ^ r - r)`). -/
theorem isENP1CC_oddSlice_of_isDiamondCode {r : ℕ} (hr : 2 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD : IsDiamondCode C_hat) :
    IsENP1CC r {c ∈ C_hat | Odd (hammingNorm c)} := by
  let C_od : Set (Fin (2 ^ r + 1) → ZMod 2) := {c ∈ C_hat | Odd (hammingNorm c)}
  have hext : oddExtendCode (punctureLast C_od) = C_od :=
    oddExtendCode_punctureLast_of_odd fun _ hz ↦ hz.2
  have hcard : Nat.card (punctureLast C_od) = 2 ^ (2 ^ r - r) := by
    rw [← natCard_oddExtendCode, hext]; exact (natCard_slices_of_isDiamondCode_pow hD).2
  have hS_eq : C_od = {c ∈ C_hat | wordParity c = 1} := by
    ext c; simp [C_od, wordParity_eq_one_iff_odd]
  rw [isENP1CC_def]
  refine ⟨punctureLast C_od, ?_, Or.inr hext.symm⟩
  rw [hS_eq] at hcard ⊢
  exact isNP1CC_punctureLast_paritySlice hr hD 1 hcard

/-! ### 4. Diamond Weight-Shell Recurrence and Weight-Distribution Uniqueness -/

private theorem hammingNorm_add_single_of_ne_zero {m : ℕ} {w : Fin m → ZMod 2} {a : Fin m}
    (hwa : w a ≠ 0) :
    hammingNorm (w + Pi.single a 1) + 1 = hammingNorm w := by
  let ea : Fin m → ZMod 2 := Pi.single a 1
  have hwa1 : w a = 1 := (zmod2_eq_zero_or_one_val (w a)).resolve_left hwa
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (w + ea) i ≠ 0) =
      (Finset.univ.filter fun i : Fin m ↦ w i ≠ 0).erase a := by
    ext i; by_cases hi : i = a
    · subst hi; simp [ea, hwa1, zmod2_add_self_val]
    · simp [ea, hi]
  have ha_mem : a ∈ Finset.univ.filter (fun i : Fin m ↦ w i ≠ 0) := by simp [hwa]
  change (Finset.univ.filter fun i : Fin m ↦ (w + ea) i ≠ 0).card + 1 = hammingNorm w
  rw [hfilt, Finset.card_erase_add_one ha_mem]; rfl

private theorem card_unitNeighbors_of_weight {m : ℕ} (c : Fin m → ZMod 2) {i : ℕ} (hi : i ≤ m) :
    ((Finset.univ.filter fun x : Fin m → ZMod 2 ↦ hammingNorm x = i).filter
        fun x ↦ hammingDist x c = 1).card =
      (if hammingNorm c + 1 = i then m + 1 - i else 0) +
        (if hammingNorm c = i + 1 then i + 1 else 0) := by
  let emb : Fin m ↪ (Fin m → ZMod 2) := ⟨fun j ↦ c + Pi.single j 1, add_single_one_injective c⟩
  have hmap : ((Finset.univ.filter fun x : Fin m → ZMod 2 ↦ hammingNorm x = i).filter
      fun x ↦ hammingDist x c = 1) =
      (Finset.univ.filter fun j : Fin m ↦ hammingNorm (c + Pi.single j 1) = i).map emb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hwx, hxc⟩ ↦ ?_, fun ⟨j, hwj, hx⟩ ↦ hx ▸
      ⟨hwj, by rw [hammingDist_comm]; exact hammingDist_add_single_one c j⟩⟩
    rw [hammingDist_comm] at hxc
    obtain ⟨j, rfl⟩ := (hammingDist_eq_one_iff_exists_single c x).mp hxc
    exact ⟨j, hwx, rfl⟩
  rw [hmap, Finset.card_map]
  by_cases h1 : hammingNorm c + 1 = i
  · have hnot2 : hammingNorm c ≠ i + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
      add_zero]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦ hammingNorm (c + Pi.single j 1) = i) =
        Finset.univ \ (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not]
      by_cases hcj : c j = 0
      · simp [hcj, hammingNorm_add_single_of_eq_zero hcj, h1]
      · have hdec := hammingNorm_add_single_of_ne_zero hcj
        simp only [hcj, iff_false]; omega
    have hsupp_le : (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0).card ≤ m := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0)
    have hcard_sdiff : (Finset.univ \ (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0)).card =
        m - hammingNorm c := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; rfl
    rw [hfilt, hcard_sdiff]; omega
  · by_cases h2 : hammingNorm c = i + 1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        zero_add]
      have hfilt : (Finset.univ.filter fun j : Fin m ↦ hammingNorm (c + Pi.single j 1) = i) =
          Finset.univ.filter fun j : Fin m ↦ c j ≠ 0 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hcj : c j = 0
        · simp [hcj, hammingNorm_add_single_of_eq_zero hcj]; omega
        · have hdec := hammingNorm_add_single_of_ne_zero hcj
          simp only [ne_eq, hcj, not_false_eq_true, iff_true]; omega
      have hsupp : (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0).card = hammingNorm c := rfl
      rw [hfilt, hsupp, h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      by_cases hcj : c j = 0
      · rw [hammingNorm_add_single_of_eq_zero hcj]; exact h1
      · have hdec := hammingNorm_add_single_of_ne_zero hcj; omega

private theorem weightDistribution_eq_toFinset_filter_card {m : ℕ}
    (C : Set (Fin m → ZMod 2)) [DecidablePred (· ∈ C)] (w : ℕ) :
    C.weightDistribution w = (C.toFinset.filter fun x ↦ hammingNorm x = w).card := by
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite C) w]
  congr 1; ext x; simp

/-- Weight-shell neighbor recurrence for any diamond code `C_hat` in `Fin m → ZMod 2` and any
weight `i ≤ m`. -/
theorem diamond_weightDistribution_recurrence {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) {i : ℕ} (hi : i ≤ m) :
    (if i = 0 then 0 else (m + 1 - i) * C_hat.weightDistribution (i - 1)) +
      (i + 1) * C_hat.weightDistribution (i + 1) =
      m.choose i + C_hat.weightDistribution i := by
  classical
  rw [isDiamondCode_def, hasQuotientMatrix_def] at hD
  rcases hD with ⟨_, _, hcode, hnon⟩
  let Wi : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ hammingNorm x = i
  let Sc : Finset (Fin m → ZMod 2) := C_hat.toFinset
  have hWi_card : Wi.card = m.choose i := by
    have hWi_sph : Wi = hammingSphere (0 : Fin m → ZMod 2) i := by
      ext x; simp [Wi, hammingSphere_def, hammingDist_zero_left]
    rw [hWi_sph, card_hammingSphere, hammingSphereVolume_def, ZMod.card, Fintype.card_fin]
    simp
  have hsum_x : (∑ x ∈ Wi, ∑ c ∈ Sc, if hammingDist x c = 1 then (1 : ℕ) else 0) =
      m.choose i + C_hat.weightDistribution i := by
    have hinner : ∀ x : Fin m → ZMod 2,
        (∑ c ∈ Sc, if hammingDist x c = 1 then (1 : ℕ) else 0) =
          1 + if x ∈ C_hat then 1 else 0 := by
      intro x; rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : ((Sc.filter fun c ↦ hammingDist x c = 1) : Set (Fin m → ZMod 2)) =
          {c : Fin m → ZMod 2 | hammingDist x c = 1 ∧ c ∈ C_hat} := by ext c; simp [Sc, and_comm]
      rw [← Set.ncard_coe_finset, hfilt, ← codeNeighborCount_def]
      by_cases hx : x ∈ C_hat
      · have h2 : codeNeighborCount C_hat x = 2 := by simpa using (hcode x hx).1
        simp [hx, h2]
      · have h1 : codeNeighborCount C_hat x = 1 := by simpa using (hnon x hx).1
        simp [hx, h1]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id]
    rw [hWi_card, weightDistribution_eq_toFinset_filter_card]
    congr 2; ext x; simp [Wi, and_comm]
  have hsum_c : (∑ c ∈ Sc, ∑ x ∈ Wi, if hammingDist x c = 1 then (1 : ℕ) else 0) =
      (if i = 0 then 0 else (m + 1 - i) * C_hat.weightDistribution (i - 1)) +
        (i + 1) * C_hat.weightDistribution (i + 1) := by
    have hinner : ∀ c : Fin m → ZMod 2,
        (∑ x ∈ Wi, if hammingDist x c = 1 then (1 : ℕ) else 0) =
          (if hammingNorm c + 1 = i then m + 1 - i else 0) +
            (if hammingNorm c = i + 1 then i + 1 else 0) := by
      intro c; rw [Finset.sum_boole, Nat.cast_id]; exact card_unitNeighbors_of_weight c hi
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    · by_cases hi0 : i = 0
      · subst hi0; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
        have heq_cond : ∀ c : Fin m → ZMod 2,
            (if hammingNorm c + 1 = i then m + 1 - i else 0) =
              if hammingNorm c = i - 1 then m + 1 - i else 0 := fun c ↦ by split_ifs <;> omega
        simp_rw [heq_cond, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
          weightDistribution_eq_toFinset_filter_card]
        rfl
    · simp_rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
        weightDistribution_eq_toFinset_filter_card]
      rfl
  rw [← hsum_c, Finset.sum_comm, hsum_x]

private theorem weightDistribution_zero_eq_zero_of_not_zeroed {m : ℕ}
    {C : Set (Fin m → ZMod 2)} (hz : ¬IsZeroedCode C) :
    C.weightDistribution 0 = 0 := by
  classical
  rw [isZeroedCode_iff] at hz
  rw [weightDistribution_eq_toFinset_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hwx
  exact hz (hammingNorm_eq_zero.mp hwx ▸ Set.mem_toFinset.mp hx)

/-- Every zeroed diamond code has low-weight values `(A_0, A_1, A_2) = (1, 2, 1)`. -/
theorem weightDistribution_diamond_zeroed_low {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) (hz : IsZeroedCode C_hat) :
    C_hat.weightDistribution 0 = 1 ∧
      C_hat.weightDistribution 1 = 2 ∧
      C_hat.weightDistribution 2 = 1 := by
  have hm3 : 3 ≤ m := three_le_of_isDiamondCode hD
  have h0 : C_hat.weightDistribution 0 = 1 := Set.weightDistribution_zero (isZeroedCode_iff.mp hz)
  have h1 : C_hat.weightDistribution 1 = 1 + 1 := by
    simpa [h0] using diamond_weightDistribution_recurrence hD (i := 0) (Nat.zero_le m)
  have h2_eq : m + (1 + 1) * C_hat.weightDistribution 2 = m + (1 + 1) := by
    simpa [h0, h1] using diamond_weightDistribution_recurrence hD (i := 1) (by omega)
  exact ⟨h0, h1, by omega⟩

/-- Every non-zeroed diamond code of length `2 ^ r + 1` (`1 ≤ r`) has low-weight values
`(A_0, A_1, A_2) = (0, 1, 2 ^ r / 2 + 1)`. -/
theorem weightDistribution_diamond_nonzeroed_low {r : ℕ} (hr : 1 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD : IsDiamondCode C_hat)
    (hz : ¬IsZeroedCode C_hat) :
    C_hat.weightDistribution 0 = 0 ∧
      C_hat.weightDistribution 1 = 1 ∧
      C_hat.weightDistribution 2 = 2 ^ r / 2 + 1 := by
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h0 : C_hat.weightDistribution 0 = 0 := weightDistribution_zero_eq_zero_of_not_zeroed hz
  have h1 : C_hat.weightDistribution 1 = 1 := by
    simpa [h0] using diamond_weightDistribution_recurrence hD (i := 0) (Nat.zero_le _)
  have h2_eq : (1 + 1) * C_hat.weightDistribution 2 = (2 ^ r + 1) + 1 := by
    simpa [h0, h1] using diamond_weightDistribution_recurrence hD (i := 1) (by omega)
  have hpow_even : 2 * (2 ^ r / 2) = 2 ^ r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ, mul_comm]; omega
  exact ⟨h0, h1, by omega⟩

private theorem weightDistribution_eq_of_isDiamondCode_of_zero_eq {m : ℕ}
    {C₁ C₂ : Set (Fin m → ZMod 2)} (hD₁ : IsDiamondCode C₁) (hD₂ : IsDiamondCode C₂)
    (h0 : C₁.weightDistribution 0 = C₂.weightDistribution 0) :
    C₁.weightDistribution = C₂.weightDistribution := by
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | i
    · exact h0
    · by_cases hi : i ≤ m
      · have hrec₁ := diamond_weightDistribution_recurrence hD₁ hi
        have hrec₂ := diamond_weightDistribution_recurrence hD₂ hi
        have hi_eq : C₁.weightDistribution i = C₂.weightDistribution i := ih i (by omega)
        have hprev_eq :
            (if i = 0 then 0 else (m + 1 - i) * C₁.weightDistribution (i - 1)) =
              (if i = 0 then 0 else (m + 1 - i) * C₂.weightDistribution (i - 1)) := by
          split_ifs with hi0
          · rfl
          · rw [ih (i - 1) (by omega)]
        rw [hprev_eq, hi_eq, ← hrec₂] at hrec₁
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < i + 1) (Nat.add_left_cancel hrec₁)
      · have hgt : Fintype.card (Fin m) < i + 1 := by rw [Fintype.card_fin]; omega
        rw [Set.weightDistribution_eq_zero_of_card_lt hgt,
          Set.weightDistribution_eq_zero_of_card_lt hgt]

/-- Any two zeroed diamond codes of the same coordinate length `m` have identical weight
distributions. -/
theorem thm_WD_SR_zeroed {m : ℕ} {C₁ C₂ : Set (Fin m → ZMod 2)}
    (hD₁ : IsDiamondCode C₁) (hD₂ : IsDiamondCode C₂)
    (hz₁ : IsZeroedCode C₁) (hz₂ : IsZeroedCode C₂) :
    C₁.weightDistribution = C₂.weightDistribution := by
  refine weightDistribution_eq_of_isDiamondCode_of_zero_eq hD₁ hD₂ ?_
  rw [Set.weightDistribution_zero (isZeroedCode_iff.mp hz₁),
    Set.weightDistribution_zero (isZeroedCode_iff.mp hz₂)]

/-- Any two non-zeroed diamond codes of the same coordinate length `m` have identical weight
distributions. -/
theorem thm_WD_SR_nonzeroed {m : ℕ} {C₁ C₂ : Set (Fin m → ZMod 2)}
    (hD₁ : IsDiamondCode C₁) (hD₂ : IsDiamondCode C₂)
    (hz₁ : ¬IsZeroedCode C₁) (hz₂ : ¬IsZeroedCode C₂) :
    C₁.weightDistribution = C₂.weightDistribution := by
  refine weightDistribution_eq_of_isDiamondCode_of_zero_eq hD₁ hD₂ ?_
  rw [weightDistribution_zero_eq_zero_of_not_zeroed hz₁,
    weightDistribution_zero_eq_zero_of_not_zeroed hz₂]

/-- Zeroed diamond codes of length `m` have a unique weight distribution, and non-zeroed
translates of diamond codes of length `m` also have a unique weight distribution. -/
theorem thm_WD_SR (m : ℕ) :
    (∀ ⦃C₁ C₂ : Set (Fin m → ZMod 2)⦄,
      IsDiamondCode C₁ → IsDiamondCode C₂ → IsZeroedCode C₁ → IsZeroedCode C₂ →
        C₁.weightDistribution = C₂.weightDistribution) ∧
    (∀ ⦃C₁ C₂ : Set (Fin m → ZMod 2)⦄ ⦃x₁ x₂ : Fin m → ZMod 2⦄,
      IsDiamondCode C₁ → IsDiamondCode C₂ →
        ¬IsZeroedCode (codeTranslate x₁ C₁) → ¬IsZeroedCode (codeTranslate x₂ C₂) →
        (codeTranslate x₁ C₁).weightDistribution = (codeTranslate x₂ C₂).weightDistribution) := by
  refine ⟨fun _ _ hD₁ hD₂ hz₁ hz₂ ↦ thm_WD_SR_zeroed hD₁ hD₂ hz₁ hz₂, ?_⟩
  intro C₁ C₂ x₁ x₂ hD₁ hD₂ hz₁ hz₂
  exact thm_WD_SR_nonzeroed ((isDiamondCode_codeTranslate x₁).mpr hD₁)
    ((isDiamondCode_codeTranslate x₂).mpr hD₂) hz₁ hz₂

end Papers.arxiv_2605_12148
