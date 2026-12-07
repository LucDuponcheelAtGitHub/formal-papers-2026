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

public import Papers.arxiv_2610_09341.Defs
public import PaperLib.InformationTheory.Coding.DivisibleCode
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# Subspace-Complement Stabilizer Construction and Uniqueness of FG48

Formalizes Section 2 (`\label{sec:exp-fg48}`) of Lu and Brown (`arXiv:2610.09341v2`):

1. **`8`-divisibility ladder and stabilizer Campbell–Howard conditions**
   (`\label{eq:exp-divladder}`): any `8`-divisible binary linear code has codeword weights
   divisible by `8`, pairwise overlaps divisible by `4`, and triple overlaps divisible by `2`;
   consequently any stabilizer matrix `S` generating an `8`-divisible code satisfies `SatisfiesCHS`.
2. **Multiplicity-free supports and `Z`-distance** (`\label{eq:exp-dZ}`, `\label{lem:exp-fiber}`):
   equivalence between `IsMultiplicityFree K S` and `3 ≤ d_Z`, together with projectivity of
   `S.generatedBy` guaranteeing `IsMultiplicityFree K S` for every logical matrix `K`.
3. **Hyperplane sections, subspace complements, block form, and `FG48`**
   (`\label{eq:exp-weight-section}`, `\label{def:exp-flatcomplement}`,
   `\label{cor:exp-blockform}`, `\label{eq:exp-blockform}`): hyperplane-section weight formula,
   exact two-weight distribution and parameters of `subspaceComplementBlockMatrix p q`,
   permutation equivalence of any `p`-dimensional subspace complement to the canonical block matrix
   (**Corollary 2.4**), and full `[48, 6, 24]` parameters and `60`/`3` weight enumerator of
   `fg48Code`.
4. **Uniqueness of `FG48`** (`\label{prop:exp-uniqueness}`, **Proposition 2.3**): every projective
   `8`-divisible `[48, 6]` binary linear code is permutation-equivalent to `fg48Code`, proved
   purely from hyperplane-incidence double counting and Euclidean duality.

## Main declarations

* `Papers.«arxiv-2610.09341».four_dvd_hammingNorm_mul_of_isDivisible_eight`,
  `Papers.«arxiv-2610.09341».two_dvd_hammingNorm_triple_mul_of_isDivisible_eight`,
  `Papers.«arxiv-2610.09341».divisibility_ladder_of_isDivisible_eight`,
  `Papers.«arxiv-2610.09341».satisfiesCHS_of_isDivisible_eight`.
* `Papers.«arxiv-2610.09341».enatZDist_ofStacked_eq_sInf`,
  `Papers.«arxiv-2610.09341».isMultiplicityFree_iff_three_le_enatZDist`,
  `Papers.«arxiv-2610.09341».isMultiplicityFree_iff_three_le_zDist`,
  `Papers.«arxiv-2610.09341».isProjective_generatedBy_iff`,
  `Papers.«arxiv-2610.09341».isMultiplicityFree_of_isProjective`.
* `Papers.«arxiv-2610.09341».hammingNorm_vecMul_eq_card_sub_section`,
  `Papers.«arxiv-2610.09341».subspaceComplementMatrix`,
  `Papers.«arxiv-2610.09341».subspaceComplementCode`,
  `Papers.«arxiv-2610.09341».canonicalRemovedSubspace`,
  `Papers.«arxiv-2610.09341».hammingNorm_append_vecMul_subspaceComplementBlockMatrix`,
  `Papers.«arxiv-2610.09341».isPermutationEquivalent_subspaceComplementCode`,
  `Papers.«arxiv-2610.09341».weightDistribution_fg48Code`,
  `Papers.«arxiv-2610.09341».parameters_fg48Code`.
* `Papers.«arxiv-2610.09341».isPermutationEquivalent_fg48Code_of_projective_divisible`.

## Source correspondence

* `arXiv:2610.09341v2`, Section 2 (`sections/expedited_fg48_spine.tex`, `\label{sec:exp-fg48}`):
  `\label{eq:exp-divladder}`, `\label{eq:exp-dZ}`, `\label{lem:exp-fiber}`,
  `\label{eq:exp-weight-section}`, `\label{def:exp-flatcomplement}`,
  `\label{prop:exp-uniqueness}`, `\label{eq:exp-blockform}`, `\label{cor:exp-blockform}`.
-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. Divisibility ladder (`\label{eq:exp-divladder}`) and `SatisfiesCHS` -/

private lemma bit_triple_sum_eq (a b d : ZMod 2) :
    (if a + b + d ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) +
      (if b ≠ 0 then 1 else 0) + (if d ≠ 0 then 1 else 0) =
    (if a + b ≠ 0 then 1 else 0) + (if a + d ≠ 0 then 1 else 0) +
      (if b + d ≠ 0 then 1 else 0) + 4 * (if a * b * d ≠ 0 then 1 else 0) := by
  revert a b d
  decide

/-- Inclusion-exclusion identity relating the Hamming weight of a triple XOR `c₁ + c₂ + c₃` to
single weights, pairwise XOR weights, and four times the triple overlap `c₁ * c₂ * c₃`. -/
theorem hammingNorm_triple_sum_add_four_mul_mul {ι : Type*} [Fintype ι]
    (c₁ c₂ c₃ : ι → ZMod 2) :
    hammingNorm (c₁ + c₂ + c₃) + hammingNorm c₁ + hammingNorm c₂ + hammingNorm c₃ =
      hammingNorm (c₁ + c₂) + hammingNorm (c₁ + c₃) + hammingNorm (c₂ + c₃) +
        4 * hammingNorm (c₁ * c₂ * c₃) := by
  simp only [hammingNorm, Finset.card_filter, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, Pi.add_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [add_assoc] using bit_triple_sum_eq (c₁ i) (c₂ i) (c₃ i)

/-- First rung of `\label{eq:exp-divladder}`: codewords of an `8`-divisible binary code have
Hamming weight divisible by `8`. -/
theorem eight_dvd_hammingNorm_of_isDivisible_eight {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : C.IsDivisible 8) {c : ι → ZMod 2} (hc : c ∈ C) :
    8 ∣ hammingNorm c :=
  TauCeti.LinearCode.isDivisible_iff.mp hC c hc

/-- Second rung of `\label{eq:exp-divladder}`: pairwise overlaps of codewords in an `8`-divisible
binary linear code have Hamming weight divisible by `4`. -/
theorem four_dvd_hammingNorm_mul_of_isDivisible_eight {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : C.IsDivisible 8) {c₁ c₂ : ι → ZMod 2}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) : 4 ∣ hammingNorm (c₁ * c₂) := by
  have hd := TauCeti.LinearCode.isDivisible_iff.mp hC
  have h1 : 8 ∣ hammingNorm c₁ := hd c₁ hc₁
  have h2 : 8 ∣ hammingNorm c₂ := hd c₂ hc₂
  have h12 : 8 ∣ hammingNorm (c₁ + c₂) := hd (c₁ + c₂) (C.add_mem hc₁ hc₂)
  have hid := TauCeti.hammingNorm_add_add_two_mul_hammingNorm_mul c₁ c₂
  omega

/-- Third rung of `\label{eq:exp-divladder}`: triple overlaps of codewords in an `8`-divisible
binary linear code have even Hamming weight (`2 ∣ hammingNorm (c₁ * c₂ * c₃)`). -/
theorem two_dvd_hammingNorm_triple_mul_of_isDivisible_eight {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : C.IsDivisible 8) {c₁ c₂ c₃ : ι → ZMod 2}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hc₃ : c₃ ∈ C) :
    2 ∣ hammingNorm (c₁ * c₂ * c₃) := by
  have hd := TauCeti.LinearCode.isDivisible_iff.mp hC
  have h1 : 8 ∣ hammingNorm c₁ := hd c₁ hc₁
  have h2 : 8 ∣ hammingNorm c₂ := hd c₂ hc₂
  have h3 : 8 ∣ hammingNorm c₃ := hd c₃ hc₃
  have h12 : 8 ∣ hammingNorm (c₁ + c₂) := hd _ (C.add_mem hc₁ hc₂)
  have h13 : 8 ∣ hammingNorm (c₁ + c₃) := hd _ (C.add_mem hc₁ hc₃)
  have h23 : 8 ∣ hammingNorm (c₂ + c₃) := hd _ (C.add_mem hc₂ hc₃)
  have h123 : 8 ∣ hammingNorm (c₁ + c₂ + c₃) := hd _ (C.add_mem (C.add_mem hc₁ hc₂) hc₃)
  have hid := hammingNorm_triple_sum_add_four_mul_mul c₁ c₂ c₃
  omega

private lemma row_mem_generatedBy {σ ι : Type*} [Fintype σ] (S : Matrix σ ι (ZMod 2)) (l : σ) :
    S.row l ∈ S.generatedBy := by
  classical
  refine Matrix.mem_generatedBy_iff.mpr ⟨Pi.single l 1, ?_⟩
  ext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Stabilizer divisibility ladder (`\label{eq:exp-divladder}`): if `S.generatedBy` is
`8`-divisible, then its rows have weights `≡ 0 (mod 8)`, pairwise overlaps `≡ 0 (mod 4)`, and
triple overlaps `≡ 0 (mod 2)`. -/
theorem divisibility_ladder_of_isDivisible_eight {σ ι : Type*} [Fintype σ] [Fintype ι]
    {S : Matrix σ ι (ZMod 2)} (hS : S.generatedBy.IsDivisible 8) :
    (∀ l : σ, 8 ∣ hammingNorm (S.row l)) ∧
      (∀ l l' : σ, 4 ∣ hammingNorm (S.row l * S.row l')) ∧
      (∀ l l' l'' : σ, 2 ∣ hammingNorm (S.row l * S.row l' * S.row l'')) :=
  ⟨fun l ↦ eight_dvd_hammingNorm_of_isDivisible_eight hS (row_mem_generatedBy S l),
    fun l l' ↦ four_dvd_hammingNorm_mul_of_isDivisible_eight hS
      (row_mem_generatedBy S l) (row_mem_generatedBy S l'),
    fun l l' l'' ↦ two_dvd_hammingNorm_triple_mul_of_isDivisible_eight hS
      (row_mem_generatedBy S l) (row_mem_generatedBy S l') (row_mem_generatedBy S l'')⟩

/-- Any stabilizer generator matrix `S` whose row space `S.generatedBy` is `8`-divisible satisfies
the stabilizer-only Campbell–Howard parity conditions **S1–S3** (`SatisfiesCHS S`). -/
theorem satisfiesCHS_of_isDivisible_eight {σ ι : Type*} [Fintype σ] [Fintype ι]
    {S : Matrix σ ι (ZMod 2)} (hS : S.generatedBy.IsDivisible 8) : SatisfiesCHS S := by
  obtain ⟨h1, h2, h3⟩ := divisibility_ladder_of_isDivisible_eight hS
  rw [satisfiesCHS_iff]
  refine ⟨fun l ↦ even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) (h1 l)),
    fun l l' _ ↦ even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (h2 l l')),
    fun l l' l'' _ _ _ ↦ even_iff_two_dvd.mpr (h3 l l' l'')⟩

/-! ### 2. Multiplicity-free support `= d_Z ≥ 3` (`\label{eq:exp-dZ}`, `\label{lem:exp-fiber}`) -/

/-- Syndrome characterization of `Z`-logicals (`\label{eq:exp-dZ}`): `v` belongs to
`(NestedCSSCode.ofStacked K S).zLogicals` iff `S *ᵥ v = 0` and `K *ᵥ v ≠ 0`. -/
theorem mem_zLogicals_ofStacked_syndrome_iff {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    {K : Matrix κ ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {v : ι → ZMod 2} :
    v ∈ (NestedCSSCode.ofStacked K S).zLogicals ↔ S *ᵥ v = 0 ∧ K *ᵥ v ≠ 0 :=
  NestedCSSCode.mem_zLogicals_ofStacked_iff

/-- Syndrome formula for the extended `Z`-distance (`\label{eq:exp-dZ}`):
`d_Z = min { |v| : S *ᵥ v = 0, K *ᵥ v ≠ 0 }`. -/
theorem enatZDist_ofStacked_eq_sInf {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (K : Matrix κ ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    (NestedCSSCode.ofStacked K S).enatZDist =
      sInf ((fun v ↦ (hammingNorm v : ℕ∞)) '' {v : ι → ZMod 2 | S *ᵥ v = 0 ∧ K *ᵥ v ≠ 0}) := by
  rw [NestedCSSCode.enatZDist_def]
  congr 2
  ext v
  exact NestedCSSCode.mem_zLogicals_ofStacked_iff

private lemma mulVec_single_one {ρ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ρ ι (ZMod 2)) (j : ι) :
    M *ᵥ (Pi.single j 1 : ι → ZMod 2) = M.col j := by
  ext r
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma zmod2_vec_add_eq_zero_iff {ρ : Type*} {x y : ρ → ZMod 2} :
    x + y = 0 ↔ x = y := by
  constructor
  · intro h
    ext r
    have hr : x r + y r = 0 := congrFun h r
    have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact this (x r) (y r) hr
  · rintro rfl
    ext r
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    exact this (x r)

private lemma hammingNorm_single_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (a : ZMod 2) : hammingNorm (Pi.single j a : ι → ZMod 2) ≤ 1 := by
  have hsub : (Finset.univ.filter fun i : ι ↦ (Pi.single j a : ι → ZMod 2) i ≠ 0) ⊆ {j} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_singleton]
    by_contra hij
    exact hi (by simp [hij])
  exact le_trans (Finset.card_le_card (s := _) (t := {j}) hsub) (by simp)

/-- **Lemma 2.1** (`\label{lem:exp-fiber}`): a stacked generator matrix `G = [K; S]` has
multiplicity-free support if and only if `(3 : ℕ∞) ≤ (NestedCSSCode.ofStacked K S).enatZDist`. -/
theorem isMultiplicityFree_iff_three_le_enatZDist {ι κ σ : Type*} [Fintype ι]
    [Fintype κ] [Fintype σ] {K : Matrix κ ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} :
    IsMultiplicityFree K S ↔ (3 : ℕ∞) ≤ (NestedCSSCode.ofStacked K S).enatZDist := by
  classical
  rw [isMultiplicityFree_iff, show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
    NestedCSSCode.coe_le_enatZDist_iff]
  constructor
  · rintro ⟨hmf1, hmf2⟩ v hv
    rw [NestedCSSCode.mem_zLogicals_ofStacked_iff] at hv
    obtain ⟨hSv, hKv⟩ := hv
    by_contra hlt
    have hcases : hammingNorm v = 0 ∨ hammingNorm v = 1 ∨ hammingNorm v = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [hammingNorm_eq_zero.mp h0, Matrix.mulVec_zero] at hKv
      exact hKv rfl
    · obtain ⟨j, rfl⟩ := TauCeti.eq_single_of_hammingNorm_eq_one h1
      rw [mulVec_single_one] at hSv hKv
      exact hKv (hmf1 j hSv)
    · obtain ⟨i, j, _, rfl⟩ := TauCeti.eq_single_add_single_of_hammingNorm_eq_two h2
      rw [Matrix.mulVec_add, mulVec_single_one, mulVec_single_one, zmod2_vec_add_eq_zero_iff] at hSv
      rw [Matrix.mulVec_add, mulVec_single_one, mulVec_single_one, ne_eq,
        zmod2_vec_add_eq_zero_iff] at hKv
      by_cases hSi : S.col i = 0
      · exact hKv ((hmf1 i hSi).trans (hmf1 j (hSv.symm.trans hSi)).symm)
      · exact hKv (hmf2 i j hSi hSv)
  · intro hd
    refine ⟨fun j hSj ↦ ?_, fun i j hSi hSij ↦ ?_⟩
    · by_contra hKj
      have hmem : (Pi.single j 1 : ι → ZMod 2) ∈ (NestedCSSCode.ofStacked K S).zLogicals := by
        rw [NestedCSSCode.mem_zLogicals_ofStacked_iff, mulVec_single_one, mulVec_single_one]
        exact ⟨hSj, hKj⟩
      have h3 := hd _ hmem
      have hle := hammingNorm_single_le_one j 1
      omega
    · by_cases hij : i = j
      · subst hij; rfl
      · by_contra hKij
        let v : ι → ZMod 2 := Pi.single i 1 + Pi.single j 1
        have hmem : v ∈ (NestedCSSCode.ofStacked K S).zLogicals := by
          rw [NestedCSSCode.mem_zLogicals_ofStacked_iff]
          dsimp [v]
          rw [Matrix.mulVec_add, Matrix.mulVec_add, mulVec_single_one, mulVec_single_one,
            mulVec_single_one, mulVec_single_one, zmod2_vec_add_eq_zero_iff,
            zmod2_vec_add_eq_zero_iff]
          exact ⟨hSij, hKij⟩
        have h3 := hd v hmem
        have hle : hammingNorm v ≤ 2 :=
          le_trans (hammingNorm_add_le _ _)
            (Nat.add_le_add (hammingNorm_single_le_one i 1) (hammingNorm_single_le_one j 1))
        omega

/-- Natural-number `zDist` version of **Lemma 2.1** (`\label{lem:exp-fiber}`) when
`(NestedCSSCode.ofStacked K S).c₂ < (NestedCSSCode.ofStacked K S).c₁`. -/
theorem isMultiplicityFree_iff_three_le_zDist {ι κ σ : Type*} [Fintype ι]
    [Fintype κ] [Fintype σ] {K : Matrix κ ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : (NestedCSSCode.ofStacked K S).c₂ < (NestedCSSCode.ofStacked K S).c₁) :
    IsMultiplicityFree K S ↔ 3 ≤ (NestedCSSCode.ofStacked K S).zDist := by
  rw [isMultiplicityFree_iff_three_le_enatZDist, NestedCSSCode.enatZDist_eq_coe_zDist h]
  exact ENat.natCast_le_natCast

/-- Natural-number `zDist` version of **Lemma 2.1** (`\label{lem:exp-fiber}`) when
`(NestedCSSCode.ofStacked K S).logicalDim ≠ 0`. -/
theorem isMultiplicityFree_iff_three_le_zDist_of_logicalDim_ne_zero {ι κ σ : Type*} [Fintype ι]
    [Fintype κ] [Fintype σ] {K : Matrix κ ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hk : (NestedCSSCode.ofStacked K S).logicalDim ≠ 0) :
    IsMultiplicityFree K S ↔ 3 ≤ (NestedCSSCode.ofStacked K S).zDist :=
  isMultiplicityFree_iff_three_le_zDist
    ((NestedCSSCode.c₂_lt_c₁_iff_pos_logicalDim _).mpr (Nat.pos_of_ne_zero hk))

/-- A binary stabilizer code `S.generatedBy` is projective iff the columns of `S` are nonzero and
pairwise distinct. -/
theorem isProjective_generatedBy_iff {σ ι : Type*} [Fintype σ] {S : Matrix σ ι (ZMod 2)} :
    S.generatedBy.IsProjective ↔ (∀ j : ι, S.col j ≠ 0) ∧ Function.Injective S.col := by
  rw [TauCeti.LinearCode.isProjective_binary_iff]
  constructor
  · rintro ⟨hfull, hsep⟩
    refine ⟨fun j hj0 ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain ⟨c, hc, hcj⟩ := hfull j
      obtain ⟨y, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
      have : (y ᵥ* S) j = y ⬝ᵥ S.col j := rfl
      rw [this, hj0, dotProduct_zero] at hcj
      exact hcj rfl
    · by_contra hne
      obtain ⟨c, hc, hcij⟩ := hsep i j hne
      obtain ⟨y, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
      have hi : (y ᵥ* S) i = y ⬝ᵥ S.col i := rfl
      have hj : (y ᵥ* S) j = y ⬝ᵥ S.col j := rfl
      exact hcij (hi.trans (by rw [hij]; exact hj.symm))
  · rintro ⟨hnz, hinj⟩
    refine ⟨fun j ↦ ?_, fun i j hne ↦ ?_⟩
    · obtain ⟨l, hlj⟩ := Function.ne_iff.mp (hnz j)
      exact ⟨S.row l, row_mem_generatedBy S l, hlj⟩
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp (fun h : S.col i = S.col j ↦ hne (hinj h))
      exact ⟨S.row l, row_mem_generatedBy S l, hl⟩

/-- Projectivity of `S.generatedBy` guarantees `IsMultiplicityFree K S` for every logical matrix
`K` (Section 2, lines 68–69). -/
theorem isMultiplicityFree_of_isProjective {ι κ σ : Type*} [Fintype σ]
    (K : Matrix κ ι (ZMod 2)) {S : Matrix σ ι (ZMod 2)} (hS : S.generatedBy.IsProjective) :
    IsMultiplicityFree K S := by
  obtain ⟨hnz, hinj⟩ := isProjective_generatedBy_iff.mp hS
  exact isMultiplicityFree_iff.mpr
    ⟨fun j hj ↦ absurd hj (hnz j), fun i j _ hij ↦ congrArg K.col (hinj hij)⟩

/-- Projectivity of `S.generatedBy` guarantees `d_Z ≥ 3` for every logical matrix `K`. -/
theorem three_le_enatZDist_of_isProjective {ι κ σ : Type*} [Fintype ι]
    [Fintype κ] [Fintype σ] (K : Matrix κ ι (ZMod 2)) {S : Matrix σ ι (ZMod 2)}
    (hS : S.generatedBy.IsProjective) : (3 : ℕ∞) ≤ (NestedCSSCode.ofStacked K S).enatZDist :=
  isMultiplicityFree_iff_three_le_enatZDist.mp (isMultiplicityFree_of_isProjective K hS)

/-! ### 3. Hyperplane sections, subspace complements, block form, and `FG48` -/

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, ((if p x then 1 else 0) + (if ¬ p x then 1 else 0)) = 1 := by
    intro x _; by_cases h : p x <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma fin_add_cases {p q : ℕ} (r : Fin (p + q)) :
    (∃ i : Fin p, r = Fin.castAdd q i) ∨ (∃ l : Fin q, r = Fin.natAdd p l) := by
  by_cases hr : r.val < p
  · exact Or.inl ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨r.val - p, by omega⟩, Fin.ext (by simp; omega)⟩

private lemma fin_append_split {p q : ℕ} (a : Fin (p + q) → ZMod 2) :
    Fin.append (fun i ↦ a (Fin.castAdd q i)) (fun l ↦ a (Fin.natAdd p l)) = a := by
  ext r
  rcases fin_add_cases r with ⟨i, rfl⟩ | ⟨l, rfl⟩ <;> simp

/-- Hyperplane-section weight formula (`\label{eq:exp-weight-section}`): for `a : σ → ZMod 2`,
`|a ᵥ* S| = |ι| - |{j : ι | a ⬝ᵥ S.col j = 0}|`. -/
theorem hammingNorm_vecMul_eq_card_sub_section {σ ι : Type*} [Fintype σ] [Fintype ι]
    (S : Matrix σ ι (ZMod 2)) (a : σ → ZMod 2) :
    hammingNorm (a ᵥ* S) =
      Fintype.card ι - (Finset.univ.filter fun j : ι ↦ a ⬝ᵥ S.col j = 0).card := by
  have hpart := card_filter_add_not (Finset.univ : Finset ι) (fun j ↦ a ⬝ᵥ S.col j = 0)
  have hnorm : hammingNorm (a ᵥ* S) =
      (Finset.univ.filter fun j : ι ↦ ¬ a ⬝ᵥ S.col j = 0).card := rfl
  rw [hnorm, Finset.card_univ] at *
  omega

/-- Projective point-set hyperplane-section weight formula (`\label{eq:exp-weight-section}`) when
`S.col` is injective. -/
theorem hammingNorm_vecMul_eq_card_sub_image_section {σ ι : Type*} [Fintype σ] [Fintype ι]
    {S : Matrix σ ι (ZMod 2)} (hinj : Function.Injective S.col) (a : σ → ZMod 2) :
    hammingNorm (a ᵥ* S) =
      Fintype.card ι -
        ((Finset.univ.image S.col).filter fun β : σ → ZMod 2 ↦ a ⬝ᵥ β = 0).card := by
  rw [hammingNorm_vecMul_eq_card_sub_section, Finset.filter_image,
    Finset.card_image_of_injective _ hinj]

/-- Canonical `s × |PG(s - 1, 2) \ (P \ {0})|` generator matrix of the subspace-complement point
set `subspaceComplementPts P` (`\label{def:exp-flatcomplement}`). -/
def subspaceComplementMatrix {s : ℕ} (P : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    Matrix (Fin s) (subspaceComplementPts P) (ZMod 2) :=
  Matrix.of fun r x ↦ x.1 r

theorem subspaceComplementMatrix_def {s : ℕ} (P : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    subspaceComplementMatrix P = Matrix.of fun r x ↦ x.1 r := by rfl

@[simp]
theorem subspaceComplementMatrix_apply {s : ℕ} (P : Submodule (ZMod 2) (Fin s → ZMod 2))
    (r : Fin s) (x : subspaceComplementPts P) :
    subspaceComplementMatrix P r x = x.1 r := by rfl

/-- Subspace-complement linear code generated by `subspaceComplementMatrix P`
(`\label{def:exp-flatcomplement}`). -/
noncomputable def subspaceComplementCode {s : ℕ} (P : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    LinearCode (ZMod 2) (subspaceComplementPts P) :=
  (subspaceComplementMatrix P).generatedBy

theorem subspaceComplementCode_def {s : ℕ} (P : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    subspaceComplementCode P = (subspaceComplementMatrix P).generatedBy := by rfl

/-- Canonical `p`-dimensional removed coordinate subspace `{v ∈ 𝔽₂^{p+q} | w = 0}` where the bottom
`q` coordinates vanish (`\label{cor:exp-blockform}`). -/
def canonicalRemovedSubspace (p q : ℕ) : Submodule (ZMod 2) (Fin (p + q) → ZMod 2) where
  carrier := {v | ∀ l : Fin q, v (Fin.natAdd p l) = 0}
  add_mem' ha hb l := by simp [ha l, hb l]
  zero_mem' _ := rfl
  smul_mem' c _ hx l := by simp [hx l]

theorem canonicalRemovedSubspace_def (p q : ℕ) :
    (canonicalRemovedSubspace p q : Set (Fin (p + q) → ZMod 2)) =
      {v | ∀ l : Fin q, v (Fin.natAdd p l) = 0} := by rfl

@[simp]
theorem mem_canonicalRemovedSubspace_iff {p q : ℕ} {v : Fin (p + q) → ZMod 2} :
    v ∈ canonicalRemovedSubspace p q ↔ ∀ l : Fin q, v (Fin.natAdd p l) = 0 := by rfl

/-- `canonicalRemovedSubspace p q` has dimension `p` over `𝔽₂`. -/
theorem finrank_canonicalRemovedSubspace (p q : ℕ) :
    Module.finrank (ZMod 2) (canonicalRemovedSubspace p q) = p := by
  let e : canonicalRemovedSubspace p q ≃ₗ[ZMod 2] (Fin p → ZMod 2) :=
    { toFun := fun v i ↦ v.1 (Fin.castAdd q i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨Fin.append u 0, fun l ↦ by simp⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun r ↦ by
        rcases fin_add_cases r with ⟨i, rfl⟩ | ⟨l, rfl⟩
        · simp
        · simp [v.2 l]
      right_inv := fun u ↦ funext fun i ↦ by simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Block length `(2^q - 1) · 2^p` of `FGBlockCoord p q` (`\label{cor:exp-blockform}`). -/
theorem card_fgBlockCoord (p q : ℕ) :
    Fintype.card (FGBlockCoord p q) = (2 ^ q - 1) * 2 ^ p := by
  rw [Fintype.card_prod, TauCeti.card_nonzeroBitVec]
  simp [ZMod.card]

/-- Block length `2^{p+q} - 2^p` of `FGBlockCoord p q` (`\label{cor:exp-blockform}`). -/
theorem card_fgBlockCoord_eq_sub (p q : ℕ) :
    Fintype.card (FGBlockCoord p q) = 2 ^ (p + q) - 2 ^ p := by
  rw [card_fgBlockCoord, Nat.sub_mul, one_mul, ← pow_add, add_comm]

/-- Every column of `subspaceComplementBlockMatrix p q` is nonzero. -/
theorem col_subspaceComplementBlockMatrix_ne_zero (p q : ℕ) (c : FGBlockCoord p q) :
    (subspaceComplementBlockMatrix p q).col c ≠ 0 := by
  intro h0
  apply c.1.2
  ext l
  simpa [Matrix.col_apply] using congrFun h0 (Fin.natAdd p l)

/-- Columns of `subspaceComplementBlockMatrix p q` are pairwise distinct. -/
theorem injective_col_subspaceComplementBlockMatrix (p q : ℕ) :
    Function.Injective (subspaceComplementBlockMatrix p q).col := by
  intro c c' h
  ext : 1
  · apply TauCeti.NonzeroBitVec.ext
    ext l
    simpa [Matrix.col_apply] using congrFun h (Fin.natAdd p l)
  · ext i
    simpa [Matrix.col_apply] using congrFun h (Fin.castAdd q i)

/-- `(subspaceComplementBlockMatrix p q).generatedBy` is projective for all `p, q`. -/
theorem isProjective_subspaceComplementBlockMatrix (p q : ℕ) :
    (subspaceComplementBlockMatrix p q).generatedBy.IsProjective :=
  isProjective_generatedBy_iff.mpr
    ⟨col_subspaceComplementBlockMatrix_ne_zero p q,
      injective_col_subspaceComplementBlockMatrix p q⟩

/-- The column set of `subspaceComplementBlockMatrix p q` is precisely
`subspaceComplementPts (canonicalRemovedSubspace p q)`. -/
theorem range_col_subspaceComplementBlockMatrix (p q : ℕ) :
    Set.range (subspaceComplementBlockMatrix p q).col =
      subspaceComplementPts (canonicalRemovedSubspace p q) := by
  ext v
  rw [mem_subspaceComplementPts_iff, mem_canonicalRemovedSubspace_iff, not_forall]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.mp c.1.2
    exact ⟨l, by simpa [Matrix.col_apply] using hl⟩
  · rintro ⟨l₀, hl₀⟩
    let w_vec : Fin q → ZMod 2 := fun l ↦ v (Fin.natAdd p l)
    have hw : w_vec ≠ 0 := fun h ↦ hl₀ (congrFun h l₀)
    cases ho : (TauCeti.optionNonzeroBitVecEquiv q).symm w_vec with
    | none =>
      exfalso
      have := (TauCeti.optionNonzeroBitVecEquiv q).apply_symm_apply w_vec
      rw [ho, TauCeti.optionNonzeroBitVecEquiv_none] at this
      exact hw this.symm
    | some w =>
      have hw_coe : w.1 = w_vec := by
        have := (TauCeti.optionNonzeroBitVecEquiv q).apply_symm_apply w_vec
        rwa [ho, TauCeti.optionNonzeroBitVecEquiv_some] at this
      refine ⟨(w, fun i ↦ v (Fin.castAdd q i)), ?_⟩
      ext r
      rcases fin_add_cases r with ⟨i, rfl⟩ | ⟨l, rfl⟩
      · simp [Matrix.col_apply]
      · simp [Matrix.col_apply, hw_coe, w_vec]

private lemma card_dotProduct_eq_and_ne {m : ℕ} {a : Fin m → ZMod 2} (ha : a ≠ 0) (b : ZMod 2) :
    (Finset.univ.filter fun u : Fin m → ZMod 2 ↦ a ⬝ᵥ u = b).card = 2 ^ (m - 1) ∧
      (Finset.univ.filter fun u : Fin m → ZMod 2 ↦ a ⬝ᵥ u ≠ b).card = 2 ^ (m - 1) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  have hm : 1 ≤ m := Nat.one_le_of_lt i₀.isLt
  have hai₀ : a i₀ = 1 := by
    have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact this (a i₀) hi₀
  let δ : Fin m → ZMod 2 := Pi.single i₀ 1
  have haδ : a ⬝ᵥ δ = 1 := by simp [δ, hai₀]
  have hbij : (Finset.univ.filter fun u : Fin m → ZMod 2 ↦ a ⬝ᵥ u = b).card =
      (Finset.univ.filter fun u : Fin m → ZMod 2 ↦ a ⬝ᵥ u ≠ b).card := by
    refine Finset.card_bij (fun u _ ↦ u + δ) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ add_right_cancel h) (fun v hv ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [dotProduct_add, haδ, hu]
      have : ∀ x : ZMod 2, x + 1 ≠ x := by decide
      exact this b
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨v + δ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct_add, haδ]
        have : ∀ x y : ZMod 2, x ≠ y → x + 1 = y := by decide
        exact this (a ⬝ᵥ v) b hv
      · ext j
        simp only [Pi.add_apply]
        have : ∀ x y : ZMod 2, x + y + y = x := by decide
        exact this (v j) (δ j)
  have hsum := card_filter_add_not (Finset.univ : Finset (Fin m → ZMod 2)) (fun u ↦ a ⬝ᵥ u = b)
  have hcard : (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 * 2 ^ (m - 1) := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  dsimp only [ne_eq] at hbij ⊢
  omega

private lemma append_vecMul_subspaceComplementBlockMatrix_apply {p q : ℕ}
    (a_top : Fin p → ZMod 2) (a_bot : Fin q → ZMod 2) (c : FGBlockCoord p q) :
    (Fin.append a_top a_bot ᵥ* subspaceComplementBlockMatrix p q) c =
      a_top ⬝ᵥ c.2 + a_bot ⬝ᵥ c.1.1 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_add]

/-- Exact codeword weight of `(Fin.append a_top a_bot) ᵥ* subspaceComplementBlockMatrix p q`
(`\label{cor:exp-blockform}`). -/
theorem hammingNorm_append_vecMul_subspaceComplementBlockMatrix {p q : ℕ}
    (a_top : Fin p → ZMod 2) (a_bot : Fin q → ZMod 2) :
    hammingNorm (Fin.append a_top a_bot ᵥ* subspaceComplementBlockMatrix p q) =
      if a_top = 0 ∧ a_bot = 0 then 0
      else if a_top ≠ 0 then (2 ^ q - 1) * 2 ^ (p - 1)
      else 2 ^ (q - 1) * 2 ^ p := by
  have hnorm : hammingNorm (Fin.append a_top a_bot ᵥ* subspaceComplementBlockMatrix p q) =
      ∑ w : NonzeroBitVec q,
        (Finset.univ.filter fun u : Fin p → ZMod 2 ↦ a_top ⬝ᵥ u + a_bot ⬝ᵥ w.1 ≠ 0).card := by
    simp only [hammingNorm, append_vecMul_subspaceComplementBlockMatrix_apply, Finset.card_filter]
    rw [← Fintype.sum_prod_type']
  split_ifs with h0 htop
  · rcases h0 with ⟨rfl, rfl⟩
    rw [hnorm]
    simp
  · rw [hnorm]
    have hconst : ∀ w : NonzeroBitVec q,
        (Finset.univ.filter fun u : Fin p → ZMod 2 ↦ a_top ⬝ᵥ u + a_bot ⬝ᵥ w.1 ≠ 0).card =
          2 ^ (p - 1) := by
      intro w
      have heq : (Finset.univ.filter fun u : Fin p → ZMod 2 ↦ a_top ⬝ᵥ u + a_bot ⬝ᵥ w.1 ≠ 0) =
          Finset.univ.filter fun u : Fin p → ZMod 2 ↦ a_top ⬝ᵥ u ≠ a_bot ⬝ᵥ w.1 := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        have : ∀ x y : ZMod 2, (x + y = 0) ↔ (x = y) := by decide
        rw [this]
      rw [heq]
      exact (card_dotProduct_eq_and_ne htop (a_bot ⬝ᵥ w.1)).2
    simp [hconst, TauCeti.card_nonzeroBitVec]
  · have htop0 : a_top = 0 := by by_contra h; exact htop h
    have hbot : a_bot ≠ 0 := fun hb ↦ h0 ⟨htop0, hb⟩
    rw [hnorm, htop0]
    simp only [zero_dotProduct, zero_add]
    have hinner : ∀ w : NonzeroBitVec q,
        (Finset.univ.filter fun _ : Fin p → ZMod 2 ↦ a_bot ⬝ᵥ w.1 ≠ 0).card =
          (if a_bot ⬝ᵥ w.1 ≠ 0 then 1 else 0) * 2 ^ p := by
      intro w
      by_cases hw : a_bot ⬝ᵥ w.1 ≠ 0 <;> simp [hw, ZMod.card]
    simp only [hinner, ← Finset.sum_mul]
    congr 1
    have hsum_eq : (∑ w : NonzeroBitVec q, if a_bot ⬝ᵥ w.1 ≠ 0 then 1 else 0) =
        ∑ v : Fin q → ZMod 2, if a_bot ⬝ᵥ v ≠ 0 then 1 else 0 := by
      rw [← Equiv.sum_comp (TauCeti.optionNonzeroBitVecEquiv q), Fintype.sum_option]
      simp only [TauCeti.optionNonzeroBitVecEquiv_none, TauCeti.optionNonzeroBitVecEquiv_some,
        dotProduct_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : a_bot ⬝ᵥ w.1 = 0 <;> simp [hw]
    rw [hsum_eq, ← Finset.card_filter, (card_dotProduct_eq_and_ne hbot 0).2]

/-- Rows of `subspaceComplementBlockMatrix p q` are linearly independent whenever `1 ≤ q`. -/
theorem linearIndependent_row_subspaceComplementBlockMatrix {p q : ℕ} (hq : 1 ≤ q) :
    LinearIndependent (ZMod 2) (subspaceComplementBlockMatrix p q).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hvm : a ᵥ* subspaceComplementBlockMatrix p q = 0 := by
    ext c
    simpa [Matrix.vecMul, dotProduct] using congrFun ha c
  let a_top : Fin p → ZMod 2 := fun i ↦ a (Fin.castAdd q i)
  let a_bot : Fin q → ZMod 2 := fun l ↦ a (Fin.natAdd p l)
  have hw := hammingNorm_append_vecMul_subspaceComplementBlockMatrix a_top a_bot
  rw [fin_append_split a, hvm, hammingNorm_zero] at hw
  have h2q : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have hp1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hp0 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hq1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
  split_ifs at hw with h0 htop
  · intro r
    rcases fin_add_cases r with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · exact congrFun h0.1 i
    · exact congrFun h0.2 l
  · exfalso
    have : 0 < (2 ^ q - 1) * 2 ^ (p - 1) := Nat.mul_pos (by omega) hp1
    omega
  · exfalso
    have : 0 < 2 ^ (q - 1) * 2 ^ p := Nat.mul_pos hq1 hp0
    omega

/-- Dimension `p + q` of `(subspaceComplementBlockMatrix p q).generatedBy` when `1 ≤ q`. -/
theorem finrank_subspaceComplementBlockMatrix {p q : ℕ} (hq : 1 ≤ q) :
    Module.finrank (ZMod 2) (subspaceComplementBlockMatrix p q).generatedBy = p + q := by
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (subspaceComplementBlockMatrix p q).isGeneratorMatrix_generatedBy
    (linearIndependent_row_subspaceComplementBlockMatrix hq)
  simpa using hcard.symm

/-- `(subspaceComplementBlockMatrix p q).generatedBy` is `2 ^ (p - 1)`-divisible. -/
theorem isDivisible_subspaceComplementBlockMatrix (p q : ℕ) :
    (subspaceComplementBlockMatrix p q).generatedBy.IsDivisible (2 ^ (p - 1)) := by
  rw [TauCeti.LinearCode.isDivisible_iff]
  intro c hc
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  rw [← fin_append_split a, hammingNorm_append_vecMul_subspaceComplementBlockMatrix]
  split_ifs with h0 htop
  · exact dvd_zero _
  · exact dvd_mul_left _ _
  · by_cases hp : p = 0
    · subst hp; simp
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
      rw [show 2 ^ p = 2 * 2 ^ (p - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm], ← mul_assoc]
      exact dvd_mul_left _ _

/-- Exact two-weight set `{2^{p+q-1} - 2^{p-1}, 2^{p+q-1}}` of
`(subspaceComplementBlockMatrix p q).generatedBy` for `1 ≤ p` and `2 ≤ q`. -/
theorem nonzeroWeights_subspaceComplementBlockMatrix {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    {w : ℕ | ∃ c ∈ (subspaceComplementBlockMatrix p q).generatedBy, c ≠ 0 ∧ hammingNorm c = w} =
      {2 ^ (p + q - 1) - 2 ^ (p - 1), 2 ^ (p + q - 1)} := by
  have hw1_eq : (2 ^ q - 1) * 2 ^ (p - 1) = 2 ^ (p + q - 1) - 2 ^ (p - 1) := by
    rw [Nat.sub_mul, one_mul, ← pow_add, show q + (p - 1) = p + q - 1 by omega]
  have hw2_eq : 2 ^ (q - 1) * 2 ^ p = 2 ^ (p + q - 1) := by
    rw [← pow_add, show q - 1 + p = p + q - 1 by omega]
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, hc0, rfl⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    rw [← fin_append_split a, hammingNorm_append_vecMul_subspaceComplementBlockMatrix]
    split_ifs with h0 htop
    · exfalso
      apply hc0
      have ha0 : a = 0 := by
        ext r
        rcases fin_add_cases r with ⟨i, rfl⟩ | ⟨l, rfl⟩
        · exact congrFun h0.1 i
        · exact congrFun h0.2 l
      rw [ha0, Matrix.zero_vecMul]
    · exact Or.inl hw1_eq
    · exact Or.inr hw2_eq
  · rintro (rfl | rfl)
    · let u₀ : Fin p → ZMod 2 := Pi.single ⟨0, hp⟩ 1
      have htop : u₀ ≠ 0 := fun h ↦ by
        have h10 : (1 : ZMod 2) = 0 := by simpa [u₀] using congrFun h ⟨0, hp⟩
        exact one_ne_zero h10
      let a := Fin.append u₀ (0 : Fin q → ZMod 2)
      have hw : hammingNorm (a ᵥ* subspaceComplementBlockMatrix p q) =
          2 ^ (p + q - 1) - 2 ^ (p - 1) := by
        simp [a, hammingNorm_append_vecMul_subspaceComplementBlockMatrix, htop, hw1_eq]
      have hpos : 0 < 2 ^ (p + q - 1) - 2 ^ (p - 1) := by
        rw [← hw1_eq]
        have : 4 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
        exact Nat.mul_pos (by omega) Nat.one_le_two_pow
      refine ⟨a ᵥ* subspaceComplementBlockMatrix p q, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
        fun h0 ↦ ?_, hw⟩
      rw [h0, hammingNorm_zero] at hw; omega
    · let w₀ : Fin q → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
      have hbot : w₀ ≠ 0 := fun h ↦ by
        have h10 : (1 : ZMod 2) = 0 := by simpa [w₀] using congrFun h ⟨0, by omega⟩
        exact one_ne_zero h10
      let a := Fin.append (0 : Fin p → ZMod 2) w₀
      have hw : hammingNorm (a ᵥ* subspaceComplementBlockMatrix p q) = 2 ^ (p + q - 1) := by
        simp [a, hammingNorm_append_vecMul_subspaceComplementBlockMatrix, hbot, hw2_eq]
      have hpos : 0 < 2 ^ (p + q - 1) := Nat.one_le_two_pow
      refine ⟨a ᵥ* subspaceComplementBlockMatrix p q, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
        fun h0 ↦ ?_, hw⟩
      rw [h0, hammingNorm_zero] at hw; omega

/-- Minimum Hamming distance `2^{p+q-1} - 2^{p-1}` of
`(subspaceComplementBlockMatrix p q).generatedBy` for `1 ≤ p` and `2 ≤ q`. -/
theorem hammingMinDist_subspaceComplementBlockMatrix {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ((subspaceComplementBlockMatrix p q).generatedBy :
      Set (FGBlockCoord p q → ZMod 2)).hammingMinDist = 2 ^ (p + q - 1) - 2 ^ (p - 1) := by
  have hweights := nonzeroWeights_subspaceComplementBlockMatrix hp hq
  have hw1_mem : 2 ^ (p + q - 1) - 2 ^ (p - 1) ∈
      {w : ℕ | ∃ c ∈ (subspaceComplementBlockMatrix p q).generatedBy,
        c ≠ 0 ∧ hammingNorm c = w} := by
    rw [hweights]; exact Set.mem_insert _ _
  obtain ⟨c₀, hc₀, hc₀0, hcw₀⟩ := hw1_mem
  have hne_bot : (subspaceComplementBlockMatrix p q).generatedBy.toAddSubgroup ≠ ⊥ := by
    intro h
    have : c₀ ∈ (⊥ : AddSubgroup (FGBlockCoord p q → ZMod 2)) := h ▸ hc₀
    exact hc₀0 this
  apply le_antisymm
  · exact hcw₀ ▸ Set.hammingMinDist_le_hammingNorm
      (subspaceComplementBlockMatrix p q).generatedBy.zero_mem hc₀ hc₀0
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro c hc hc0
    have hmem : hammingNorm c ∈ ({2 ^ (p + q - 1) - 2 ^ (p - 1), 2 ^ (p + q - 1)} : Set ℕ) := by
      rw [← hweights]; exact ⟨c, hc, hc0, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · rw [h]
    · rw [h]; exact Nat.sub_le _ _

private lemma dotProduct_linearMap_apply {m n : ℕ}
    (f : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (a : Fin n → ZMod 2)
    (x : Fin m → ZMod 2) :
    (fun r : Fin m ↦ a ⬝ᵥ f (Pi.single r 1)) ⬝ᵥ x = a ⬝ᵥ f x := by
  have hx : x = ∑ r : Fin m, x r • (Pi.single r 1 : Fin m → ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [dotProduct, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, map_smul, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma exists_linearEquiv_map_subspace {s p q : ℕ} (hspq : p + q = s)
    {P : Submodule (ZMod 2) (Fin s → ZMod 2)} (hP : Module.finrank (ZMod 2) P = p) :
    ∃ L : (Fin s → ZMod 2) ≃ₗ[ZMod 2] (Fin (p + q) → ZMod 2),
      ∀ x : Fin s → ZMod 2, x ∈ P ↔ L x ∈ canonicalRemovedSubspace p q := by
  obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
  let P₀ := canonicalRemovedSubspace p q
  let Q₀ : Submodule (ZMod 2) (Fin (p + q) → ZMod 2) :=
    { carrier := {v | ∀ i : Fin p, v (Fin.castAdd q i) = 0}
      add_mem' := fun ha hb i ↦ by simp [ha i, hb i]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun c _ hx i ↦ by simp [hx i] }
  have hP₀Q₀ : IsCompl P₀ Q₀ := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨h1, h2⟩ ↦ funext fun r ↦ ?_, fun h ↦ by simp [h]⟩
      rcases fin_add_cases r with ⟨i, rfl⟩ | ⟨l, rfl⟩
      · exact h2 i
      · exact h1 l
    · ext v
      simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
      exact ⟨Fin.append (fun i ↦ v (Fin.castAdd q i)) 0, fun l ↦ by simp,
        Fin.append 0 (fun l ↦ v (Fin.natAdd p l)), fun i ↦ by simp,
        funext fun r ↦ by rcases fin_add_cases r with ⟨i, rfl⟩ | ⟨l, rfl⟩ <;> simp⟩
  have hfinP₀ : Module.finrank (ZMod 2) P₀ = p := finrank_canonicalRemovedSubspace p q
  have hsum1 := Submodule.finrank_add_eq_of_isCompl hPQ
  have hsum2 := Submodule.finrank_add_eq_of_isCompl hP₀Q₀
  rw [Module.finrank_fin_fun] at hsum1 hsum2
  let eP : P ≃ₗ[ZMod 2] P₀ := LinearEquiv.ofFinrankEq P P₀ (hP.trans hfinP₀.symm)
  let eQ : Q ≃ₗ[ZMod 2] Q₀ := LinearEquiv.ofFinrankEq Q Q₀ (by omega)
  let L : (Fin s → ZMod 2) ≃ₗ[ZMod 2] (Fin (p + q) → ZMod 2) :=
    (Submodule.prodEquivOfIsCompl P Q hPQ).symm.trans
      ((eP.prodCongr eQ).trans (Submodule.prodEquivOfIsCompl P₀ Q₀ hP₀Q₀))
  refine ⟨L, fun x ↦ ?_⟩
  set pq := (Submodule.prodEquivOfIsCompl P Q hPQ).symm x
  have hx_eq : x = (pq.1 : Fin s → ZMod 2) + (pq.2 : Fin s → ZMod 2) := by
    simpa [pq] using ((Submodule.prodEquivOfIsCompl P Q hPQ).apply_symm_apply x).symm
  have hLx_eq : L x = (eP pq.1 : Fin (p + q) → ZMod 2) + (eQ pq.2 : Fin (p + q) → ZMod 2) := rfl
  constructor
  · intro hxP
    have hpq2 : pq.2 = 0 := by
      have hmemQ : (pq.2 : Fin s → ZMod 2) ∈ P ⊓ Q :=
        ⟨by rw [show (pq.2 : Fin s → ZMod 2) = x - pq.1 by rw [hx_eq]; abel]
            exact P.sub_mem hxP pq.1.2, pq.2.2⟩
      rw [hPQ.disjoint.eq_bot] at hmemQ
      exact Subtype.ext hmemQ
    rw [hLx_eq, hpq2, map_zero, Submodule.coe_zero, add_zero]
    exact (eP pq.1).2
  · intro hLP₀
    have heQ2 : eQ pq.2 = 0 := by
      have hmemQ₀ : (eQ pq.2 : Fin (p + q) → ZMod 2) ∈ P₀ ⊓ Q₀ :=
        ⟨by rw [show (eQ pq.2 : Fin (p + q) → ZMod 2) = L x - eP pq.1 by rw [hLx_eq]; abel]
            exact P₀.sub_mem hLP₀ (eP pq.1).2, (eQ pq.2).2⟩
      rw [hP₀Q₀.disjoint.eq_bot] at hmemQ₀
      exact Subtype.ext hmemQ₀
    have hpq2 : pq.2 = 0 := eQ.injective (heQ2.trans (map_zero eQ).symm)
    rw [hx_eq, hpq2, Submodule.coe_zero, add_zero]
    exact pq.1.2

private lemma isPermutationEquivalent_of_injective_range_subspaceComplement {ι : Type*}
    {s p q : ℕ} (hspq : p + q = s) {S : Matrix (Fin s) ι (ZMod 2)}
    (hinj : Function.Injective S.col) {P : Submodule (ZMod 2) (Fin s → ZMod 2)}
    (hP : Module.finrank (ZMod 2) P = p)
    (hrange : Set.range S.col = subspaceComplementPts P) :
    TauCeti.IsPermutationEquivalent S.generatedBy
      (subspaceComplementBlockMatrix p q).generatedBy := by
  obtain ⟨L, hL⟩ := exists_linearEquiv_map_subspace hspq hP
  have hcol_mem : ∀ c : FGBlockCoord p q,
      ∃ j : ι, S.col j = L.symm ((subspaceComplementBlockMatrix p q).col c) := by
    intro c
    change L.symm ((subspaceComplementBlockMatrix p q).col c) ∈ Set.range S.col
    rw [hrange, mem_subspaceComplementPts_iff, hL, L.apply_symm_apply,
      ← mem_subspaceComplementPts_iff, ← range_col_subspaceComplementBlockMatrix]
    exact ⟨c, rfl⟩
  let f : FGBlockCoord p q → ι := fun c ↦ Classical.choose (hcol_mem c)
  have hf : ∀ c : FGBlockCoord p q,
      S.col (f c) = L.symm ((subspaceComplementBlockMatrix p q).col c) :=
    fun c ↦ Classical.choose_spec (hcol_mem c)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun j ↦ ?_⟩
    · apply injective_col_subspaceComplementBlockMatrix p q
      apply L.symm.injective
      rw [← hf c₁, ← hf c₂, h]
    · have hjP : L (S.col j) ∈ Set.range (subspaceComplementBlockMatrix p q).col := by
        rw [range_col_subspaceComplementBlockMatrix, mem_subspaceComplementPts_iff, ← hL,
          ← mem_subspaceComplementPts_iff, ← hrange]
        exact ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hjP
      refine ⟨c, hinj ?_⟩
      rw [hf c, hc, L.symm_apply_apply]
  let e : FGBlockCoord p q ≃ ι := Equiv.ofBijective f hf_bij
  have he_col : ∀ c : FGBlockCoord p q,
      S.col (e c) = L.symm ((subspaceComplementBlockMatrix p q).col c) := hf
  have hreindex : TauCeti.reindex S.generatedBy e =
      (subspaceComplementBlockMatrix p q).generatedBy := by
    ext w
    rw [TauCeti.reindex_def, Submodule.mem_map]
    simp only [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨fun r ↦ a ⬝ᵥ L.symm (Pi.single r 1), ?_⟩
      ext c
      change (fun r ↦ a ⬝ᵥ L.symm (Pi.single r 1)) ⬝ᵥ
          (subspaceComplementBlockMatrix p q).col c = a ⬝ᵥ S.col (e c)
      have hdot := dotProduct_linearMap_apply L.symm.toLinearMap a
        ((subspaceComplementBlockMatrix p q).col c)
      dsimp at hdot
      rw [hdot, he_col c]
    · rintro ⟨a', rfl⟩
      let a : Fin s → ZMod 2 := fun r ↦ a' ⬝ᵥ L (Pi.single r 1)
      refine ⟨a ᵥ* S, ⟨a, rfl⟩, ?_⟩
      ext c
      change a ⬝ᵥ S.col (e c) = a' ⬝ᵥ (subspaceComplementBlockMatrix p q).col c
      have hdot := dotProduct_linearMap_apply L.toLinearMap a'
        (L.symm ((subspaceComplementBlockMatrix p q).col c))
      dsimp [a] at hdot ⊢
      rw [he_col c, hdot, L.apply_symm_apply]
  rw [← hreindex]
  exact (TauCeti.isPermutationEquivalent_reindex S.generatedBy e).symm

/-- **Corollary 2.4** (`\label{cor:exp-blockform}`): for any `p`-dimensional subspace
`P ≤ (Fin s → ZMod 2)`, `subspaceComplementCode P` is permutation-equivalent to
`(subspaceComplementBlockMatrix p (s - p)).generatedBy`. -/
theorem isPermutationEquivalent_subspaceComplementCode {s p : ℕ}
    {P : Submodule (ZMod 2) (Fin s → ZMod 2)} (hP : Module.finrank (ZMod 2) P = p) :
    TauCeti.IsPermutationEquivalent (subspaceComplementCode P)
      (subspaceComplementBlockMatrix p (s - p)).generatedBy := by
  have hp_le : p ≤ s := by
    have := Submodule.finrank_le P
    rw [Module.finrank_fin_fun, hP] at this
    exact this
  have hinj : Function.Injective (subspaceComplementMatrix P).col :=
    fun _ _ h ↦ Subtype.ext (funext fun r ↦ congrFun h r)
  have hrange : Set.range (subspaceComplementMatrix P).col = subspaceComplementPts P := by
    ext v
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
  exact isPermutationEquivalent_of_injective_range_subspaceComplement
    (Nat.add_sub_of_le hp_le) hinj hP hrange

/-- Block length `48` of `FGBlockCoord 4 2` (`\label{eq:exp-blockform}`). -/
theorem card_fg48Coord : Fintype.card (FGBlockCoord 4 2) = 48 := by
  rw [card_fgBlockCoord]
  norm_num

/-- Dimension `6` of `fg48Code`. -/
theorem finrank_fg48Code : Module.finrank (ZMod 2) fg48Code = 6 := by
  rw [fg48Code_def, fg48Matrix_def]
  exact finrank_subspaceComplementBlockMatrix (by decide)

/-- Minimum Hamming distance `24` of `fg48Code`. -/
theorem hammingMinDist_fg48Code :
    (fg48Code : Set (FGBlockCoord 4 2 → ZMod 2)).hammingMinDist = 24 := by
  rw [fg48Code_def, fg48Matrix_def,
    hammingMinDist_subspaceComplementBlockMatrix (by decide) (by decide)]
  norm_num

/-- `fg48Code` is projective. -/
theorem isProjective_fg48Code : fg48Code.IsProjective := by
  rw [fg48Code_def, fg48Matrix_def]
  exact isProjective_subspaceComplementBlockMatrix 4 2

/-- `fg48Code` is `8`-divisible. -/
theorem isDivisible_fg48Code : fg48Code.IsDivisible 8 := by
  rw [fg48Code_def, fg48Matrix_def]
  exact isDivisible_subspaceComplementBlockMatrix 4 2

/-- `fg48Matrix` satisfies the stabilizer-only Campbell–Howard conditions **S1–S3**. -/
theorem satisfiesCHS_fg48Matrix : SatisfiesCHS fg48Matrix :=
  satisfiesCHS_of_isDivisible_eight (fg48Code_def ▸ isDivisible_fg48Code)

/-- `q48CSSCode` has `Z`-distance at least `3`
(`IsMultiplicityFree q48LogicalMatrix fg48Matrix`). -/
theorem three_le_enatZDist_q48CSSCode : (3 : ℕ∞) ≤ q48CSSCode.enatZDist := by
  rw [q48CSSCode_def]
  exact three_le_enatZDist_of_isProjective q48LogicalMatrix
    (fg48Code_def ▸ isProjective_fg48Code)

/-- Exact weight distribution of `fg48Code`: `1` word of weight `0`, `60` words of weight `24`,
`3` words of weight `32`, and `0` otherwise (`\label{prop:exp-uniqueness}`). -/
theorem weightDistribution_fg48Code (w : ℕ) :
    (fg48Code : Set (FGBlockCoord 4 2 → ZMod 2)).weightDistribution w =
      if w = 0 then 1 else if w = 24 then 60 else if w = 32 then 3 else 0 := by
  rw [Set.weightDistribution_def]
  have hli : LinearIndependent (ZMod 2) fg48Matrix.row := by
    rw [fg48Matrix_def]
    exact linearIndependent_row_subspaceComplementBlockMatrix (by decide)
  have hG : fg48Code.IsGeneratorMatrix fg48Matrix := by
    rw [fg48Code_def]; exact fg48Matrix.isGeneratorMatrix_generatedBy
  let enc := hG.encodingEquiv hli
  let splitEquiv : (Fin 4 → ZMod 2) × (Fin 2 → ZMod 2) ≃ (Fin 6 → ZMod 2) :=
    { toFun := fun ab ↦ Fin.append ab.1 ab.2
      invFun := fun a ↦ (fun i ↦ a (Fin.castAdd 2 i), fun l ↦ a (Fin.natAdd 4 l))
      left_inv := fun ab ↦ Prod.ext (funext fun i ↦ by simp) (funext fun l ↦ by simp)
      right_inv := fun a ↦ fin_append_split (p := 4) (q := 2) a }
  let subEquiv : {x : FGBlockCoord 4 2 → ZMod 2 // x ∈ (fg48Code : Set _) ∧ hammingNorm x = w} ≃
      {ab : (Fin 4 → ZMod 2) × (Fin 2 → ZMod 2) //
        hammingNorm (Fin.append ab.1 ab.2 ᵥ* subspaceComplementBlockMatrix 4 2) = w} :=
    { toFun := fun x ↦ ⟨splitEquiv.symm (enc.symm ⟨x.1, x.2.1⟩), by
        have heq : Fin.append (splitEquiv.symm (enc.symm ⟨x.1, x.2.1⟩)).1
            (splitEquiv.symm (enc.symm ⟨x.1, x.2.1⟩)).2 = enc.symm ⟨x.1, x.2.1⟩ :=
          splitEquiv.apply_symm_apply (enc.symm ⟨x.1, x.2.1⟩)
        rw [heq, ← fg48Matrix_def, hG.vecMul_encodingEquiv_symm_apply hli ⟨x.1, x.2.1⟩]
        exact x.2.2⟩
      invFun := fun ab ↦ ⟨(enc (splitEquiv ab.1)).1, (enc (splitEquiv ab.1)).2, by
        rw [hG.coe_encodingEquiv_apply hli (splitEquiv ab.1), fg48Matrix_def]
        exact ab.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp
        have hsub : enc (splitEquiv (splitEquiv.symm (enc.symm ⟨x.1, x.2.1⟩))) = ⟨x.1, x.2.1⟩ := by
          simp
        exact congrArg Subtype.val hsub
      right_inv := fun ab ↦ Subtype.ext <| by simp }
  rw [Nat.card_congr subEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  split_ifs with hw0 hw24 hw32
  · subst hw0
    have hfilt : (Finset.univ.filter fun ab : (Fin 4 → ZMod 2) × (Fin 2 → ZMod 2) ↦
        hammingNorm (Fin.append ab.1 ab.2 ᵥ* subspaceComplementBlockMatrix 4 2) = 0) =
          {(0, 0)} := by
      ext ⟨a_top, a_bot⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
        hammingNorm_append_vecMul_subspaceComplementBlockMatrix]
      by_cases ht : a_top = 0 <;> by_cases hb : a_bot = 0 <;> simp [ht, hb]
    rw [hfilt, Finset.card_singleton]
  · subst hw24
    have hfilt : (Finset.univ.filter fun ab : (Fin 4 → ZMod 2) × (Fin 2 → ZMod 2) ↦
        hammingNorm (Fin.append ab.1 ab.2 ᵥ* subspaceComplementBlockMatrix 4 2) = 24) =
          (Finset.univ.erase 0) ×ˢ (Finset.univ : Finset (Fin 2 → ZMod 2)) := by
      ext ⟨a_top, a_bot⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_erase, ne_eq, and_true, hammingNorm_append_vecMul_subspaceComplementBlockMatrix]
      by_cases ht : a_top = 0 <;> by_cases hb : a_bot = 0 <;> simp [ht, hb]
    rw [hfilt, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [ZMod.card]
  · subst hw32
    have hfilt : (Finset.univ.filter fun ab : (Fin 4 → ZMod 2) × (Fin 2 → ZMod 2) ↦
        hammingNorm (Fin.append ab.1 ab.2 ᵥ* subspaceComplementBlockMatrix 4 2) = 32) =
          ({0} : Finset (Fin 4 → ZMod 2)) ×ˢ (Finset.univ.erase 0) := by
      ext ⟨a_top, a_bot⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_erase, ne_eq,
        hammingNorm_append_vecMul_subspaceComplementBlockMatrix]
      by_cases ht : a_top = 0 <;> by_cases hb : a_bot = 0 <;> simp [ht, hb]
    rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [ZMod.card]
  · have hfilt : (Finset.univ.filter fun ab : (Fin 4 → ZMod 2) × (Fin 2 → ZMod 2) ↦
        hammingNorm (Fin.append ab.1 ab.2 ᵥ* subspaceComplementBlockMatrix 4 2) = w) = ∅ := by
      ext ⟨a_top, a_bot⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        hammingNorm_append_vecMul_subspaceComplementBlockMatrix]
      by_cases ht : a_top = 0 <;> by_cases hb : a_bot = 0 <;> simp [ht, hb] <;> omega
    rw [hfilt, Finset.card_empty]

/-- Complete `[48, 6, 24]` parameters and weight enumerator of `fg48Code`
(`\label{prop:exp-uniqueness}`, `\label{eq:exp-blockform}`). -/
theorem parameters_fg48Code :
    Fintype.card (FGBlockCoord 4 2) = 48 ∧
      Module.finrank (ZMod 2) fg48Code = 6 ∧
      (fg48Code : Set (FGBlockCoord 4 2 → ZMod 2)).hammingMinDist = 24 ∧
      fg48Code.IsProjective ∧
      fg48Code.IsDivisible 8 ∧
      SatisfiesCHS fg48Matrix ∧
      (fg48Code : Set (FGBlockCoord 4 2 → ZMod 2)).weightDistribution 24 = 60 ∧
      (fg48Code : Set (FGBlockCoord 4 2 → ZMod 2)).weightDistribution 32 = 3 :=
  ⟨card_fg48Coord, finrank_fg48Code, hammingMinDist_fg48Code, isProjective_fg48Code,
    isDivisible_fg48Code, satisfiesCHS_fg48Matrix, weightDistribution_fg48Code 24,
    weightDistribution_fg48Code 32⟩

/-! ### 4. Proposition 2.3 (`\label{prop:exp-uniqueness}`) — Uniqueness of FG48 -/

private lemma exists_four_dim_subspace_of_complement_sections
    (Q : Finset (Fin 6 → ZMod 2)) (hQ_card : Q.card = 16) (h0_Q : 0 ∈ Q)
    (hsec : ∀ a : Fin 6 → ZMod 2, a ≠ 0 →
      (Q.filter fun x ↦ a ⬝ᵥ x = 0).card = 8 ∨
      (Q.filter fun x ↦ a ⬝ᵥ x = 0).card = 16) :
    ∃ V : Submodule (ZMod 2) (Fin 6 → ZMod 2),
      Module.finrank (ZMod 2) V = 4 ∧ ∀ y : Fin 6 → ZMod 2, y ∈ Q ↔ y ∈ V := by
  have huniv6 : (Finset.univ : Finset (Fin 6 → ZMod 2)).card = 64 := by simp [ZMod.card]
  have hA_nz_card : ((Finset.univ : Finset (Fin 6 → ZMod 2)).erase 0).card = 63 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), huniv6]
  have hQ_nz_card : (Q.erase 0).card = 15 := by
    rw [Finset.card_erase_of_mem h0_Q, hQ_card]
  have hinc_col : (∑ a ∈ (Finset.univ : Finset (Fin 6 → ZMod 2)).erase 0,
      ((Q.erase 0).filter fun x ↦ a ⬝ᵥ x = 0).card) = 465 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hconst : ∀ x ∈ Q.erase 0,
        (∑ a ∈ (Finset.univ : Finset (Fin 6 → ZMod 2)).erase 0,
          if a ⬝ᵥ x = 0 then 1 else 0) = 31 := by
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [← Finset.card_filter]
      have heq : (((Finset.univ : Finset (Fin 6 → ZMod 2)).erase 0).filter
          fun a ↦ a ⬝ᵥ x = 0) =
          (Finset.univ.filter fun a : Fin 6 → ZMod 2 ↦ x ⬝ᵥ a = 0).erase 0 := by
        ext a
        simp [dotProduct_comm]
      have h0_in : (0 : Fin 6 → ZMod 2) ∈
          Finset.univ.filter fun a : Fin 6 → ZMod 2 ↦ x ⬝ᵥ a = 0 := by simp
      rw [heq, Finset.card_erase_of_mem h0_in, (card_dotProduct_eq_and_ne hx0 0).1]
      norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hQ_nz_card]
    rfl
  set A16 := ((Finset.univ : Finset (Fin 6 → ZMod 2)).erase 0).filter
    fun a ↦ (Q.filter fun x ↦ a ⬝ᵥ x = 0).card = 16
  set A8 := ((Finset.univ : Finset (Fin 6 → ZMod 2)).erase 0).filter
    fun a ↦ (Q.filter fun x ↦ a ⬝ᵥ x = 0).card = 8
  have hdisj_A : Disjoint A16 A8 := by
    rw [Finset.disjoint_left]
    intro a ha16 ha8
    have h16 := (Finset.mem_filter.mp ha16).2
    have h8 := (Finset.mem_filter.mp ha8).2
    omega
  have hunion_A : A16 ∪ A8 = (Finset.univ : Finset (Fin 6 → ZMod 2)).erase 0 := by
    ext a
    simp only [A16, A8, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun ha ↦ ?_⟩
    rcases hsec a (Finset.mem_erase.mp ha).1 with h8 | h16
    · exact Or.inr ⟨ha, h8⟩
    · exact Or.inl ⟨ha, h16⟩
  have hrow_term : ∀ a : Fin 6 → ZMod 2,
      ((Q.erase 0).filter fun x ↦ a ⬝ᵥ x = 0).card =
        (Q.filter fun x ↦ a ⬝ᵥ x = 0).card - 1 := by
    intro a
    have heq : ((Q.erase 0).filter fun x ↦ a ⬝ᵥ x = 0) =
        (Q.filter fun x ↦ a ⬝ᵥ x = 0).erase 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      exact ⟨fun ⟨⟨hx0, hxQ⟩, hax⟩ ↦ ⟨hx0, hxQ, hax⟩,
        fun ⟨hx0, hxQ, hax⟩ ↦ ⟨⟨hx0, hxQ⟩, hax⟩⟩
    have h0_sec : (0 : Fin 6 → ZMod 2) ∈ Q.filter fun x ↦ a ⬝ᵥ x = 0 :=
      Finset.mem_filter.mpr ⟨h0_Q, dotProduct_zero a⟩
    rw [heq, Finset.card_erase_of_mem h0_sec]
  have hA16_card : A16.card = 3 := by
    have hsum_A : A16.card + A8.card = 63 := by
      rw [← Finset.card_union_of_disjoint hdisj_A, hunion_A, hA_nz_card]
    have hinc_row : A16.card * 15 + A8.card * 7 = 465 := by
      rw [← hinc_col, ← hunion_A, Finset.sum_union hdisj_A]
      have hs16 : (∑ a ∈ A16, ((Q.erase 0).filter fun x ↦ a ⬝ᵥ x = 0).card) =
          A16.card * 15 := by
        have h15 : ∀ a ∈ A16, ((Q.erase 0).filter fun x ↦ a ⬝ᵥ x = 0).card = 15 := by
          intro a ha
          rw [hrow_term a, (Finset.mem_filter.mp ha).2]
        rw [Finset.sum_congr rfl h15, Finset.sum_const, smul_eq_mul]
      have hs8 : (∑ a ∈ A8, ((Q.erase 0).filter fun x ↦ a ⬝ᵥ x = 0).card) =
          A8.card * 7 := by
        have h7 : ∀ a ∈ A8, ((Q.erase 0).filter fun x ↦ a ⬝ᵥ x = 0).card = 7 := by
          intro a ha
          rw [hrow_term a, (Finset.mem_filter.mp ha).2]
        rw [Finset.sum_congr rfl h7, Finset.sum_const, smul_eq_mul]
      rw [hs16, hs8]
    generalize A16.card = n16, A8.card = n8 at hsum_A hinc_row ⊢
    omega
  let W : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
    { carrier := {a | ∀ x ∈ Q, a ⬝ᵥ x = 0}
      add_mem' := fun ha hb x hx ↦ by rw [add_dotProduct, ha x hx, hb x hx, add_zero]
      zero_mem' := fun x _ ↦ zero_dotProduct x
      smul_mem' := fun c a ha x hx ↦ by rw [smul_dotProduct, ha x hx, smul_zero] }
  have hW_mem : ∀ a : Fin 6 → ZMod 2, a ∈ W ↔ a = 0 ∨ a ∈ A16 := by
    intro a
    constructor
    · intro haW
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, ?_⟩)
        have hsub : Q ⊆ Q.filter fun x ↦ a ⬝ᵥ x = 0 :=
          fun x hx ↦ Finset.mem_filter.mpr ⟨hx, haW x hx⟩
        have hle := Finset.card_le_card hsub
        have hge := Finset.card_le_card (Finset.filter_subset (fun x ↦ a ⬝ᵥ x = 0) Q)
        omega
    · rintro (rfl | ha16)
      · exact W.zero_mem
      · have hcard16 : (Q.filter fun x ↦ a ⬝ᵥ x = 0).card = 16 := (Finset.mem_filter.mp ha16).2
        have heq : (Q.filter fun x ↦ a ⬝ᵥ x = 0) = Q :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Q) (by omega)
        intro x hx
        rw [← heq] at hx
        exact (Finset.mem_filter.mp hx).2
  have h0_not_A16 : (0 : Fin 6 → ZMod 2) ∉ A16 := by simp [A16]
  classical
  have hW_finset : (Finset.univ.filter fun a : Fin 6 → ZMod 2 ↦ a ∈ W) = insert 0 A16 := by
    ext a
    simp [hW_mem]
  have hcard_W : Fintype.card W = 4 := by
    rw [Fintype.card_subtype, hW_finset, Finset.card_insert_of_notMem h0_not_A16, hA16_card]
  have hfin_W : Module.finrank (ZMod 2) W = 2 := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    rw [hcard_W, ZMod.card] at hpow
    have hle : Module.finrank (ZMod 2) W ≤ 6 := by simpa using Submodule.finrank_le W
    interval_cases Module.finrank (ZMod 2) W <;> omega
  let V : Submodule (ZMod 2) (Fin 6 → ZMod 2) := W.euclideanDual
  have hfin_V : Module.finrank (ZMod 2) V = 4 := by
    have h := Submodule.finrank_add_finrank_euclideanDual W
    simp only [Fintype.card_fin, hfin_W] at h
    dsimp [V]
    omega
  have hcard_V : (Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ x ∈ V).card = 16 := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
      ZMod.card, hfin_V]
    norm_num
  have hQ_sub_V : Q ⊆ Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ x ∈ V := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, Submodule.mem_euclideanDual]
    exact fun a ha ↦ ha x hx
  have hQ_eq_V : Q = Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ x ∈ V :=
    Finset.eq_of_subset_of_card_le hQ_sub_V (by omega)
  refine ⟨V, hfin_V, fun y ↦ ?_⟩
  rw [hQ_eq_V]
  simp

/-- **Proposition 2.3** (`\label{prop:exp-uniqueness}`): up to coordinate permutation, the unique
projective `8`-divisible `[48, 6]` binary linear code is `fg48Code`. -/
theorem isPermutationEquivalent_fg48Code_of_projective_divisible {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 48) {C : LinearCode (ZMod 2) ι}
    (hdim : Module.finrank (ZMod 2) C = 6) (hproj : C.IsProjective)
    (hdiv : C.IsDivisible 8) : TauCeti.IsPermutationEquivalent C fg48Code := by
  obtain ⟨G, hG, _⟩ := C.exists_isGeneratorMatrix
  let eRow : Fin 6 ≃ Fin (Module.finrank (ZMod 2) C) := finCongr hdim.symm
  let S : Matrix (Fin 6) ι (ZMod 2) := Matrix.of fun r j ↦ G (eRow r) j
  have hS_gen : S.generatedBy = C := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
    ext v
    rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ eRow.symm, ?_⟩
      ext j
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply]
      exact (eRow.sum_comp fun r ↦ a (eRow.symm r) * G r j).symm.trans
        (Finset.sum_congr rfl fun r _ ↦ by simp [S])
    · rintro ⟨b, rfl⟩
      refine ⟨b ∘ eRow, ?_⟩
      ext j
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply, S, Matrix.of_apply]
      exact eRow.sum_comp fun r ↦ b r * G r j
  obtain ⟨hnz, hinj⟩ := isProjective_generatedBy_iff.mp (hS_gen.symm ▸ hproj)
  let P_set : Finset (Fin 6 → ZMod 2) := Finset.univ.image S.col
  have hP_card : P_set.card = 48 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  have h0_not_P : (0 : Fin 6 → ZMod 2) ∉ P_set := by
    simp only [P_set, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨j, hj⟩
    exact hnz j hj
  let Q : Finset (Fin 6 → ZMod 2) := Finset.univ \ P_set
  have huniv6 : (Finset.univ : Finset (Fin 6 → ZMod 2)).card = 64 := by simp [ZMod.card]
  have hQ_card : Q.card = 16 := by
    rw [Finset.card_sdiff, Finset.inter_univ, huniv6, hP_card]
  have h0_Q : (0 : Fin 6 → ZMod 2) ∈ Q :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_not_P⟩
  have hsec_eight_or_sixteen : ∀ a : Fin 6 → ZMod 2, a ≠ 0 →
      (Q.filter fun x ↦ a ⬝ᵥ x = 0).card = 8 ∨
      (Q.filter fun x ↦ a ⬝ᵥ x = 0).card = 16 := by
    intro a ha
    have ha_mem : a ᵥ* S ∈ C := hS_gen ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hdvd8 : 8 ∣ hammingNorm (a ᵥ* S) :=
      TauCeti.LinearCode.isDivisible_iff.mp hdiv _ ha_mem
    have hnorm_P : hammingNorm (a ᵥ* S) = (P_set.filter fun x ↦ a ⬝ᵥ x ≠ 0).card := by
      simp only [P_set, Finset.filter_image, Finset.card_image_of_injective _ hinj]
      rfl
    have hdisj : Disjoint P_set Q := Finset.disjoint_sdiff
    have hunion : P_set ∪ Q = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hpart_ne : (P_set.filter fun x ↦ a ⬝ᵥ x ≠ 0).card +
        (Q.filter fun x ↦ a ⬝ᵥ x ≠ 0).card = 32 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ← Finset.filter_union, hunion, (card_dotProduct_eq_and_ne ha 0).2]
      norm_num
    have hpart_Q : (Q.filter fun x ↦ a ⬝ᵥ x = 0).card +
        (Q.filter fun x ↦ a ⬝ᵥ x ≠ 0).card = 16 := by
      simpa [hQ_card] using card_filter_add_not Q (fun x ↦ a ⬝ᵥ x = 0)
    have h0_sec : (0 : Fin 6 → ZMod 2) ∈ Q.filter fun x ↦ a ⬝ᵥ x = 0 :=
      Finset.mem_filter.mpr ⟨h0_Q, dotProduct_zero a⟩
    have hpos : 1 ≤ (Q.filter fun x ↦ a ⬝ᵥ x = 0).card := Finset.card_pos.mpr ⟨0, h0_sec⟩
    have hle16 : (Q.filter fun x ↦ a ⬝ᵥ x = 0).card ≤ 16 :=
      hQ_card ▸ Finset.card_le_card (Finset.filter_subset _ Q)
    generalize (Q.filter fun x ↦ a ⬝ᵥ x = 0).card = m at hpart_Q hpos hle16 ⊢
    generalize (P_set.filter fun x ↦ a ⬝ᵥ x ≠ 0).card = mp at hnorm_P hpart_ne
    generalize (Q.filter fun x ↦ a ⬝ᵥ x ≠ 0).card = mq at hpart_ne hpart_Q
    rw [hnorm_P] at hdvd8
    omega
  obtain ⟨V, hfin_V, hQV⟩ :=
    exists_four_dim_subspace_of_complement_sections Q hQ_card h0_Q hsec_eight_or_sixteen
  have hrange_S : Set.range S.col = subspaceComplementPts V := by
    ext y
    rw [mem_subspaceComplementPts_iff, ← hQV]
    have hyP : y ∈ Set.range S.col ↔ y ∈ P_set := by simp [P_set]
    have hPQ : y ∈ P_set ↔ y ∉ Q := by simp [Q]
    rw [hyP, hPQ]
  rw [← hS_gen, fg48Code_def, fg48Matrix_def]
  exact isPermutationEquivalent_of_injective_range_subspaceComplement
    (by decide : 4 + 2 = 6) hinj hfin_V hrange_S

/-- Every projective `8`-divisible `[48, 6]` binary linear code has `1` codeword of weight `0`,
`60` codewords of weight `24`, and `3` codewords of weight `32` (`\label{prop:exp-uniqueness}`). -/
theorem weightDistribution_of_projective_divisible_48_6 {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 48) {C : LinearCode (ZMod 2) ι}
    (hdim : Module.finrank (ZMod 2) C = 6) (hproj : C.IsProjective)
    (hdiv : C.IsDivisible 8) (w : ℕ) :
    (C : Set (ι → ZMod 2)).weightDistribution w =
      if w = 0 then 1 else if w = 24 then 60 else if w = 32 then 3 else 0 := by
  rw [(isPermutationEquivalent_fg48Code_of_projective_divisible hcard hdim hproj
    hdiv).weightDistribution_eq w, weightDistribution_fg48Code]

end Papers.arxiv_2610_09341
