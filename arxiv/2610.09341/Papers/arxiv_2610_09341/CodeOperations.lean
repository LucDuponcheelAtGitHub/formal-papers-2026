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
public import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Code Operations, Puncturing, and Candidate Label Search Space

Formalizes Appendix A.2 (`\label{app:exp-facts-generators}`) and Appendix B
(`\label{app:exp-search}`) of Lu and Brown (`arXiv:2610.09341v2`):

1. **Code-space characterization of the nine Campbell–Howard conditions**
   (`\label{cor:exp-ch-codes}`): equivalence of `SatisfiesCH K S` with pairwise/triple codeword
   overlap parities on `NestedCSSCode.ofStacked K S`, evenness of all outer codewords, coordinate
   recovery `|w ∧ K_{i'} ∧ K_{i''}| ≡ x_i (mod 2)` (`(a)`), automatic `logicalDim = 3` and
   row-space disjointness, and preservation under appending the all-ones stabilizer row when `|ι|`
   is even (`(b)`).
2. **Row operations, row bases, and coordinate puncturing** (`\label{def:exp-puncturing}`,
   `\label{lem:exp-generator-operations}`, `\label{eq:exp-puncture-rank}`): left-multiplication
   rank and row-space laws, CH invariance under logical coset shifts and stabilizer row changes
   (`(a)`), syndrome injectivity, column-span surjectivity, projectivity preservation, and row-basis
   extraction (`(b)`), and column-deletion puncturing `punctureCols`, rank-nullity drop via
   `supportedSubcode`, isometric dual zero-extension `zeroExtend`, `Z`-distance monotonicity, and
   CH preservation on zero or duplicated columns (`(c)`).
3. **Candidate label subspace `V_P` and linear third-label search system**
   (`\label{app:exp-search}`, `\label{eq:exp-VA}`, `\label{eq:exp-admissible-pair}`,
   `\label{eq:exp-floor-third-label}`, `\label{eq:exp-third-label-coefficients}`,
   `\label{alg:exp-search}`): the Reed–Muller evaluation map `evSupport`, dual subspace
   `labelCandSubspace`, single-row K1/KS1/KS3 equivalence, admissible label pairs and third-label
   extensions, soundness and completeness of Algorithm 1, and the basis-coefficient linear system.

## Main declarations

* `Papers.«arxiv-2610.09341».satisfiesCH_iff_codeSpace`,
  `Papers.«arxiv-2610.09341».SatisfiesCH.isEven_c₁`,
  `Papers.«arxiv-2610.09341».SatisfiesCH.cast_hammingNorm_mul_eq`,
  `Papers.«arxiv-2610.09341».SatisfiesCH.logicalDim_eq_three`,
  `Papers.«arxiv-2610.09341».SatisfiesCH.fromRows_ones`.
* `Papers.«arxiv-2610.09341».finrank_generatedBy_mul_of_linearIndependent`,
  `Papers.«arxiv-2610.09341».SatisfiesCH.of_row_ops`,
  `Papers.«arxiv-2610.09341».ofStacked_eq_of_row_ops`,
  `Papers.«arxiv-2610.09341».exists_rowBasis_matrix`.
* `Papers.«arxiv-2610.09341».punctureCols`, `Papers.«arxiv-2610.09341».supportedSubcode`,
  `Papers.«arxiv-2610.09341».zeroExtend`,
  `Papers.«arxiv-2610.09341».finrank_sub_finrank_puncture_compl`,
  `Papers.«arxiv-2610.09341».satisfiesCH_punctureCols_support_iff`.
* `Papers.«arxiv-2610.09341».evSupport`, `Papers.«arxiv-2610.09341».labelCandSubspace`,
  `Papers.«arxiv-2610.09341».mem_labelCandSubspace_iff`,
  `Papers.«arxiv-2610.09341».IsAdmissibleLabelPair`,
  `Papers.«arxiv-2610.09341».ExtendsAdmissiblePair`,
  `Papers.«arxiv-2610.09341».satisfiesCH_iff_admissiblePair_ne_zero_and_extends`,
  `Papers.«arxiv-2610.09341».extendsAdmissiblePair_basis_sum_iff`.

## Source correspondence

* `arXiv:2610.09341v2`:
  * Appendix A.2 (`sections/expedited_appendix_artifacts.tex`): `\label{cor:exp-ch-codes}`,
    `\label{def:exp-puncturing}`, `\label{lem:exp-generator-operations}`,
    `\label{eq:exp-puncture-rank}`.
  * Appendix B (`sections/expedited_appendix_artifacts.tex`): `\label{app:exp-search}`,
    `\label{eq:exp-single-label-tests}`, `\label{eq:exp-VA}`, `\label{eq:exp-admissible-pair}`,
    `\label{eq:exp-floor-third-label}`, `\label{eq:exp-third-label-coefficients}`,
    `\label{alg:exp-search}`.
-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. Code-space characterization of the nine CH conditions (Corollary A.6) -/

@[simp]
private lemma fromRows_row_inl {m n o α : Type*} (A : Matrix m o α) (B : Matrix n o α) (i : m) :
    (Matrix.fromRows A B).row (Sum.inl i) = A.row i := rfl

@[simp]
private lemma fromRows_row_inr {m n o α : Type*} (A : Matrix m o α) (B : Matrix n o α) (j : n) :
    (Matrix.fromRows A B).row (Sum.inr j) = B.row j := rfl

private lemma zmod2_mul_self_vec {ι : Type*} (v : ι → ZMod 2) : v * v = v := by
  ext j
  exact (by decide : ∀ x : ZMod 2, x * x = x) (v j)

private lemma zmod2_add_self_vec {ι : Type*} (v : ι → ZMod 2) : v + v = 0 := by
  ext j
  exact (by decide : ∀ x : ZMod 2, x + x = 0) (v j)

private lemma even_hammingNorm_iff_cast_eq_zero {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    Even (hammingNorm v) ↔ (hammingNorm v : ZMod 2) = 0 :=
  ZMod.natCast_eq_zero_iff_even.symm

private lemma odd_hammingNorm_iff_cast_eq_one {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    Odd (hammingNorm v) ↔ (hammingNorm v : ZMod 2) = 1 := by
  rw [← Nat.not_even_iff_odd, even_hammingNorm_iff_cast_eq_zero]
  exact (by decide : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1) (hammingNorm v : ZMod 2)

private lemma dotProduct_eq_zero_iff_even_mul {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    u ⬝ᵥ v = 0 ↔ Even (hammingNorm (u * v)) := by
  rw [TauCeti.dotProduct_eq_hammingNorm_mul, even_hammingNorm_iff_cast_eq_zero]

private lemma dotProduct_eq_one_iff_odd_mul {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    u ⬝ᵥ v = 1 ↔ Odd (hammingNorm (u * v)) := by
  rw [TauCeti.dotProduct_eq_hammingNorm_mul, odd_hammingNorm_iff_cast_eq_one]

private def parityMulLinear (ι : Type*) [Fintype ι] (w : ι → ZMod 2) :
    (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := (v * w) ⬝ᵥ (1 : ι → ZMod 2)
  map_add' u v := by rw [add_mul, add_dotProduct]
  map_smul' c v := by rw [smul_mul_assoc, smul_dotProduct, RingHom.id_apply]

private lemma parityMulLinear_apply {ι : Type*} [Fintype ι] (w v : ι → ZMod 2) :
    parityMulLinear ι w v = (hammingNorm (v * w) : ZMod 2) :=
  TauCeti.dotProduct_one_eq_hammingNorm (v * w)

private lemma forall_span_even_mul_iff {ι : Type*} [Fintype ι] {A : Set (ι → ZMod 2)}
    (w : ι → ZMod 2) :
    (∀ a ∈ Submodule.span (ZMod 2) A, Even (hammingNorm (a * w))) ↔
      ∀ a ∈ A, Even (hammingNorm (a * w)) := by
  simp_rw [even_hammingNorm_iff_cast_eq_zero, ← parityMulLinear_apply]
  exact ⟨fun h a ha ↦ h a (Submodule.subset_span ha), fun h a ha ↦
    Submodule.span_le.mpr (fun x hx ↦ LinearMap.mem_ker.mpr (h x hx)) ha⟩

private lemma forall_generatedBy_even_mul_iff {ι ρ₁ ρ₂ : Type*} [Fintype ι] [Fintype ρ₁]
    [Fintype ρ₂] (M₁ : Matrix ρ₁ ι (ZMod 2)) (M₂ : Matrix ρ₂ ι (ZMod 2)) :
    (∀ a ∈ M₁.generatedBy, ∀ b ∈ M₂.generatedBy, Even (hammingNorm (a * b))) ↔
      ∀ (r₁ : ρ₁) (r₂ : ρ₂), Even (hammingNorm (M₁.row r₁ * M₂.row r₂)) := by
  rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows]
  refine ⟨fun h r₁ r₂ ↦ h _ (Submodule.subset_span ⟨r₁, rfl⟩) _
    (Submodule.subset_span ⟨r₂, rfl⟩), fun h a ha b hb ↦ ?_⟩
  refine (forall_span_even_mul_iff b).mpr ?_ a ha
  rintro _ ⟨r₁, rfl⟩
  rw [mul_comm]
  refine (forall_span_even_mul_iff (M₁.row r₁)).mpr ?_ b hb
  rintro _ ⟨r₂, rfl⟩
  rw [mul_comm]; exact h r₁ r₂

private lemma forall_generatedBy_even_triple_iff {ι ρ₁ ρ₂ ρ₃ : Type*} [Fintype ι] [Fintype ρ₁]
    [Fintype ρ₂] [Fintype ρ₃] (M₁ : Matrix ρ₁ ι (ZMod 2)) (M₂ : Matrix ρ₂ ι (ZMod 2))
    (M₃ : Matrix ρ₃ ι (ZMod 2)) :
    (∀ a ∈ M₁.generatedBy, ∀ b ∈ M₂.generatedBy, ∀ u ∈ M₃.generatedBy,
      Even (hammingNorm (a * b * u))) ↔
      ∀ (r₁ : ρ₁) (r₂ : ρ₂) (r₃ : ρ₃),
        Even (hammingNorm (M₁.row r₁ * M₂.row r₂ * M₃.row r₃)) := by
  refine ⟨fun h r₁ r₂ r₃ ↦ h _ (M₁.row_mem_generatedBy r₁) _ (M₂.row_mem_generatedBy r₂) _
    (M₃.row_mem_generatedBy r₃), fun h a ha b hb u hu ↦ ?_⟩
  rw [Matrix.generatedBy_eq_span_rows] at ha hb hu
  rw [mul_assoc]
  refine (forall_span_even_mul_iff (b * u)).mpr ?_ a ha
  rintro _ ⟨r₁, rfl⟩
  rw [show M₁.row r₁ * (b * u) = b * (M₁.row r₁ * u) by ring]
  refine (forall_span_even_mul_iff (M₁.row r₁ * u)).mpr ?_ b hb
  rintro _ ⟨r₂, rfl⟩
  rw [show M₂.row r₂ * (M₁.row r₁ * u) = u * (M₁.row r₁ * M₂.row r₂) by ring]
  refine (forall_span_even_mul_iff (M₁.row r₁ * M₂.row r₂)).mpr ?_ u hu
  rintro _ ⟨r₃, rfl⟩
  rw [mul_comm]; exact h r₁ r₂ r₃

/-- **Corollary A.6** (`\label{cor:exp-ch-codes}`): `G = [K; S]` satisfies all nine Campbell–Howard
conditions if and only if (i) every pairwise overlap in `C₁` has even weight, (ii) every triple
overlap `a ∧ b ∧ u` (`a, b ∈ C₁`, `u ∈ C₂`) has even weight, and (iii) `K₁ ∧ K₂ ∧ K₃` has odd
weight. -/
theorem satisfiesCH_iff_codeSpace {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    SatisfiesCH K S ↔
      (∀ a ∈ (NestedCSSCode.ofStacked K S).c₁, ∀ b ∈ (NestedCSSCode.ofStacked K S).c₁,
        Even (hammingNorm (a * b))) ∧
      (∀ a ∈ (NestedCSSCode.ofStacked K S).c₁, ∀ b ∈ (NestedCSSCode.ofStacked K S).c₁,
        ∀ u ∈ (NestedCSSCode.ofStacked K S).c₂, Even (hammingNorm (a * b * u))) ∧
      Odd (hammingNorm (K.row 0 * K.row 1 * K.row 2)) := by
  classical
  rw [NestedCSSCode.ofStacked_c₁, NestedCSSCode.ofStacked_c₂, forall_generatedBy_even_mul_iff,
    forall_generatedBy_even_triple_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, h.k3⟩
    · rintro (i | l) (i' | l') <;> simp only [fromRows_row_inl, fromRows_row_inr]
      · by_cases hii' : i = i'
        · subst hii'; rw [zmod2_mul_self_vec]; exact h.k1 i
        · exact h.k2 hii'
      · exact h.ks1 i l'
      · rw [mul_comm]; exact h.ks1 i' l
      · by_cases hll' : l = l'
        · subst hll'; rw [zmod2_mul_self_vec]; exact h.s1 l
        · exact h.s2 hll'
    · rintro (i | l) (i' | l') l'' <;> simp only [fromRows_row_inl, fromRows_row_inr]
      · by_cases hii' : i = i'
        · subst hii'; rw [zmod2_mul_self_vec]; exact h.ks1 i l''
        · exact h.ks2 hii' l''
      · by_cases hll'' : l' = l''
        · subst hll''; rw [mul_assoc, zmod2_mul_self_vec]; exact h.ks1 i l'
        · exact h.ks3 i hll''
      · rw [mul_comm (S.row l) (K.row i')]
        by_cases hll'' : l = l''
        · subst hll''; rw [mul_assoc, zmod2_mul_self_vec]; exact h.ks1 i' l
        · exact h.ks3 i' hll''
      · by_cases h12 : l = l'
        · subst h12; rw [zmod2_mul_self_vec]
          by_cases h13 : l = l''
          · subst h13; rw [zmod2_mul_self_vec]; exact h.s1 l
          · exact h.s2 h13
        · by_cases h13 : l = l''
          · subst h13
            rw [show S.row l * S.row l' * S.row l = S.row l' * (S.row l * S.row l) by ring,
              zmod2_mul_self_vec, mul_comm]
            exact h.s2 h12
          · by_cases h23 : l' = l''
            · subst h23; rw [mul_assoc, zmod2_mul_self_vec]; exact h.s2 h12
            · exact h.s3 h12 h13 h23
  · rintro ⟨h1, h2, h3⟩
    rw [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
    refine ⟨⟨fun i ↦ ?_, fun i i' _ ↦ h1 (Sum.inl i) (Sum.inl i'), h3⟩,
      ⟨fun i l ↦ h1 (Sum.inl i) (Sum.inr l),
       fun i i' l _ ↦ h2 (Sum.inl i) (Sum.inl i') l,
       fun i l l' _ ↦ h2 (Sum.inl i) (Sum.inr l) l'⟩,
      ⟨fun l ↦ ?_, fun l l' _ ↦ h1 (Sum.inr l) (Sum.inr l'),
       fun l l' l'' _ _ _ ↦ h2 (Sum.inr l) (Sum.inr l') l''⟩⟩
    · simpa [zmod2_mul_self_vec] using h1 (Sum.inl i) (Sum.inl i)
    · simpa [zmod2_mul_self_vec] using h1 (Sum.inr l) (Sum.inr l)

/-- Under `SatisfiesCH K S`, every codeword of `(NestedCSSCode.ofStacked K S).c₁` has even
Hamming weight (`\label{cor:exp-ch-codes}`). -/
theorem SatisfiesCH.even_hammingNorm_of_mem_c₁ {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S)
    {a : ι → ZMod 2} (ha : a ∈ (NestedCSSCode.ofStacked K S).c₁) : Even (hammingNorm a) := by
  have h1 := ((satisfiesCH_iff_codeSpace K S).mp h).1 a ha a ha
  rwa [zmod2_mul_self_vec] at h1

/-- Under `SatisfiesCH K S`, the outer classical code `(NestedCSSCode.ofStacked K S).c₁` is an even
binary code (`BinaryCode.IsEven`). -/
theorem SatisfiesCH.isEven_c₁ {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S) :
    BinaryCode.IsEven (NestedCSSCode.ofStacked K S).c₁ :=
  BinaryCode.isEven_iff.mpr fun _ ha ↦ h.even_hammingNorm_of_mem_c₁ ha

private lemma mul_left_self_vec {ι : Type*} (u v : ι → ZMod 2) : u * (u * v) = u * v := by
  rw [← mul_assoc, zmod2_mul_self_vec]

private lemma mul_right_self_vec {ι : Type*} (u v : ι → ZMod 2) : v * (u * v) = u * v := by
  rw [mul_comm u v, ← mul_assoc, zmod2_mul_self_vec, mul_comm]

/-- **Corollary A.6(a)** (`\label{cor:exp-ch-codes}`): for any `w = x ᵥ* K + y ᵥ* S` and any
permutation `(i, i', i'')` of `(0, 1, 2)`, the overlap weight `|w ∧ K_{i'} ∧ K_{i''}|` mod `2`
recovers the logical coordinate `x i`. -/
theorem SatisfiesCH.cast_hammingNorm_mul_eq {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S)
    {w : ι → ZMod 2} {x : Fin 3 → ZMod 2} {y : σ → ZMod 2} (hw : w = x ᵥ* K + y ᵥ* S)
    {i i' i'' : Fin 3} (h12 : i ≠ i') (h13 : i ≠ i'') (h23 : i' ≠ i'') :
    (hammingNorm (w * K.row i' * K.row i'') : ZMod 2) = x i := by
  obtain ⟨_, h2, h3⟩ := (satisfiesCH_iff_codeSpace K S).mp h
  have hvec : x ᵥ* K = ∑ r : Fin 3, x r • K.row r := by
    ext j; simp [Matrix.vecMul, dotProduct]
  have hstab_mem : y ᵥ* S ∈ (NestedCSSCode.ofStacked K S).c₂ :=
    NestedCSSCode.mem_ofStacked_c₂_iff.mpr ⟨y, rfl⟩
  have hK_mem : ∀ r : Fin 3, K.row r ∈ (NestedCSSCode.ofStacked K S).c₁ := fun r ↦
    NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨Pi.single r 1, 0, by simp⟩
  have hstab_zero : parityMulLinear ι (K.row i' * K.row i'') (y ᵥ* S) = 0 := by
    rw [parityMulLinear_apply, mul_comm (y ᵥ* S), ← even_hammingNorm_iff_cast_eq_zero]
    exact h2 _ (hK_mem i') _ (hK_mem i'') _ hstab_mem
  have hexp : (hammingNorm (w * K.row i' * K.row i'') : ZMod 2) =
      ∑ r : Fin 3, x r * (hammingNorm (K.row r * (K.row i' * K.row i'')) : ZMod 2) := by
    rw [hw, mul_assoc, ← parityMulLinear_apply, map_add, hstab_zero, add_zero, hvec, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, parityMulLinear_apply, smul_eq_mul]
  rw [hexp]
  have hk3_one : (hammingNorm (K.row 0 * K.row 1 * K.row 2) : ZMod 2) = 1 :=
    (odd_hammingNorm_iff_cast_eq_one _).mp h3
  have hk2_01 : (hammingNorm (K.row 0 * K.row 1) : ZMod 2) = 0 :=
    (even_hammingNorm_iff_cast_eq_zero _).mp (h.k2 (by decide))
  have hk2_10 : (hammingNorm (K.row 1 * K.row 0) : ZMod 2) = 0 := by rwa [mul_comm]
  have hk2_02 : (hammingNorm (K.row 0 * K.row 2) : ZMod 2) = 0 :=
    (even_hammingNorm_iff_cast_eq_zero _).mp (h.k2 (by decide))
  have hk2_20 : (hammingNorm (K.row 2 * K.row 0) : ZMod 2) = 0 := by rwa [mul_comm]
  have hk2_12 : (hammingNorm (K.row 1 * K.row 2) : ZMod 2) = 0 :=
    (even_hammingNorm_iff_cast_eq_zero _).mp (h.k2 (by decide))
  have hk2_21 : (hammingNorm (K.row 2 * K.row 1) : ZMod 2) = 0 := by rwa [mul_comm]
  have ht012 : K.row 0 * (K.row 1 * K.row 2) = K.row 0 * K.row 1 * K.row 2 := by ring
  have ht021 : K.row 0 * (K.row 2 * K.row 1) = K.row 0 * K.row 1 * K.row 2 := by ring
  have ht102 : K.row 1 * (K.row 0 * K.row 2) = K.row 0 * K.row 1 * K.row 2 := by ring
  have ht120 : K.row 1 * (K.row 2 * K.row 0) = K.row 0 * K.row 1 * K.row 2 := by ring
  have ht201 : K.row 2 * (K.row 0 * K.row 1) = K.row 0 * K.row 1 * K.row 2 := by ring
  have ht210 : K.row 2 * (K.row 1 * K.row 0) = K.row 0 * K.row 1 * K.row 2 := by ring
  fin_cases i <;> fin_cases i' <;> fin_cases i''
  all_goals try contradiction
  all_goals
    simp [Fin.sum_univ_three, mul_left_self_vec, mul_right_self_vec, ht012, ht021, ht102, ht120,
      ht201, ht210, hk2_01, hk2_10, hk2_02, hk2_20, hk2_12, hk2_21, hk3_one]

/-- Parity equivalence form of **Corollary A.6(a)**: `Odd (hammingNorm (w * K.row i' * K.row i''))`
holds if and only if `x i = 1`. -/
theorem SatisfiesCH.odd_hammingNorm_mul_iff {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S)
    {w : ι → ZMod 2} {x : Fin 3 → ZMod 2} {y : σ → ZMod 2} (hw : w = x ᵥ* K + y ᵥ* S)
    {i i' i'' : Fin 3} (h12 : i ≠ i') (h13 : i ≠ i'') (h23 : i' ≠ i'') :
    Odd (hammingNorm (w * K.row i' * K.row i'')) ↔ x i = 1 := by
  rw [odd_hammingNorm_iff_cast_eq_one, h.cast_hammingNorm_mul_eq hw h12 h13 h23]

/-- If `SatisfiesCH K S`, the only logical combination `x ᵥ* K` lying in `S.generatedBy` is `x = 0`.
-/
theorem SatisfiesCH.eq_zero_of_vecMul_mem_generatedBy {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S)
    {x : Fin 3 → ZMod 2} (hx : x ᵥ* K ∈ S.generatedBy) : x = 0 := by
  obtain ⟨y, hy⟩ := Matrix.mem_generatedBy_iff.mp hx
  have hw : (0 : ι → ZMod 2) = x ᵥ* K + y ᵥ* S := by rw [hy, zmod2_add_self_vec]
  ext i; fin_cases i
  · simpa using (h.cast_hammingNorm_mul_eq hw (i := 0) (i' := 1) (i'' := 2)
      (by decide) (by decide) (by decide)).symm
  · simpa using (h.cast_hammingNorm_mul_eq hw (i := 1) (i' := 0) (i'' := 2)
      (by decide) (by decide) (by decide)).symm
  · simpa using (h.cast_hammingNorm_mul_eq hw (i := 2) (i' := 0) (i'' := 1)
      (by decide) (by decide) (by decide)).symm

/-- Every `K, S` satisfying `SatisfiesCH K S` has `𝔽₂`-linearly independent logical rows `K.row`. -/
theorem SatisfiesCH.linearIndependent_row {ι σ : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S) :
    LinearIndependent (ZMod 2) K.row := by
  let S₀ : Matrix (Fin 0) ι (ZMod 2) := 0
  have h₀ : SatisfiesCH K S₀ := by
    rw [satisfiesCH_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
    exact ⟨(satisfiesCH_iff.mp h).1, ⟨fun _ l ↦ Fin.elim0 l, fun _ _ l ↦ Fin.elim0 l,
      fun _ l ↦ Fin.elim0 l⟩, ⟨fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  have hxv : x ᵥ* K = 0 := by ext j; simpa [Matrix.vecMul, dotProduct] using congrFun hx j
  exact congrFun (h₀.eq_zero_of_vecMul_mem_generatedBy (hxv ▸ S₀.generatedBy.zero_mem)) i

/-- Under `SatisfiesCH K S`, the logical row space `K.generatedBy` and stabilizer row space
`S.generatedBy` intersect trivially. -/
theorem SatisfiesCH.disjoint_generatedBy {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S) :
    Disjoint K.generatedBy S.generatedBy := by
  rw [Submodule.disjoint_def]
  intro v hvK hvS
  obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.mp hvK
  rw [h.eq_zero_of_vecMul_mem_generatedBy hvS, zero_vecMul]

/-- Every stacked generator matrix `G = [K; S]` satisfying the nine CH conditions automatically
encodes `k = 3` logical qubits (`(NestedCSSCode.ofStacked K S).logicalDim = 3`). -/
theorem SatisfiesCH.logicalDim_eq_three {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S) :
    (NestedCSSCode.ofStacked K S).logicalDim = 3 := by
  have hc₁_eq : (NestedCSSCode.ofStacked K S).c₁ = K.generatedBy ⊔ S.generatedBy := by
    ext v
    rw [NestedCSSCode.mem_ofStacked_c₁_iff, Submodule.mem_sup]
    simp [Matrix.mem_generatedBy_iff]
  have hK_dim : Module.finrank (ZMod 2) K.generatedBy = 3 := by
    simpa using (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      K.isGeneratorMatrix_generatedBy h.linearIndependent_row).symm
  have hinf : Module.finrank (ZMod 2) ↥(K.generatedBy ⊓ S.generatedBy) = 0 := by
    rw [h.disjoint_generatedBy.eq_bot, finrank_bot]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq K.generatedBy S.generatedBy
  rw [NestedCSSCode.logicalDim_def, hc₁_eq, NestedCSSCode.ofStacked_c₂]
  omega

/-- **Corollary A.6(b)** (`\label{cor:exp-ch-codes}`): when the block length `|ι|` is even,
appending the all-ones vector `1` as a stabilizer row preserves all nine CH conditions. -/
theorem SatisfiesCH.fromRows_ones {ι σ : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (h : SatisfiesCH K S)
    (hn : Even (Fintype.card ι)) :
    SatisfiesCH K (Matrix.fromRows S (Matrix.of fun (_ : Unit) (_ : ι) ↦ (1 : ZMod 2))) := by
  have hones_row :
      (Matrix.of fun (_ : Unit) (_ : ι) ↦ (1 : ZMod 2)).row () = (1 : ι → ZMod 2) := rfl
  have hones_wt : Even (hammingNorm (1 : ι → ZMod 2)) := by
    rwa [show hammingNorm (1 : ι → ZMod 2) = Fintype.card ι by simp [hammingNorm]]
  rw [satisfiesCH_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
  refine ⟨satisfiesCH_iff.mp h |>.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro i (l | ⟨⟩) <;> simp only [fromRows_row_inl, fromRows_row_inr, hones_row, mul_one]
    · exact h.ks1 i l
    · exact h.k1 i
  · rintro i i' (l | ⟨⟩) hii' <;> simp only [fromRows_row_inl, fromRows_row_inr, hones_row, mul_one]
    · exact h.ks2 hii' l
    · exact h.k2 hii'
  · rintro i (l | ⟨⟩) (l' | ⟨⟩) hne <;>
      simp only [fromRows_row_inl, fromRows_row_inr, hones_row, mul_one]
    · exact h.ks3 i fun e ↦ hne (congrArg Sum.inl e)
    · exact h.ks1 i l
    · exact h.ks1 i l'
    · exact False.elim (hne rfl)
  · rintro (l | ⟨⟩) <;> simp only [fromRows_row_inl, fromRows_row_inr, hones_row]
    · exact h.s1 l
    · exact hones_wt
  · rintro (l | ⟨⟩) (l' | ⟨⟩) hne <;>
      simp only [fromRows_row_inl, fromRows_row_inr, hones_row, mul_one, one_mul]
    · exact h.s2 fun e ↦ hne (congrArg Sum.inl e)
    · exact h.s1 l
    · exact h.s1 l'
    · exact False.elim (hne rfl)
  · rintro (l | ⟨⟩) (l' | ⟨⟩) (l'' | ⟨⟩) h12 h13 h23 <;>
      simp only [fromRows_row_inl, fromRows_row_inr, hones_row, mul_one, one_mul]
    · exact h.s3 (fun e ↦ h12 (congrArg Sum.inl e)) (fun e ↦ h13 (congrArg Sum.inl e))
        (fun e ↦ h23 (congrArg Sum.inl e))
    · exact h.s2 fun e ↦ h12 (congrArg Sum.inl e)
    · exact h.s2 fun e ↦ h13 (congrArg Sum.inl e)
    · exact False.elim (h23 rfl)
    · exact h.s2 fun e ↦ h23 (congrArg Sum.inl e)
    · exact False.elim (h13 rfl)
    · exact False.elim (h12 rfl)
    · exact False.elim (h12 rfl)

/-! ### 2. Row operations, row bases, and puncturing (Definition A.7 and Lemma A.8) -/

/-- **Lemma A.8(a)** (left-multiplication rank): if the rows of `G` are linearly independent, then
`rank(Q_mat * G) = rank(Q_mat)` on row spaces (`\label{lem:exp-generator-operations}`). -/
theorem finrank_generatedBy_mul_of_linearIndependent {F ι τ ρ : Type*} [Field F] [Fintype τ]
    [Fintype ρ] (Q_mat : Matrix τ ρ F) (G : Matrix ρ ι F) (hG : LinearIndependent F G.row) :
    Module.finrank F (Q_mat * G).generatedBy = Module.finrank F Q_mat.generatedBy := by
  rw [Matrix.generatedBy_mul_eq_map]
  let f : Q_mat.generatedBy →ₗ[F] (ι → F) := G.vecMulLinear.domRestrict Q_mat.generatedBy
  have hrange : LinearMap.range f = Q_mat.generatedBy.map G.vecMulLinear := by
    ext x; simp [f]
  have hker : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    rw [Submodule.mem_bot]
    ext i
    rw [Fintype.linearIndependent_iff] at hG
    refine hG v.1 ?_ i
    ext j
    simpa [f, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using congrFun hv j
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_bot, add_zero] at hrn
  exact hrn

/-- **Lemma A.8(a)** (left-multiplication row-space inclusion and invertible equality):
`(Q_mat * G).generatedBy ≤ G.generatedBy`, with equality when `IsUnit Q_mat`. -/
theorem generatedBy_mul_le_and_eq_of_isUnit {F ι ρ : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    (Q_mat : Matrix ρ ρ F) (G : Matrix ρ ι F) :
    (Q_mat * G).generatedBy ≤ G.generatedBy ∧
      (IsUnit Q_mat → (Q_mat * G).generatedBy = G.generatedBy) :=
  ⟨Matrix.generatedBy_mul_le Q_mat G, Matrix.generatedBy_mul_eq_of_isUnit Q_mat G⟩

private lemma ofStacked_c₁_le_of_row_ops {F ι κ σ σ' : Type*} [Field F] [Fintype κ] [Fintype σ]
    [Fintype σ'] {K K' : Matrix κ ι F} {S : Matrix σ ι F} {S' : Matrix σ' ι F}
    (hK : ∀ i : κ, K'.row i - K.row i ∈ S.generatedBy) (hS : ∀ l : σ', S'.row l ∈ S.generatedBy) :
    (NestedCSSCode.ofStacked K' S').c₁ ≤ (NestedCSSCode.ofStacked K S).c₁ := by
  classical
  rw [NestedCSSCode.ofStacked_c₁, Matrix.generatedBy_le_iff]
  rintro (i | l) <;> simp only [fromRows_row_inl, fromRows_row_inr]
  · have hKi : K.row i ∈ (NestedCSSCode.ofStacked K S).c₁ :=
      NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨Pi.single i 1, 0, by simp⟩
    have hu : K'.row i - K.row i ∈ (NestedCSSCode.ofStacked K S).c₁ :=
      (NestedCSSCode.ofStacked K S).c₂_le_c₁ ((NestedCSSCode.ofStacked_c₂ K S).symm ▸ hK i)
    simpa [NestedCSSCode.ofStacked_c₁] using (NestedCSSCode.ofStacked K S).c₁.add_mem hKi hu
  · exact (NestedCSSCode.ofStacked K S).c₂_le_c₁ ((NestedCSSCode.ofStacked_c₂ K S).symm ▸ hS l)

/-- **Lemma A.8(a)** (CH invariance under row operations): if `SatisfiesCH K S`, every row `K'_i`
lies in the coset `K_i + S.generatedBy`, and every row of `S'` lies in `S.generatedBy`, then
`SatisfiesCH K' S'`. -/
theorem SatisfiesCH.of_row_ops {ι σ σ' : Type*} [Fintype ι] [Fintype σ]
    {K K' : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {S' : Matrix σ' ι (ZMod 2)}
    (h : SatisfiesCH K S) (hK : ∀ i : Fin 3, K'.row i - K.row i ∈ S.generatedBy)
    (hS : ∀ l : σ', S'.row l ∈ S.generatedBy) : SatisfiesCH K' S' := by
  obtain ⟨h1, h2, h3⟩ := (satisfiesCH_iff_codeSpace K S).mp h
  let u : Fin 3 → ι → ZMod 2 := fun i ↦ K'.row i - K.row i
  have hu_mem : ∀ i, u i ∈ (NestedCSSCode.ofStacked K S).c₂ := fun i ↦
    (NestedCSSCode.ofStacked_c₂ K S).symm ▸ hK i
  have hS'_c₂ : ∀ l : σ', S'.row l ∈ (NestedCSSCode.ofStacked K S).c₂ := fun l ↦
    (NestedCSSCode.ofStacked_c₂ K S).symm ▸ hS l
  have hS'_c₁ : ∀ l : σ', S'.row l ∈ (NestedCSSCode.ofStacked K S).c₁ := fun l ↦
    (NestedCSSCode.ofStacked K S).c₂_le_c₁ (hS'_c₂ l)
  have hK_mem : ∀ i, K.row i ∈ (NestedCSSCode.ofStacked K S).c₁ := fun i ↦
    NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨Pi.single i 1, 0, by simp⟩
  have hK'_mem : ∀ i, K'.row i ∈ (NestedCSSCode.ofStacked K S).c₁ := fun i ↦ by
    have hadd := (NestedCSSCode.ofStacked K S).c₁.add_mem (hK_mem i)
      ((NestedCSSCode.ofStacked K S).c₂_le_c₁ (hu_mem i))
    simpa [u] using hadd
  have htelescope : K'.row 0 * K'.row 1 * K'.row 2 =
      K.row 0 * K.row 1 * K.row 2 +
        (K'.row 1 * K'.row 2 * u 0 + K.row 0 * K'.row 2 * u 1 + K.row 0 * K.row 1 * u 2) := by
    ext j; simp only [u, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring
  have hev0 : parityMulLinear ι 1 (K'.row 1 * K'.row 2 * u 0) = 0 := by
    rw [parityMulLinear_apply, mul_one, ← even_hammingNorm_iff_cast_eq_zero]
    exact h2 _ (hK'_mem 1) _ (hK'_mem 2) _ (hu_mem 0)
  have hev1 : parityMulLinear ι 1 (K.row 0 * K'.row 2 * u 1) = 0 := by
    rw [parityMulLinear_apply, mul_one, ← even_hammingNorm_iff_cast_eq_zero]
    exact h2 _ (hK_mem 0) _ (hK'_mem 2) _ (hu_mem 1)
  have hev2 : parityMulLinear ι 1 (K.row 0 * K.row 1 * u 2) = 0 := by
    rw [parityMulLinear_apply, mul_one, ← even_hammingNorm_iff_cast_eq_zero]
    exact h2 _ (hK_mem 0) _ (hK_mem 1) _ (hu_mem 2)
  have hk3' : Odd (hammingNorm (K'.row 0 * K'.row 1 * K'.row 2)) := by
    rw [odd_hammingNorm_iff_cast_eq_one, ← mul_one (K'.row 0 * K'.row 1 * K'.row 2),
      ← parityMulLinear_apply, htelescope, map_add, map_add, map_add, hev0, hev1, hev2]
    simp only [add_zero, parityMulLinear_apply, mul_one]
    exact (odd_hammingNorm_iff_cast_eq_one _).mp h3
  rw [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
  refine ⟨⟨fun i ↦ ?_, fun i i' _ ↦ h1 _ (hK'_mem i) _ (hK'_mem i'), hk3'⟩,
    ⟨fun i l ↦ h1 _ (hK'_mem i) _ (hS'_c₁ l),
     fun i i' l _ ↦ h2 _ (hK'_mem i) _ (hK'_mem i') _ (hS'_c₂ l),
     fun i l l' _ ↦ h2 _ (hK'_mem i) _ (hS'_c₁ l) _ (hS'_c₂ l')⟩,
    ⟨fun l ↦ ?_, fun l l' _ ↦ h1 _ (hS'_c₁ l) _ (hS'_c₁ l'),
     fun l l' l'' _ _ _ ↦ h2 _ (hS'_c₁ l) _ (hS'_c₁ l') _ (hS'_c₂ l'')⟩⟩
  · simpa [zmod2_mul_self_vec] using h1 _ (hK'_mem i) _ (hK'_mem i)
  · simpa [zmod2_mul_self_vec] using h1 _ (hS'_c₁ l) _ (hS'_c₁ l)

/-- **Lemma A.8(a)** (code equality under stabilizer-preserving row operations): if
`∀ i, K'.row i - K.row i ∈ S.generatedBy` and `S'.generatedBy = S.generatedBy`, then
`NestedCSSCode.ofStacked K' S' = NestedCSSCode.ofStacked K S`, preserving `xStabRank`, `logicalDim`,
`enatZDist`, `zDist`, `enatXDist`, and `xDist`. -/
theorem ofStacked_eq_of_row_ops {F ι κ σ σ' : Type*} [Field F] [Fintype κ] [Fintype σ]
    [Fintype σ'] {K K' : Matrix κ ι F} {S : Matrix σ ι F} {S' : Matrix σ' ι F}
    (hK : ∀ i : κ, K'.row i - K.row i ∈ S.generatedBy) (hS : S'.generatedBy = S.generatedBy) :
    NestedCSSCode.ofStacked K' S' = NestedCSSCode.ofStacked K S := by
  have hK_symm : ∀ i : κ, K.row i - K'.row i ∈ S'.generatedBy := fun i ↦ by
    rw [hS, ← neg_sub]; exact S.generatedBy.neg_mem (hK i)
  refine NestedCSSCode.ext (le_antisymm ?_ ?_)
    (by rw [NestedCSSCode.ofStacked_c₂, NestedCSSCode.ofStacked_c₂, hS])
  · exact ofStacked_c₁_le_of_row_ops hK fun l ↦ hS ▸ S'.row_mem_generatedBy l
  · exact ofStacked_c₁_le_of_row_ops hK_symm fun l ↦ hS.symm ▸ S.row_mem_generatedBy l

/-- **Lemma A.8(b)** (zero-syndrome preservation): if `S_I = S.submatrix I id` spans the same code
as `S`, then restricted column `j` is zero iff full column `j` is zero. -/
theorem col_submatrix_eq_zero_iff {F ι κ σ : Type*} [Field F] [Fintype κ] [Fintype σ]
    {S : Matrix σ ι F} {I : κ → σ} (hgen : (S.submatrix I id).generatedBy = S.generatedBy)
    (j : ι) : (S.submatrix I id).col j = 0 ↔ S.col j = 0 := by
  refine ⟨fun hj ↦ funext fun r ↦ ?_, fun hj ↦ funext fun k ↦ congrFun hj (I k)⟩
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp (hgen ▸ S.row_mem_generatedBy r)
  have hc : ∀ k, S (I k) j = 0 := fun k ↦ congrFun hj k
  exact (congrFun ha j).symm.trans (by simp [Matrix.vecMul, dotProduct, hc])

/-- **Lemma A.8(b)** (distinct-syndrome preservation): if `S_I = S.submatrix I id` spans the same
code as `S`, then two columns of `S_I` agree iff the corresponding columns of `S` agree. -/
theorem col_submatrix_eq_iff {F ι κ σ : Type*} [Field F] [Fintype κ] [Fintype σ]
    {S : Matrix σ ι F} {I : κ → σ} (hgen : (S.submatrix I id).generatedBy = S.generatedBy)
    (j j' : ι) : (S.submatrix I id).col j = (S.submatrix I id).col j' ↔ S.col j = S.col j' := by
  refine ⟨fun hjj' ↦ funext fun r ↦ ?_, fun hjj' ↦ funext fun k ↦ congrFun hjj' (I k)⟩
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp (hgen ▸ S.row_mem_generatedBy r)
  have hc : ∀ k, S (I k) j = S (I k) j' := fun k ↦ congrFun hjj' k
  exact (congrFun ha j).symm.trans ((by simp [Matrix.vecMul, dotProduct, hc] :
    (a ᵥ* S.submatrix I id) j = (a ᵥ* S.submatrix I id) j').trans (congrFun ha j'))

/-- **Lemma A.8(b)** (column-space surjectivity of a row basis): if the rows of `M` are linearly
independent, then the columns of `M` span the full syndrome space `κ → F`. -/
theorem span_range_col_eq_top {F ι κ : Type*} [Field F] [Finite κ]
    {M : Matrix κ ι F} (hli : LinearIndependent F M.row) :
    Submodule.span F (Set.range M.col) = ⊤ := by
  cases nonempty_fintype κ
  have hdual : (Submodule.span F (Set.range M.col)).euclideanDual = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    ext k
    rw [Fintype.linearIndependent_iff] at hli
    refine hli v ?_ k
    ext j
    have hdot := Submodule.mem_euclideanDual.mp hv (M.col j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [dotProduct_comm] at hdot
    simpa [Fintype.linearCombination_apply, Matrix.col_def, dotProduct] using hdot
  rw [← Submodule.euclideanDual_euclideanDual (Submodule.span F (Set.range M.col)), hdual,
    eq_top_iff]
  intro x _
  exact Submodule.mem_euclideanDual.mpr fun y hy ↦ by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- **Lemma A.8(b)** (projectivity and CH equivalence for a row basis `S_I`): replacing `S` by a
row-basis submatrix `S_I = S.submatrix I id` preserves `xStabRank = Fintype.card κ`, projectivity of
`C₂`, and all nine CH conditions. -/
theorem rowBasis_submatrix_properties {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) {S : Matrix σ ι (ZMod 2)} {I : κ → σ}
    (hgen : (S.submatrix I id).generatedBy = S.generatedBy)
    (hli : LinearIndependent (ZMod 2) (S.submatrix I id).row) :
    Fintype.card κ = (NestedCSSCode.ofStacked K S).xStabRank ∧
      ((S.submatrix I id).generatedBy.IsProjective ↔ S.generatedBy.IsProjective) ∧
      (SatisfiesCH K (S.submatrix I id) ↔ SatisfiesCH K S) := by
  have hcard : Fintype.card κ = (NestedCSSCode.ofStacked K S).xStabRank := by
    rw [NestedCSSCode.xStabRank_def, NestedCSSCode.ofStacked_c₂]
    exact LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (LinearCode.isGeneratorMatrix_def _ _ |>.mpr hgen) hli
  have hCH : SatisfiesCH K (S.submatrix I id) ↔ SatisfiesCH K S :=
    ⟨fun h ↦ h.of_row_ops (fun _ ↦ by simp) (fun l ↦ hgen.symm ▸ S.row_mem_generatedBy l),
     fun h ↦ h.of_row_ops (fun _ ↦ by simp)
       (fun k ↦ hgen ▸ (S.submatrix I id).row_mem_generatedBy k)⟩
  exact ⟨hcard, by rw [hgen], hCH⟩

/-- Extraction of an injective row-basis selection `I : Fin s → σ` (`s = dim C₂`) from any binary
stabilizer matrix `S` (`\label{lem:exp-generator-operations}`(b)). -/
theorem exists_rowBasis_submatrix {ι σ : Type*} [Fintype σ] (S : Matrix σ ι (ZMod 2)) :
    ∃ I : Fin (Module.finrank (ZMod 2) S.generatedBy) → σ,
      Function.Injective I ∧
        (S.submatrix I id).generatedBy = S.generatedBy ∧
        LinearIndependent (ZMod 2) (S.submatrix I id).row := by
  obtain ⟨s, hli, hgen⟩ := S.exists_linearIndependent_generatedBy_submatrix
  have hcard : Fintype.card s = Module.finrank (ZMod 2) S.generatedBy :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (LinearCode.isGeneratorMatrix_def _ _ |>.mpr hgen) hli
  let e : Fin (Module.finrank (ZMod 2) S.generatedBy) ≃ s :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_, hli.comp e e.injective⟩
  change ((S.submatrix Subtype.val id).submatrix e id).generatedBy = S.generatedBy
  rw [Matrix.generatedBy_submatrix_rows_eq_of_surjective _ e e.surjective, hgen]

/-- Extraction of a full-row-rank `s × |ι|` row-basis submatrix `S_I` of `S` (`s = dim C₂`,
`\label{lem:exp-generator-operations}`(b)). -/
theorem exists_rowBasis_matrix {ι σ : Type*} [Fintype σ] (S : Matrix σ ι (ZMod 2)) :
    ∃ S_I : Matrix (Fin (Module.finrank (ZMod 2) S.generatedBy)) ι (ZMod 2),
      (∃ I : Fin (Module.finrank (ZMod 2) S.generatedBy) → σ, S_I = S.submatrix I id) ∧
        S_I.generatedBy = S.generatedBy ∧
        LinearIndependent (ZMod 2) S_I.row := by
  obtain ⟨I, _, hgen, hli⟩ := exists_rowBasis_submatrix S
  exact ⟨S.submatrix I id, ⟨I, rfl⟩, hgen, hli⟩

/-- **Definition A.7** (`\label{def:exp-puncturing}`): column-punctured matrix obtained by deleting
the coordinate set `J : Set ι` (retaining `↑Jᶜ`). -/
def punctureCols {ρ ι R : Type*} (M : Matrix ρ ι R) (J : Set ι) : Matrix ρ ↑Jᶜ R :=
  M.submatrix id Subtype.val

theorem punctureCols_def {ρ ι R : Type*} (M : Matrix ρ ι R) (J : Set ι) :
    punctureCols M J = M.submatrix id Subtype.val := by rfl

@[simp]
theorem punctureCols_apply {ρ ι R : Type*} (M : Matrix ρ ι R) (J : Set ι) (r : ρ) (j : ↑Jᶜ) :
    punctureCols M J r j = M r j.1 := by rfl

/-- **Lemma A.8(c)**: deleting columns in `J` from `M` generates `TauCeti.puncture M.generatedBy Jᶜ`
(`\label{lem:exp-generator-operations}`). -/
theorem generatedBy_punctureCols {F ρ ι : Type*} [Field F] [Fintype ρ] (M : Matrix ρ ι F)
    (J : Set ι) : (punctureCols M J).generatedBy = TauCeti.puncture M.generatedBy Jᶜ := by
  ext y; rw [Matrix.mem_generatedBy_iff, TauCeti.mem_puncture]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a ᵥ* M, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, fun j ↦ congrFun ha j⟩,
    fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  exact ⟨a, funext fun j ↦ hxy j⟩

/-- Puncturing both blocks `K` and `S` on `J` produces
`(NestedCSSCode.ofStacked K S).puncture Jᶜ`. -/
theorem ofStacked_punctureCols {F ι κ σ : Type*} [Field F] [Fintype κ] [Fintype σ]
    (K : Matrix κ ι F) (S : Matrix σ ι F) (J : Set ι) :
    NestedCSSCode.ofStacked (punctureCols K J) (punctureCols S J) =
      (NestedCSSCode.ofStacked K S).puncture Jᶜ := by
  have hfrom : Matrix.fromRows (punctureCols K J) (punctureCols S J) =
      punctureCols (Matrix.fromRows K S) J := by ext r j; cases r <;> rfl
  refine NestedCSSCode.ext ?_ ?_
  · rw [NestedCSSCode.ofStacked_c₁, hfrom, generatedBy_punctureCols, NestedCSSCode.puncture_c₁,
      NestedCSSCode.ofStacked_c₁]
  · rw [NestedCSSCode.ofStacked_c₂, generatedBy_punctureCols, NestedCSSCode.puncture_c₂,
      NestedCSSCode.ofStacked_c₂]

/-- Subcode `{c ∈ C | supp(c) ⊆ J}` of codewords of `C` supported inside `J`
(`\label{eq:exp-puncture-rank}`). -/
def supportedSubcode {F ι : Type*} [Semiring F] (C : LinearCode F ι) (J : Set ι) :
    LinearCode F ι :=
  C ⊓ Submodule.pi Jᶜ fun _ ↦ ⊥

theorem supportedSubcode_def {F ι : Type*} [Semiring F] (C : LinearCode F ι) (J : Set ι) :
    supportedSubcode C J = C ⊓ Submodule.pi Jᶜ fun _ ↦ ⊥ := by rfl

@[simp]
theorem mem_supportedSubcode_iff {F ι : Type*} [Semiring F] {C : LinearCode F ι} {J : Set ι}
    {c : ι → F} :
    c ∈ supportedSubcode C J ↔ c ∈ C ∧ Function.support c ⊆ J := by
  rw [supportedSubcode_def, Submodule.mem_inf, Submodule.mem_pi]
  simp only [Submodule.mem_bot, Set.mem_compl_iff]
  refine and_congr_right' ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · by_contra hij; exact hi (h i hij)
  · by_contra hci; exact hi (h hci)

/-- **Equation (A.4)** (`\label{eq:exp-puncture-rank}`): puncturing `J` drops the dimension of `C`
by `dim {c ∈ C | supp(c) ⊆ J} ≤ |J|`. -/
theorem finrank_sub_finrank_puncture_compl {F ι : Type*} [Field F] [Finite ι]
    (C : LinearCode F ι) (J : Set ι) :
    Module.finrank F C - Module.finrank F (TauCeti.puncture C Jᶜ) =
      Module.finrank F (supportedSubcode C J) ∧
      Module.finrank F (supportedSubcode C J) ≤ J.ncard := by
  have hadd := TauCeti.finrank_shorten_add_finrank_puncture_compl C J
  have hsh := TauCeti.finrank_shorten_eq C J
  rw [← supportedSubcode_def] at hsh
  have hnc := TauCeti.finrank_le_finrank_puncture_add_ncard_compl C Jᶜ
  rw [compl_compl] at hnc
  exact ⟨by omega, by omega⟩

/-- Zero-extension linear map `ι_J : (s → F) →ₗ[F] (ι → F)` extending words on `s : Set ι` by `0`
outside `s` (`\label{lem:exp-generator-operations}`(c)). -/
noncomputable def zeroExtend {F ι : Type*} [Semiring F] (s : Set ι) :
    (s → F) →ₗ[F] (ι → F) where
  toFun y := Subtype.val.extend y 0
  map_add' x y := by
    ext i; by_cases hi : i ∈ s
    · have h1 := Subtype.coe_injective.extend_apply x 0 ⟨i, hi⟩
      have h2 := Subtype.coe_injective.extend_apply y 0 ⟨i, hi⟩
      have h3 := Subtype.coe_injective.extend_apply (x + y) 0 ⟨i, hi⟩
      exact h3.trans ((Pi.add_apply x y ⟨i, hi⟩).trans (congrArg₂ (· + ·) h1.symm h2.symm))
    · have hnot : ¬∃ a : s, (a : ι) = i := fun ⟨⟨_, hj⟩, hji⟩ ↦ hi (hji ▸ hj)
      simp [Function.extend_apply' _ _ _ hnot]
  map_smul' c x := by
    ext i; by_cases hi : i ∈ s
    · have h1 := Subtype.coe_injective.extend_apply x 0 ⟨i, hi⟩
      have h2 := Subtype.coe_injective.extend_apply (c • x) 0 ⟨i, hi⟩
      exact h2.trans (by simp [h1])
    · have hnot : ¬∃ a : s, (a : ι) = i := fun ⟨⟨_, hj⟩, hji⟩ ↦ hi (hji ▸ hj)
      simp [Function.extend_apply' _ _ _ hnot]

theorem zeroExtend_def {F ι : Type*} [Semiring F] (s : Set ι) (y : s → F) :
    zeroExtend s y = Subtype.val.extend y 0 := by rfl

/-- **Lemma A.8(c)**: `zeroExtend Jᶜ` maps `(TauCeti.puncture C Jᶜ).euclideanDual` into
`C.euclideanDual` (in fact `zeroExtend Jᶜ v' ∈ C.euclideanDual ↔ v' ∈ C'⊥`). -/
theorem zeroExtend_mem_euclideanDual_iff {F ι : Type*} [Field F] [Fintype ι]
    (C : LinearCode F ι) (J : Set ι) [Fintype ↑Jᶜ] (v' : ↑Jᶜ → F) :
    zeroExtend Jᶜ v' ∈ C.euclideanDual ↔ v' ∈ (TauCeti.puncture C Jᶜ).euclideanDual := by
  rw [TauCeti.euclideanDual_puncture, TauCeti.mem_shorten_iff_extend_mem, zeroExtend_def]

/-- **Lemma A.8(c)**: `zeroExtend s` is isometric with respect to `hammingNorm`. -/
theorem hammingNorm_zeroExtend {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι]
    (s : Set ι) [Fintype s] (v' : s → F) :
    hammingNorm (zeroExtend s v') = hammingNorm v' := by
  classical
  rw [zeroExtend_def, hammingNorm, hammingNorm]; symm
  refine Finset.card_bij (fun (j : s) _ ↦ (j : ι))
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [Subtype.coe_injective.extend_apply]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases his : i ∈ s
    · refine ⟨⟨i, his⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rwa [← Subtype.coe_injective.extend_apply v' 0 ⟨i, his⟩]
    · have hnot : ¬∃ a : s, (a : ι) = i := fun ⟨⟨_, hj⟩, hji⟩ ↦ his (hji ▸ hj)
      rw [Function.extend_apply' _ _ _ hnot] at hi
      exact False.elim (hi rfl)

/-- **Lemma A.8(c)**: puncturing `K` and `S` on `J` never decreases `enatZDist`. -/
theorem enatZDist_le_punctureCols {F ι κ σ : Type*} [Field F] [DecidableEq F] [Fintype ι]
    [Fintype κ] [Fintype σ] (K : Matrix κ ι F) (S : Matrix σ ι F) (J : Set ι) [Fintype ↑Jᶜ] :
    (NestedCSSCode.ofStacked K S).enatZDist ≤
      (NestedCSSCode.ofStacked (punctureCols K J) (punctureCols S J)).enatZDist := by
  rw [ofStacked_punctureCols]; exact (NestedCSSCode.ofStacked K S).enatZDist_le_puncture Jᶜ

/-- **Lemma A.8(c)**: when the punctured generator matrix retains `c₂ < c₁`, puncturing never
decreases `zDist`. -/
theorem zDist_le_punctureCols {F ι κ σ : Type*} [Field F] [DecidableEq F] [Fintype ι]
    [Fintype κ] [Fintype σ] {K : Matrix κ ι F} {S : Matrix σ ι F} {J : Set ι} [Fintype ↑Jᶜ]
    (hlt : (NestedCSSCode.ofStacked (punctureCols K J) (punctureCols S J)).c₂ <
      (NestedCSSCode.ofStacked (punctureCols K J) (punctureCols S J)).c₁) :
    (NestedCSSCode.ofStacked K S).zDist ≤
      (NestedCSSCode.ofStacked (punctureCols K J) (punctureCols S J)).zDist := by
  rw [ofStacked_punctureCols] at hlt ⊢; exact NestedCSSCode.zDist_le_puncture hlt

private lemma cast_hammingNorm_comp_compl_eq {ι : Type*} [Fintype ι] {J : Set ι} [Fintype ↑Jᶜ]
    {w : ι → ZMod 2} [DecidablePred (· ∈ J)]
    (hJ : ∑ i : ι, (if i ∈ J then w i else 0) = 0) :
    (hammingNorm (fun k : ↑Jᶜ ↦ w k.1) : ZMod 2) = (hammingNorm w : ZMod 2) := by
  classical
  rw [← TauCeti.dotProduct_one_eq_hammingNorm, ← TauCeti.dotProduct_one_eq_hammingNorm]
  simp only [dotProduct, Pi.one_apply, mul_one]
  have hsub : ∑ k : ↑Jᶜ, w k.1 = ∑ i : ι, if i ∉ J then w i else 0 := by
    refine Finset.sum_bij_ne_zero (fun (k : ↑Jᶜ) _ _ ↦ k.1)
      (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Subtype.ext h)
      (fun i _ hi ↦ ?_) (fun k _ _ ↦ by have hk : k.1 ∉ J := k.2; simp [hk])
    by_cases hij : i ∈ J
    · simp [hij] at hi
    · exact ⟨⟨i, hij⟩, Finset.mem_univ _, by simpa [hij] using hi, rfl⟩
  calc ∑ k : ↑Jᶜ, w k.1
      = (∑ i : ι, if i ∈ J then w i else 0) + ∑ i : ι, (if i ∉ J then w i else 0) := by
        rw [hJ, zero_add, hsub]
    _ = ∑ i : ι, w i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hij : i ∈ J <;> simp [hij]

private lemma satisfiesCH_punctureCols_iff_of_closed {ι σ : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {J : Set ι} [Fintype ↑Jᶜ]
    [DecidablePred (· ∈ J)] {P : (ι → ZMod 2) → Prop}
    (hK : ∀ i : Fin 3, P (K.row i)) (hS : ∀ l : σ, P (S.row l))
    (hmul : ∀ {u v}, P u → P v → P (u * v))
    (hsum : ∀ {w}, P w → ∑ i : ι, (if i ∈ J then w i else 0) = 0) :
    SatisfiesCH (punctureCols K J) (punctureCols S J) ↔ SatisfiesCH K S := by
  have heven : ∀ {w : ι → ZMod 2}, P w →
      (Even (hammingNorm (fun k : ↑Jᶜ ↦ w k.1)) ↔ Even (hammingNorm w)) := fun hw ↦ by
    rw [even_hammingNorm_iff_cast_eq_zero, even_hammingNorm_iff_cast_eq_zero,
      cast_hammingNorm_comp_compl_eq (hsum hw)]
  have hodd : ∀ {w : ι → ZMod 2}, P w →
      (Odd (hammingNorm (fun k : ↑Jᶜ ↦ w k.1)) ↔ Odd (hammingNorm w)) := fun hw ↦ by
    rw [odd_hammingNorm_iff_cast_eq_one, odd_hammingNorm_iff_cast_eq_one,
      cast_hammingNorm_comp_compl_eq (hsum hw)]
  simp only [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
  refine and_congr (and_congr (forall_congr' fun i ↦ heven (hK i))
    (and_congr (forall_congr' fun i ↦ forall_congr' fun i' ↦ imp_congr_right fun _ ↦
      heven (hmul (hK i) (hK i'))) (hodd (hmul (hmul (hK 0) (hK 1)) (hK 2)))))
    (and_congr (and_congr (forall_congr' fun i ↦ forall_congr' fun l ↦ heven (hmul (hK i) (hS l)))
      (and_congr (forall_congr' fun i ↦ forall_congr' fun i' ↦ forall_congr' fun l ↦
        imp_congr_right fun _ ↦ heven (hmul (hmul (hK i) (hK i')) (hS l)))
        (forall_congr' fun i ↦ forall_congr' fun l ↦ forall_congr' fun l' ↦
          imp_congr_right fun _ ↦ heven (hmul (hmul (hK i) (hS l)) (hS l')))))
      (and_congr (forall_congr' fun l ↦ heven (hS l))
        (and_congr (forall_congr' fun l ↦ forall_congr' fun l' ↦ imp_congr_right fun _ ↦
          heven (hmul (hS l) (hS l')))
          (forall_congr' fun l ↦ forall_congr' fun l' ↦ forall_congr' fun l'' ↦
            imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
              heven (hmul (hmul (hS l) (hS l')) (hS l''))))))

/-- **Lemma A.8(c)** (puncturing a zero column): if column `j` of `Matrix.fromRows K S` is zero,
then puncturing `{j}` preserves `SatisfiesCH` in both directions. -/
theorem satisfiesCH_punctureCols_singleton_iff {ι σ : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {j : ι}
    [Fintype ↑({j} : Set ι)ᶜ] (hj : (Matrix.fromRows K S).col j = 0) :
    SatisfiesCH (punctureCols K {j}) (punctureCols S {j}) ↔ SatisfiesCH K S := by
  classical
  refine satisfiesCH_punctureCols_iff_of_closed (P := fun w ↦ w j = 0)
    (fun i ↦ congrFun hj (Sum.inl i)) (fun l ↦ congrFun hj (Sum.inr l))
    (fun hu _ ↦ by simp [hu]) fun hw ↦ by simp [hw]

/-- **Lemma A.8(c)** (puncturing two identical columns): if distinct columns `j ≠ j'` of
`Matrix.fromRows K S` are equal, then puncturing `{j, j'}` preserves `SatisfiesCH` in both
directions. -/
theorem satisfiesCH_punctureCols_pair_iff {ι σ : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {j j' : ι}
    [Fintype ↑({j, j'} : Set ι)ᶜ] (hne : j ≠ j')
    (hjj' : (Matrix.fromRows K S).col j = (Matrix.fromRows K S).col j') :
    SatisfiesCH (punctureCols K {j, j'}) (punctureCols S {j, j'}) ↔ SatisfiesCH K S := by
  classical
  refine satisfiesCH_punctureCols_iff_of_closed (P := fun w ↦ w j = w j')
    (fun i ↦ congrFun hjj' (Sum.inl i)) (fun l ↦ congrFun hjj' (Sum.inr l))
    (fun hu hv ↦ by simp [hu, hv]) fun {w} hw ↦ ?_
  have hsplit : ∀ i : ι, (if i ∈ ({j, j'} : Set ι) then w i else 0) =
      (if i = j then w j else 0) + (if i = j' then w j' else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [hne]
    · by_cases hij' : i = j'
      · subst hij'; simp [hne.symm]
      · simp [hij, hij']
  calc ∑ i : ι, (if i ∈ ({j, j'} : Set ι) then w i else 0)
      = (∑ i : ι, if i = j then w j else 0) + ∑ i : ι, (if i = j' then w j' else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hsplit i
    _ = w j + w j' := by simp
    _ = 0 := by rw [hw]; exact congrFun (zmod2_add_self_vec fun _ : Unit ↦ w j') ()

/-- **Lemma A.8(c)** (unified weight-`1` or weight-`2` kernel-word puncturing): if `v : ι → ZMod 2`
equals `Pi.single j 1` or `Pi.single j 1 + Pi.single j' 1` (`j ≠ j'`) and
`(Matrix.fromRows K S) *ᵥ v = 0`, then puncturing `Function.support v` preserves `SatisfiesCH`. -/
theorem satisfiesCH_punctureCols_support_iff {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {v : ι → ZMod 2}
    (hv : (∃ j : ι, v = Pi.single j 1) ∨
      (∃ j j' : ι, j ≠ j' ∧ v = (Pi.single j 1 + Pi.single j' 1 : ι → ZMod 2)))
    [hfin : Fintype ↑(Function.support v)ᶜ]
    (hker : (Matrix.fromRows K S) *ᵥ v = 0) :
    SatisfiesCH (punctureCols K (Function.support v)) (punctureCols S (Function.support v)) ↔
      SatisfiesCH K S := by
  rcases hv with ⟨j, rfl⟩ | ⟨j, j', hne, rfl⟩
  · have hsupp : Function.support (Pi.single j (1 : ZMod 2)) = {j} := by
      ext i; by_cases hij : i = j <;> simp [hij]
    have hcol : (Matrix.fromRows K S).col j = 0 := by simpa [Matrix.mulVec_single_one] using hker
    revert hfin; rw [hsupp]; intro _
    exact satisfiesCH_punctureCols_singleton_iff hcol
  · have hsupp :
        Function.support (Pi.single j 1 + Pi.single j' 1 : ι → ZMod 2) = {j, j'} := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [hne.symm]
      · by_cases hij' : i = j'
        · subst hij'; simp [Pi.single_eq_of_ne hne.symm]
        · simp [hij, hij']
    have hcol : (Matrix.fromRows K S).col j = (Matrix.fromRows K S).col j' := by
      rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hker
      ext r
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (congrFun hker r)
    revert hfin; rw [hsupp]; intro _
    exact satisfiesCH_punctureCols_pair_iff hne hcol

/-! ### 3. Candidate subspace `V_P` and linear third-label system (Appendix B) -/

/-- Reed–Muller evaluation linear map `ev_P : ((Fin s → 𝔽₂) → 𝔽₂) →ₗ[𝔽₂] (ι → 𝔽₂)` evaluating
Boolean functions on the columns of `S` (`\label{eq:exp-VA}`). -/
def evSupport {s : ℕ} {ι : Type*} (S : Matrix (Fin s) ι (ZMod 2)) :
    ((Fin s → ZMod 2) → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) S.col

theorem evSupport_def {s : ℕ} {ι : Type*} (S : Matrix (Fin s) ι (ZMod 2)) :
    evSupport S = LinearMap.funLeft (ZMod 2) (ZMod 2) S.col := by rfl

@[simp]
theorem evSupport_apply {s : ℕ} {ι : Type*} (S : Matrix (Fin s) ι (ZMod 2))
    (f : (Fin s → ZMod 2) → ZMod 2) (j : ι) :
    evSupport S f j = f (S.col j) := by rfl

/-- Candidate logical-label subspace `V_P = (ev_P(RM(2, s)))^⊥ ≤ 𝔽₂^ι` (`\label{eq:exp-VA}`). -/
noncomputable def labelCandSubspace {s : ℕ} {ι : Type*} [Fintype ι]
    (S : Matrix (Fin s) ι (ZMod 2)) : LinearCode (ZMod 2) ι :=
  ((TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S)).euclideanDual

theorem labelCandSubspace_def {s : ℕ} {ι : Type*} [Fintype ι] (S : Matrix (Fin s) ι (ZMod 2)) :
    labelCandSubspace S =
      ((TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S)).euclideanDual := by rfl

/-- Dimension formula `dim V_P = |ι| - dim ev_P(RM(2, s))` (`\label{app:exp-search}`). -/
theorem finrank_labelCandSubspace {s : ℕ} {ι : Type*} [Fintype ι]
    (S : Matrix (Fin s) ι (ZMod 2)) :
    Module.finrank (ZMod 2) (labelCandSubspace S) =
      Fintype.card ι -
        Module.finrank (ZMod 2) ((TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S)) := by
  have h := Submodule.finrank_add_finrank_euclideanDual
    ((TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S))
  rw [labelCandSubspace_def]; omega

private lemma monomialFun_eq_subsetMonomial_filter {s : ℕ} {e : Fin s → ℕ}
    (he : ∀ l : Fin s, e l < 2) :
    TauCeti.monomialFun (ZMod 2) e = subsetMonomial (Finset.univ.filter fun l ↦ e l = 1) := by
  ext v
  rw [TauCeti.monomialFun_apply, subsetMonomial_apply, ← Finset.prod_filter_mul_prod_filter_not
    Finset.univ (fun l : Fin s ↦ e l = 1)]
  have h1 : ∏ x ∈ Finset.univ.filter (fun l ↦ e l = 1), v x ^ e x =
      ∏ x ∈ Finset.univ.filter (fun l ↦ e l = 1), v x :=
    Finset.prod_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2, pow_one]
  have h0 : ∏ x ∈ Finset.univ.filter (fun l ↦ ¬e l = 1), v x ^ e x = 1 :=
    Finset.prod_eq_one fun l hl ↦ by
      have hlt := he l; have hne := (Finset.mem_filter.mp hl).2
      rw [show e l = 0 by omega, pow_zero]
  rw [h1, h0, mul_one]

/-- Dot-product form of `\label{eq:exp-single-label-tests}` and `\label{eq:exp-VA}`:
`κ_row ∈ labelCandSubspace S` iff `κ_row` is orthogonal to `1`, every `S.row l`, and every
`S.row l * S.row l'` (`l ≠ l'`). -/
theorem mem_labelCandSubspace_iff_dotProduct {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} {κ_row : ι → ZMod 2} :
    κ_row ∈ labelCandSubspace S ↔
      κ_row ⬝ᵥ (1 : ι → ZMod 2) = 0 ∧
        (∀ l : Fin s, κ_row ⬝ᵥ S.row l = 0) ∧
        (∀ l l' : Fin s, l ≠ l' → κ_row ⬝ᵥ (S.row l * S.row l') = 0) := by
  rw [labelCandSubspace_def, TauCeti.reedMullerCode_def, ZMod.card 2, Submodule.map_span,
    Submodule.mem_euclideanDual_span]
  constructor
  · intro h
    have hmem : ∀ T : Finset (Fin s), T.card ≤ 2 →
        κ_row ⬝ᵥ evSupport S (subsetMonomial T) = 0 := by
      intro T hT
      let e : Fin s → ℕ := fun l ↦ if l ∈ T then 1 else 0
      have he_lt : ∀ l, e l < 2 := fun l ↦ by simp only [e]; split_ifs <;> omega
      have he_sum : (∑ l : Fin s, (e l : ℤ)) ≤ 2 := by
        rw [← Nat.cast_sum]
        have hsum_eq : ∑ l : Fin s, e l = T.card := by simp [e]
        omega
      have he_mem : e ∈ TauCeti.reducedExponentsLE 2 2 s :=
        TauCeti.mem_reducedExponentsLE_iff.mpr ⟨he_lt, he_sum⟩
      have hmon : TauCeti.monomialFun (ZMod 2) e = subsetMonomial T := by
        rw [monomialFun_eq_subsetMonomial_filter he_lt]
        congr 1; ext l; simp [e]
      rw [dotProduct_comm]
      exact h ⟨TauCeti.monomialFun (ZMod 2) e, ⟨e, he_mem, rfl⟩, by rw [hmon]⟩
    refine ⟨?_, fun l ↦ ?_, fun l l' hne ↦ ?_⟩
    · simpa [show evSupport S (subsetMonomial ∅) = 1 by ext j; simp] using hmem ∅ (by simp)
    · simpa [show evSupport S (subsetMonomial {l}) = S.row l by ext j; simp] using
        hmem {l} (by simp)
    · simpa [show evSupport S (subsetMonomial {l, l'}) = S.row l * S.row l' by
        ext j; simp [Finset.prod_pair hne]] using hmem {l, l'} (by simp [Finset.card_pair hne])
  · rintro ⟨h0, h1, h2⟩ _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    obtain ⟨he_lt, he_sum⟩ := TauCeti.mem_reducedExponentsLE_iff.mp he
    rw [← Nat.cast_sum] at he_sum
    rw [monomialFun_eq_subsetMonomial_filter he_lt, dotProduct_comm]
    set T : Finset (Fin s) := Finset.univ.filter fun l ↦ e l = 1
    have hT_le : T.card ≤ 2 := by
      have h_eq : ∀ l : Fin s, e l = if l ∈ T then 1 else 0 := fun l ↦ by
        have hlt := he_lt l
        by_cases h1' : e l = 1
        · simp [T, h1']
        · have hz : e l = 0 := by omega
          simp [T, hz]
      have hsum_eq : ∑ l : Fin s, e l = T.card := by simp [h_eq]
      omega
    rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2) with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero.mp hc0, show evSupport S (subsetMonomial ∅) = 1 by ext j; simp]
      exact h0
    · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hc1
      rw [hl, show evSupport S (subsetMonomial {l}) = S.row l by ext j; simp]; exact h1 l
    · obtain ⟨l, l', hne, hll'⟩ := Finset.card_eq_two.mp hc2
      rw [hll', show evSupport S (subsetMonomial {l, l'}) = S.row l * S.row l' by
        ext j; simp [Finset.prod_pair hne]]
      exact h2 l l' hne

/-- **Equation (B.2)** (`\label{eq:exp-VA}`): a candidate logical row `κ_row : ι → 𝔽₂` satisfies
single-row **K1**, **KS1**, and **KS3** if and only if `κ_row ∈ labelCandSubspace S`. -/
theorem mem_labelCandSubspace_iff {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} {κ_row : ι → ZMod 2} :
    κ_row ∈ labelCandSubspace S ↔
      Even (hammingNorm κ_row) ∧
        (∀ l : Fin s, Even (hammingNorm (κ_row * S.row l))) ∧
        (∀ l l' : Fin s, l ≠ l' → Even (hammingNorm (κ_row * S.row l * S.row l'))) := by
  rw [mem_labelCandSubspace_iff_dotProduct]
  refine and_congr (by rw [dotProduct_eq_zero_iff_even_mul, mul_one])
    (and_congr (forall_congr' fun l ↦ dotProduct_eq_zero_iff_even_mul κ_row (S.row l))
      (forall_congr' fun l ↦ forall_congr' fun l' ↦ imp_congr_right fun _ ↦ by
        rw [dotProduct_eq_zero_iff_even_mul, ← mul_assoc]))

/-- Ordered admissible first-two-label pair `(κ₁, κ₂)` in `labelCandSubspace S` satisfying pairwise
**K2** and **KS2** (`\label{eq:exp-admissible-pair}`). -/
def IsAdmissibleLabelPair {s : ℕ} {ι : Type*} [Fintype ι]
    (S : Matrix (Fin s) ι (ZMod 2)) (κ₁ κ₂ : ι → ZMod 2) : Prop :=
  κ₁ ∈ labelCandSubspace S ∧
    κ₂ ∈ labelCandSubspace S ∧
    (κ₁ * κ₂) ⬝ᵥ (1 : ι → ZMod 2) = 0 ∧
    ∀ l : Fin s, (κ₁ * κ₂) ⬝ᵥ S.row l = 0

theorem isAdmissibleLabelPair_def {s : ℕ} {ι : Type*} [Fintype ι]
    (S : Matrix (Fin s) ι (ZMod 2)) (κ₁ κ₂ : ι → ZMod 2) :
    IsAdmissibleLabelPair S κ₁ κ₂ =
      (κ₁ ∈ labelCandSubspace S ∧
        κ₂ ∈ labelCandSubspace S ∧
        (κ₁ * κ₂) ⬝ᵥ (1 : ι → ZMod 2) = 0 ∧
        ∀ l : Fin s, (κ₁ * κ₂) ⬝ᵥ S.row l = 0) := by rfl

@[simp]
theorem isAdmissibleLabelPair_iff {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} {κ₁ κ₂ : ι → ZMod 2} :
    IsAdmissibleLabelPair S κ₁ κ₂ ↔
      κ₁ ∈ labelCandSubspace S ∧
        κ₂ ∈ labelCandSubspace S ∧
        (κ₁ * κ₂) ⬝ᵥ (1 : ι → ZMod 2) = 0 ∧
        ∀ l : Fin s, (κ₁ * κ₂) ⬝ᵥ S.row l = 0 := by rfl

/-- Third logical row `κ₃ ∈ labelCandSubspace S` extending `(κ₁, κ₂)` via the linear constraints
**K2**, **KS2**, and **K3** (`\label{eq:exp-floor-third-label}`). -/
def ExtendsAdmissiblePair {s : ℕ} {ι : Type*} [Fintype ι]
    (S : Matrix (Fin s) ι (ZMod 2)) (κ₁ κ₂ κ₃ : ι → ZMod 2) : Prop :=
  κ₃ ∈ labelCandSubspace S ∧
    κ₃ ⬝ᵥ κ₁ = 0 ∧
    κ₃ ⬝ᵥ κ₂ = 0 ∧
    (∀ l : Fin s, κ₃ ⬝ᵥ (S.row l * κ₁) = 0) ∧
    (∀ l : Fin s, κ₃ ⬝ᵥ (S.row l * κ₂) = 0) ∧
    κ₃ ⬝ᵥ (κ₁ * κ₂) = 1

theorem extendsAdmissiblePair_def {s : ℕ} {ι : Type*} [Fintype ι]
    (S : Matrix (Fin s) ι (ZMod 2)) (κ₁ κ₂ κ₃ : ι → ZMod 2) :
    ExtendsAdmissiblePair S κ₁ κ₂ κ₃ =
      (κ₃ ∈ labelCandSubspace S ∧
        κ₃ ⬝ᵥ κ₁ = 0 ∧
        κ₃ ⬝ᵥ κ₂ = 0 ∧
        (∀ l : Fin s, κ₃ ⬝ᵥ (S.row l * κ₁) = 0) ∧
        (∀ l : Fin s, κ₃ ⬝ᵥ (S.row l * κ₂) = 0) ∧
        κ₃ ⬝ᵥ (κ₁ * κ₂) = 1) := by rfl

@[simp]
theorem extendsAdmissiblePair_iff {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} {κ₁ κ₂ κ₃ : ι → ZMod 2} :
    ExtendsAdmissiblePair S κ₁ κ₂ κ₃ ↔
      κ₃ ∈ labelCandSubspace S ∧
        κ₃ ⬝ᵥ κ₁ = 0 ∧
        κ₃ ⬝ᵥ κ₂ = 0 ∧
        (∀ l : Fin s, κ₃ ⬝ᵥ (S.row l * κ₁) = 0) ∧
        (∀ l : Fin s, κ₃ ⬝ᵥ (S.row l * κ₂) = 0) ∧
        κ₃ ⬝ᵥ (κ₁ * κ₂) = 1 := by rfl

/-- On a support `S` satisfying **S1–S3** (`SatisfiesCHS S`), `K` satisfies all nine CH conditions
if and only if `(K.row 0, K.row 1)` is admissible and `K.row 2` extends it
(`\label{eq:exp-admissible-pair}`, `\label{eq:exp-floor-third-label}`). -/
theorem satisfiesCH_iff_admissiblePair_and_extends {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} (hS : SatisfiesCHS S) (K : Matrix (Fin 3) ι (ZMod 2)) :
    SatisfiesCH K S ↔
      IsAdmissibleLabelPair S (K.row 0) (K.row 1) ∧
        ExtendsAdmissiblePair S (K.row 0) (K.row 1) (K.row 2) := by
  rw [isAdmissibleLabelPair_iff, extendsAdmissiblePair_iff, mem_labelCandSubspace_iff,
    mem_labelCandSubspace_iff, mem_labelCandSubspace_iff]
  simp only [dotProduct_eq_zero_iff_even_mul, dotProduct_eq_one_iff_odd_mul, mul_one]
  constructor
  · intro h
    refine ⟨⟨⟨h.k1 0, h.ks1 0, fun l l' hne ↦ h.ks3 0 hne⟩,
      ⟨h.k1 1, h.ks1 1, fun l l' hne ↦ h.ks3 1 hne⟩,
      h.k2 (by decide), fun l ↦ h.ks2 (by decide) l⟩,
      ⟨h.k1 2, h.ks1 2, fun l l' hne ↦ h.ks3 2 hne⟩,
      by rw [mul_comm]; exact h.k2 (by decide),
      by rw [mul_comm]; exact h.k2 (by decide),
      fun l ↦ ?_, fun l ↦ ?_, ?_⟩
    · rw [show K.row 2 * (S.row l * K.row 0) = K.row 0 * K.row 2 * S.row l by ring]
      exact h.ks2 (i := 0) (i' := 2) (by decide) l
    · rw [show K.row 2 * (S.row l * K.row 1) = K.row 1 * K.row 2 * S.row l by ring]
      exact h.ks2 (i := 1) (i' := 2) (by decide) l
    · rw [show K.row 2 * (K.row 0 * K.row 1) = K.row 0 * K.row 1 * K.row 2 by ring]
      exact h.k3
  · rintro ⟨⟨⟨hk1_0, hks1_0, hks3_0⟩, ⟨hk1_1, hks1_1, hks3_1⟩, hk2_01, hks2_01⟩,
      ⟨hk1_2, hks1_2, hks3_2⟩, hk2_20, hk2_21, hks2_20, hks2_21, hk3⟩
    rw [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> assumption, ?_,
      by rwa [show K.row 0 * K.row 1 * K.row 2 = K.row 2 * (K.row 0 * K.row 1) by ring]⟩,
      ⟨fun i l ↦ by fin_cases i <;> [exact hks1_0 l; exact hks1_1 l; exact hks1_2 l], ?_,
       fun i l l' hne ↦ by
        fin_cases i <;> [exact hks3_0 l l' hne; exact hks3_1 l l' hne; exact hks3_2 l l' hne]⟩,
      hS⟩
    · intro i i' hne; fin_cases i <;> fin_cases i'
      all_goals try contradiction
      · exact hk2_01
      · rwa [mul_comm]
      · rwa [mul_comm] at hk2_01
      · rwa [mul_comm]
      · exact hk2_20
      · exact hk2_21
    · intro i i' l hne; fin_cases i <;> fin_cases i'
      all_goals try contradiction
      · exact hks2_01 l
      · convert hks2_20 l using 2; change K.row 0 * K.row 2 * S.row l = _; ring
      · convert hks2_01 l using 2; change K.row 1 * K.row 0 * S.row l = _; ring
      · convert hks2_21 l using 2; change K.row 1 * K.row 2 * S.row l = _; ring
      · convert hks2_20 l using 2; change K.row 2 * K.row 0 * S.row l = _; ring
      · convert hks2_21 l using 2; change K.row 2 * K.row 1 * S.row l = _; ring

/-- **Algorithm 1 soundness and completeness** (`\label{alg:exp-search}`): on a support `S`
satisfying `SatisfiesCHS S`, `SatisfiesCH K S` holds iff `K.row 0 ≠ 0`, `K.row 1 ≠ 0`,
`IsAdmissibleLabelPair S (K.row 0) (K.row 1)`, and `ExtendsAdmissiblePair S (K.row 0) (K.row 1)
(K.row 2)`. -/
theorem satisfiesCH_iff_admissiblePair_ne_zero_and_extends {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} (hS : SatisfiesCHS S) (K : Matrix (Fin 3) ι (ZMod 2)) :
    SatisfiesCH K S ↔
      K.row 0 ≠ 0 ∧ K.row 1 ≠ 0 ∧
        IsAdmissibleLabelPair S (K.row 0) (K.row 1) ∧
        ExtendsAdmissiblePair S (K.row 0) (K.row 1) (K.row 2) := by
  rw [satisfiesCH_iff_admissiblePair_and_extends hS]
  refine ⟨fun ⟨hadm, hext⟩ ↦ ⟨?_, ?_, hadm, hext⟩, fun ⟨_, _, hadm, hext⟩ ↦ ⟨hadm, hext⟩⟩
  · intro h0; have hk3 := hext.2.2.2.2.2; simp [h0] at hk3
  · intro h1; have hk3 := hext.2.2.2.2.2; simp [h1] at hk3

/-- Support-existence form of **Algorithm 1** (`\label{alg:exp-search}`): a support `S` satisfying
**S1–S3** carries a CH logical matrix `K` if and only if some nonzero pair `(κ₁, κ₂)` in
`labelCandSubspace S` is admissible and admits an extending `κ₃`. -/
theorem exists_satisfiesCH_iff_exists_admissiblePair {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} (hS : SatisfiesCHS S) :
    (∃ K : Matrix (Fin 3) ι (ZMod 2), SatisfiesCH K S) ↔
      ∃ κ₁ ∈ labelCandSubspace S, κ₁ ≠ 0 ∧
        ∃ κ₂ ∈ labelCandSubspace S, κ₂ ≠ 0 ∧
          IsAdmissibleLabelPair S κ₁ κ₂ ∧ ∃ κ₃, ExtendsAdmissiblePair S κ₁ κ₂ κ₃ := by
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨h0, h1, hadm, hext⟩ :=
      (satisfiesCH_iff_admissiblePair_ne_zero_and_extends hS K).mp hK
    exact ⟨K.row 0, hadm.1, h0, K.row 1, hadm.2.1, h1, hadm, K.row 2, hext⟩
  · rintro ⟨κ₁, _, h0, κ₂, _, h1, hadm, κ₃, hext⟩
    let K : Matrix (Fin 3) ι (ZMod 2) := Matrix.of ![κ₁, κ₂, κ₃]
    have hr0 : K.row 0 = κ₁ := rfl
    have hr1 : K.row 1 = κ₂ := rfl
    have hr2 : K.row 2 = κ₃ := rfl
    refine ⟨K, (satisfiesCH_iff_admissiblePair_ne_zero_and_extends hS K).mpr ?_⟩
    rw [hr0, hr1, hr2]; exact ⟨h0, h1, hadm, hext⟩

/-- **Equation (B.5)** (`\label{eq:exp-third-label-coefficients}`): expanding a candidate third row
`κ₃ = ∑ a, t a • b a` in a basis `b` of `labelCandSubspace S` reduces `ExtendsAdmissiblePair` to an
explicit `𝔽₂`-linear system in the basis coefficients `t`. -/
theorem extendsAdmissiblePair_basis_sum_iff {s : ℕ} {ι α : Type*} [Fintype ι] [Fintype α]
    {S : Matrix (Fin s) ι (ZMod 2)} (b : Module.Basis α (ZMod 2) (labelCandSubspace S))
    (κ₁ κ₂ : ι → ZMod 2) (t : α → ZMod 2) :
    ExtendsAdmissiblePair S κ₁ κ₂ (∑ a : α, t a • (b a : ι → ZMod 2)) ↔
      (∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ κ₁) = 0) ∧
        (∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ κ₂) = 0) ∧
        (∀ l : Fin s, ∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ (S.row l * κ₁)) = 0) ∧
        (∀ l : Fin s, ∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ (S.row l * κ₂)) = 0) ∧
        (∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ (κ₁ * κ₂)) = 1) := by
  have hmem : (∑ a : α, t a • (b a : ι → ZMod 2)) ∈ labelCandSubspace S :=
    (labelCandSubspace S).sum_mem fun a _ ↦ (labelCandSubspace S).smul_mem (t a) (b a).2
  have hdot : ∀ w : ι → ZMod 2,
      (∑ a : α, t a • (b a : ι → ZMod 2)) ⬝ᵥ w = ∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ w) :=
    fun w ↦ (sum_dotProduct _ _ w).trans
      (Finset.sum_congr rfl fun a _ ↦ smul_dotProduct (t a) (b a : ι → ZMod 2) w)
  rw [extendsAdmissiblePair_iff, and_iff_right hmem]
  simp only [hdot]

/-- Existence of an extending third label `κ₃` is equivalent to solvability of the basis-coefficient
linear system `\label{eq:exp-third-label-coefficients}`. -/
theorem exists_extendsAdmissiblePair_iff_basis_system {s : ℕ} {ι α : Type*} [Fintype ι] [Fintype α]
    {S : Matrix (Fin s) ι (ZMod 2)} (b : Module.Basis α (ZMod 2) (labelCandSubspace S))
    (κ₁ κ₂ : ι → ZMod 2) :
    (∃ κ₃ : ι → ZMod 2, ExtendsAdmissiblePair S κ₁ κ₂ κ₃) ↔
      ∃ t : α → ZMod 2,
        (∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ κ₁) = 0) ∧
          (∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ κ₂) = 0) ∧
          (∀ l : Fin s, ∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ (S.row l * κ₁)) = 0) ∧
          (∀ l : Fin s, ∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ (S.row l * κ₂)) = 0) ∧
          (∑ a : α, t a * ((b a : ι → ZMod 2) ⬝ᵥ (κ₁ * κ₂)) = 1) := by
  constructor
  · rintro ⟨κ₃, hκ₃⟩
    let t : α → ZMod 2 := b.repr ⟨κ₃, hκ₃.1⟩
    have hsum : (∑ a : α, t a • (b a : ι → ZMod 2)) = κ₃ := by
      have hsub := congrArg (labelCandSubspace S).subtype (b.sum_repr ⟨κ₃, hκ₃.1⟩)
      rw [map_sum] at hsub
      exact (Finset.sum_congr rfl fun a _ ↦ (map_smul (labelCandSubspace S).subtype (t a)
        (b a)).symm).trans hsub
    exact ⟨t, (extendsAdmissiblePair_basis_sum_iff b κ₁ κ₂ t).mp (hsum.symm ▸ hκ₃)⟩
  · rintro ⟨t, ht⟩
    exact ⟨∑ a : α, t a • (b a : ι → ZMod 2),
      (extendsAdmissiblePair_basis_sum_iff b κ₁ κ₂ t).mpr ht⟩

/-- Affine-coset structure of solutions to `\label{eq:exp-floor-third-label}`: given a particular
extending label `κ₃₀`, a vector `κ₃` extends `(κ₁, κ₂)` iff `κ₃ - κ₃₀` lies in `labelCandSubspace S`
and satisfies the homogeneous orthogonality system. -/
theorem extendsAdmissiblePair_iff_sub_homogeneous {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} {κ₁ κ₂ κ₃₀ : ι → ZMod 2}
    (h₀ : ExtendsAdmissiblePair S κ₁ κ₂ κ₃₀) (κ₃ : ι → ZMod 2) :
    ExtendsAdmissiblePair S κ₁ κ₂ κ₃ ↔
      κ₃ - κ₃₀ ∈ labelCandSubspace S ∧
        (κ₃ - κ₃₀) ⬝ᵥ κ₁ = 0 ∧
        (κ₃ - κ₃₀) ⬝ᵥ κ₂ = 0 ∧
        (∀ l : Fin s, (κ₃ - κ₃₀) ⬝ᵥ (S.row l * κ₁) = 0) ∧
        (∀ l : Fin s, (κ₃ - κ₃₀) ⬝ᵥ (S.row l * κ₂) = 0) ∧
        (κ₃ - κ₃₀) ⬝ᵥ (κ₁ * κ₂) = 0 := by
  obtain ⟨h₀_mem, h₀_1, h₀_2, h₀_s1, h₀_s2, h₀_12⟩ := h₀
  rw [extendsAdmissiblePair_iff]
  constructor
  · rintro ⟨h_mem, h_1, h_2, h_s1, h_s2, h_12⟩
    refine ⟨(labelCandSubspace S).sub_mem h_mem h₀_mem,
      by rw [sub_dotProduct, h_1, h₀_1, sub_self],
      by rw [sub_dotProduct, h_2, h₀_2, sub_self],
      fun l ↦ by rw [sub_dotProduct, h_s1 l, h₀_s1 l, sub_self],
      fun l ↦ by rw [sub_dotProduct, h_s2 l, h₀_s2 l, sub_self],
      by rw [sub_dotProduct, h_12, h₀_12, sub_self]⟩
  · rintro ⟨h_mem, h_1, h_2, h_s1, h_s2, h_12⟩
    have hκ₃ : κ₃ = (κ₃ - κ₃₀) + κ₃₀ := (sub_add_cancel κ₃ κ₃₀).symm
    refine ⟨hκ₃ ▸ (labelCandSubspace S).add_mem h_mem h₀_mem,
      by rw [sub_dotProduct, h₀_1, sub_zero] at h_1; exact h_1,
      by rw [sub_dotProduct, h₀_2, sub_zero] at h_2; exact h_2,
      fun l ↦ by have hl := h_s1 l; rw [sub_dotProduct, h₀_s1 l, sub_zero] at hl; exact hl,
      fun l ↦ by have hl := h_s2 l; rw [sub_dotProduct, h₀_s2 l, sub_zero] at hl; exact hl,
      by rw [sub_dotProduct, h₀_12, sub_eq_zero] at h_12; exact h_12⟩

end Papers.arxiv_2610_09341
