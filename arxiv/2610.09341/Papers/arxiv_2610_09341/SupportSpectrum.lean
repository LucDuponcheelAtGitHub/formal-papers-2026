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
# Admissible Block Lengths, Affine Support Equivalence, and Affine-Flat Obstructions

Formalizes Section 4.1 (`\label{sec:exp-spectrum}`) and Appendix D.2
(`\label{app:exp-lengths-flat}`) of Lu and Brown (`arXiv:2610.09341v2`):

1. **Reed–Muller support spectrum and admissible block lengths** (`\label{thm:exp-spectrum}`,
   `\label{eq:exp-puncture}`, `\label{eq:exp-affine-constant}`, `\label{app:exp-support-lengths}`):
   even Hamming weight of every codeword in `RM(s - 4, s)`, equivalence of **S1–S3**
   (`SatisfiesCHS`) with `χ_S ∈ RM(s - 4, s) ∪ (δ₀ + RM(s - 4, s))` (**Theorem 4.1**, part 1),
   projective specialization `χ_S = c + c(0) δ₀` with block length `n = |c| - c(0)` and rank
   criterion `rank S = s ↔ span {β ≠ 0 | c(β) = 1} = 𝔽₂^s` (**Theorem 4.1**, part 2), and converse
   realization via `syndromeMatrix`.
2. **Affine support equivalence and origin-choice reduction** (`\label{app:exp-affine-equivalence}`,
   `\label{lem:exp-affine-support}`, `\label{eq:exp-floor-origin}`, `\label{cor:exp-one-support}`):
   syndrome action `aglTransformSyndrome` of `AGL(s, 2)`, invariance of `SatisfiesCH` under
   invertible linear row changes and under arbitrary invertible affine changes on even-length
   supports (**Lemma D.2**), origin-choice punctured supports `translatedSupport c a`, and single
   non-supported origin exclusion of all origin choices (**Corollary D.3**).
3. **Affine-flat obstructions and flat span bounds** (`\label{lem:exp-flatobstruction}`,
   `\label{app:exp-flat-supports}`, `\label{case:exp-hyperplane-origin}`): `IsAffineFlatOfDim`,
   Boolean Reed–Muller product degree bound, quadratic restriction on an `m`-dimensional flat,
   impossibility of `SatisfiesCH` on any affine flat of dimension `m ≤ 4` or flat minus the origin
   (**Lemma 4.2**), uniform exclusion of projective supports of block length `n ∈ {15, 16}`, and
   rank bounds `rank S ≤ m + 1` (and `≤ m` when `0 ∈ F`) for supports inside an `m`-flat.

## Main declarations

* `Papers.«arxiv-2610.09341».even_hammingNorm_of_mem_reedMullerCode_sub_four`,
  `Papers.«arxiv-2610.09341».satisfiesCHS_iff_colIndicator_mem_or_add_originIndicator`,
  `Papers.«arxiv-2610.09341».satisfiesCHS_projective_iff`,
  `Papers.«arxiv-2610.09341».syndromeMatrix`,
  `Papers.«arxiv-2610.09341».syndromeMatrix_puncturedSupport_properties`.
* `Papers.«arxiv-2610.09341».aglTransformSyndrome`,
  `Papers.«arxiv-2610.09341».satisfiesCH_aglTransformSyndrome_iff_of_even`,
  `Papers.«arxiv-2610.09341».satisfiesCH_aglTransformSyndrome_iff_of_mem_reedMullerCode`,
  `Papers.«arxiv-2610.09341».translatedSupport`,
  `Papers.«arxiv-2610.09341».not_exists_satisfiesCH_translatedSupport`,
  `Papers.«arxiv-2610.09341».not_satisfiesCH_of_range_col_eq_translatedSupport`.
* `Papers.«arxiv-2610.09341».IsAffineFlatOfDim`,
  `Papers.«arxiv-2610.09341».mul_mem_reedMullerCode`,
  `Papers.«arxiv-2610.09341».not_satisfiesCH_of_affineFlat_le_four`,
  `Papers.«arxiv-2610.09341».not_satisfiesCH_of_affineFlat_sdiff_zero_le_four`,
  `Papers.«arxiv-2610.09341».not_satisfiesCH_of_projective_card_fifteen_or_sixteen`,
  `Papers.«arxiv-2610.09341».finrank_generatedBy_le_of_range_col_subset_affineFlat`,
  `Papers.«arxiv-2610.09341».finrank_generatedBy_le_of_zero_mem_affineFlat`.

## Source correspondence

* `arXiv:2610.09341v2`:
  * Section 4.1 (`sections/expedited_minimality.tex`, `\label{sec:exp-spectrum}`):
    `\label{thm:exp-spectrum}`, `\label{tab:exp-spectrum}`, `\label{lem:exp-flatobstruction}`.
  * Appendix D.2 (`sections/expedited_appendix_artifacts.tex`, `\label{app:exp-lengths-flat}`):
    `\label{app:exp-support-lengths}`, `\label{eq:exp-puncture}`,
    `\label{app:exp-affine-equivalence}`, `\label{lem:exp-affine-support}`,
    `\label{eq:exp-affine-constant}`, `\label{eq:exp-floor-origin}`, `\label{cor:exp-one-support}`,
    `\label{app:exp-flat-supports}`, `\label{eq:exp-flat-restriction}`,
    `\label{eq:exp-flat-label-degree}`, `\label{eq:exp-flat-product-degree}`,
    `\label{eq:exp-flat-product-even}`, `\label{eq:exp-flat-k3-contradiction}`,
    `\label{case:exp-hyperplane-origin}`.
-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. Reed–Muller support spectrum and Theorem 4.1 (`\label{thm:exp-spectrum}`) -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_add_self {α : Type*} (v : α → ZMod 2) : v + v = 0 := by
  ext x; exact (by decide : ∀ b : ZMod 2, b + b = 0) (v x)

private lemma zmod2_sub_eq_add {α : Type*} (u v : α → ZMod 2) : u - v = u + v := by
  ext x; exact (by decide : ∀ a b : ZMod 2, a - b = a + b) (u x) (v x)

private lemma zmod2_neg_eq_self {α : Type*} (v : α → ZMod 2) : -v = v := by
  ext x; exact (by decide : ∀ b : ZMod 2, -b = b) (v x)

private lemma zmod2_mul_self {α : Type*} (v : α → ZMod 2) : v * v = v := by
  ext x; exact (by decide : ∀ b : ZMod 2, b * b = b) (v x)

private lemma apply_eq_one_of_mem_support {α : Type*} {c : α → ZMod 2} {x : α}
    (hx : x ∈ Function.support c) : c x = 1 := by
  rcases zmod2_eq_zero_or_one (c x) with h | h
  · exact False.elim (hx h)
  · exact h

private lemma even_hammingNorm_iff_cast_zero {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    Even (hammingNorm v) ↔ (hammingNorm v : ZMod 2) = 0 :=
  ZMod.natCast_eq_zero_iff_even.symm

private lemma monomialFun_eq_subsetMonomial {m : ℕ} {e : Fin m → ℕ} (he : ∀ j : Fin m, e j < 2) :
    TauCeti.monomialFun (ZMod 2) e = subsetMonomial (Finset.univ.filter fun j ↦ e j = 1) := by
  ext v
  rw [TauCeti.monomialFun_apply, subsetMonomial_apply,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ e j = 1)]
  have h1 : ∏ j ∈ Finset.univ.filter (fun j ↦ e j = 1), v j ^ e j =
      ∏ j ∈ Finset.univ.filter (fun j ↦ e j = 1), v j :=
    Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, pow_one]
  have h0 : ∏ j ∈ Finset.univ.filter (fun j ↦ ¬e j = 1), v j ^ e j = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      have hlt := he j; have hne := (Finset.mem_filter.mp hj).2
      rw [show e j = 0 by omega, pow_zero]
  rw [h1, h0, mul_one]

private lemma subsetMonomial_mem_reedMullerCode {m r : ℕ} {T : Finset (Fin m)} (hT : T.card ≤ r) :
    subsetMonomial T ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m := by
  let e : Fin m → ℕ := fun j ↦ if j ∈ T then 1 else 0
  have he_sum : ∑ j : Fin m, e j ≤ r := by
    have hsum : ∑ j : Fin m, e j = T.card := by simp [e]
    omega
  have hmon : TauCeti.monomialFun (ZMod 2) e = subsetMonomial T := by
    rw [monomialFun_eq_subsetMonomial fun j ↦ by simp only [e]; split_ifs <;> omega]
    congr 1; ext j; simp [e]
  exact hmon ▸ TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) he_sum

private lemma euclideanDual_reedMullerCode_zmod_two (r : ℤ) (s : ℕ) :
    Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) r s) =
      TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 1 - r) s := by
  rw [TauCeti.euclideanDual_reedMullerCode, ZMod.card 2]; congr 1; omega

private lemma mem_reedMullerCode_iff_forall_subsetMonomial_ortho {s r : ℕ}
    {w : (Fin s → ZMod 2) → ZMod 2} :
    w ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 1 - (r : ℤ)) s ↔
      ∀ T : Finset (Fin s), T.card ≤ r → w ⬝ᵥ subsetMonomial T = 0 := by
  rw [← euclideanDual_reedMullerCode_zmod_two (r : ℤ) s, TauCeti.reedMullerCode_def, ZMod.card 2,
    Submodule.mem_euclideanDual_span]
  constructor
  · intro h T hT
    let e : Fin s → ℕ := fun l ↦ if l ∈ T then 1 else 0
    have he_lt : ∀ l, e l < 2 := fun l ↦ by simp only [e]; split_ifs <;> omega
    have he_sum : (∑ l : Fin s, (e l : ℤ)) ≤ (r : ℤ) := by
      rw [← Nat.cast_sum]
      have hsum : ∑ l : Fin s, e l = T.card := by simp [e]
      omega
    have he_mem : e ∈ TauCeti.reducedExponentsLE 2 (r : ℤ) s :=
      TauCeti.mem_reducedExponentsLE_iff.mpr ⟨he_lt, he_sum⟩
    have hmon : TauCeti.monomialFun (ZMod 2) e = subsetMonomial T := by
      rw [monomialFun_eq_subsetMonomial he_lt]; congr 1; ext l; simp [e]
    rw [← hmon, dotProduct_comm]
    exact h ⟨e, he_mem, rfl⟩
  · rintro h _ ⟨e, he, rfl⟩
    obtain ⟨he_lt, he_sum⟩ := TauCeti.mem_reducedExponentsLE_iff.mp he
    rw [monomialFun_eq_subsetMonomial he_lt, dotProduct_comm]
    refine h _ ?_
    have hsum : (∑ l : Fin s, (e l : ℤ)) = ((Finset.univ.filter fun l ↦ e l = 1).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hlt := he_lt l
      rcases (by omega : e l = 0 ∨ e l = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    omega

/-- Every Boolean function `f ∈ RM(m - 1, m)` has vanishing top-degree coefficient and therefore
even Hamming weight (`\label{eq:exp-topcoeff-parity}`). -/
theorem even_hammingNorm_of_mem_reedMullerCode_sub_one {m : ℕ}
    {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ TauCeti.reedMullerCode (ZMod 2) ((m : ℤ) - 1) m) :
    Even (hammingNorm f) := by
  have hf' : f ∈ TauCeti.reedMullerCode (ZMod 2) ((m : ℤ) - 1 - (0 : ℕ)) m := by simpa using hf
  have h0 := (mem_reedMullerCode_iff_forall_subsetMonomial_ortho.mp hf') ∅ (by simp)
  rw [show subsetMonomial (∅ : Finset (Fin m)) = 1 by ext x; simp,
    TauCeti.dotProduct_one_eq_hammingNorm] at h0
  exact (even_hammingNorm_iff_cast_zero f).mpr h0

/-- **Equation `\label{eq:exp-affine-constant}`**: every codeword `c ∈ RM(s - 4, s)` has even
Hamming weight `|c| ≡ 0 (mod 2)`. -/
theorem even_hammingNorm_of_mem_reedMullerCode_sub_four {s : ℕ}
    {c : (Fin s → ZMod 2) → ZMod 2}
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s) :
    Even (hammingNorm c) :=
  even_hammingNorm_of_mem_reedMullerCode_sub_one
    (TauCeti.reedMullerCode_mono (ZMod 2) (by omega) s hc)

/-- The origin indicator `δ₀` never lies in `RM(s - 4, s)` (`\label{app:exp-support-lengths}`). -/
theorem originIndicator_notMem_reedMullerCode_sub_four (s : ℕ) :
    originIndicator s ∉ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s := fun hmem ↦
  originIndicator_notMem_reedMullerCode_pred_int s
    (TauCeti.reedMullerCode_mono (ZMod 2) (by omega) s hmem)

private lemma dotProduct_colIndicator_subsetMonomial_eq {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} (hinj : Function.Injective S.col) (T : Finset (Fin s)) :
    colIndicator S ⬝ᵥ subsetMonomial T = (hammingNorm (∏ l ∈ T, S.row l) : ZMod 2) := by
  classical
  have hterm : ∀ v : Fin s → ZMod 2, colIndicator S v * subsetMonomial T v =
      if v ∈ Finset.univ.image S.col then subsetMonomial T v else 0 := fun v ↦ by
    by_cases hv : v ∈ Set.range S.col
    · simp [colIndicator_eq_one_iff.mpr hv, show v ∈ Finset.univ.image S.col by simpa using hv]
    · simp [colIndicator_eq_zero_iff.mpr hv, show v ∉ Finset.univ.image S.col by simpa using hv]
  have hsum : colIndicator S ⬝ᵥ subsetMonomial T = ∑ j : ι, subsetMonomial T (S.col j) := by
    simp only [dotProduct, hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact Finset.sum_image fun _ _ _ _ h ↦ hinj h
  rw [hsum, ← TauCeti.dotProduct_one_eq_hammingNorm]
  simp [dotProduct, subsetMonomial_apply, Finset.prod_apply, Matrix.row_apply, Matrix.col_apply]

/-- Monomial inner-product characterization of **S1–S3** (`\label{app:exp-support-lengths}`): when
`S` has distinct columns, `SatisfiesCHS S` holds iff `⟨χ_S, m_T⟩ = 0` for all `T` with
`1 ≤ |T| ≤ 3`. -/
theorem satisfiesCHS_iff_colIndicator_dotProduct {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} (hinj : Function.Injective S.col) :
    SatisfiesCHS S ↔
      ∀ T : Finset (Fin s), T.Nonempty → T.card ≤ 3 → colIndicator S ⬝ᵥ subsetMonomial T = 0 := by
  rw [satisfiesCHS_iff]; simp only [even_hammingNorm_iff_cast_zero]
  constructor
  · rintro ⟨hs1, hs2, hs3⟩ T hne hle
    rw [dotProduct_colIndicator_subsetMonomial_eq hinj]
    have hpos : 1 ≤ T.card := hne.card_pos
    rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ T.card = 3) with h1 | h2 | h3
    · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1; simpa using hs1 l
    · obtain ⟨l, l', hll', rfl⟩ := Finset.card_eq_two.mp h2
      rw [Finset.prod_pair hll']; exact hs2 l l' hll'
    · obtain ⟨l, l', l'', h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
      rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, ← mul_assoc]
      exact hs3 l l' l'' h12 h13 h23
  · intro h
    refine ⟨fun l ↦ ?_, fun l l' hne ↦ ?_, fun l l' l'' h12 h13 h23 ↦ ?_⟩
    · simpa [dotProduct_colIndicator_subsetMonomial_eq hinj] using h {l} (by simp) (by simp)
    · have hp := h {l, l'} (by simp) (by grind)
      rwa [dotProduct_colIndicator_subsetMonomial_eq hinj, Finset.prod_pair hne] at hp
    · have hp := h {l, l', l''} (by simp) (by grind)
      rwa [dotProduct_colIndicator_subsetMonomial_eq hinj,
        Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, ← mul_assoc] at hp

/-- **Theorem 4.1, Part 1** (`\label{thm:exp-spectrum}`): for a stabilizer matrix `S` with distinct
columns, **S1–S3** hold if and only if `χ_S = c` or `χ_S = c + δ₀` for some `c ∈ RM(s - 4, s)`. -/
theorem satisfiesCHS_iff_colIndicator_mem_or_add_originIndicator {s : ℕ}
    {ι : Type*} [Fintype ι] {S : Matrix (Fin s) ι (ZMod 2)} (hinj : Function.Injective S.col) :
    SatisfiesCHS S ↔
      ∃ c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s,
        colIndicator S = c ∨ colIndicator S = c + originIndicator s := by
  rw [satisfiesCHS_iff_colIndicator_dotProduct hinj]
  have hsub4 : (s : ℤ) - 4 = (s : ℤ) - 1 - (3 : ℕ) := by omega
  constructor
  · intro hortho
    let ε : ZMod 2 := colIndicator S ⬝ᵥ (1 : (Fin s → ZMod 2) → ZMod 2)
    let c : (Fin s → ZMod 2) → ZMod 2 := colIndicator S - ε • originIndicator s
    have hc_mem : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s := by
      rw [hsub4, mem_reedMullerCode_iff_forall_subsetMonomial_ortho]
      intro T hT
      simp only [c, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      by_cases hT0 : T = ∅
      · subst hT0
        rw [show subsetMonomial (∅ : Finset (Fin s)) = 1 by ext x; simp,
          dotProduct_originIndicator_one, mul_one, sub_self]
      · rw [dotProduct_originIndicator_subsetMonomial (Finset.nonempty_iff_ne_empty.mpr hT0),
          mul_zero, sub_zero]
        exact hortho T (Finset.nonempty_iff_ne_empty.mpr hT0) hT
    refine ⟨c, hc_mem, ?_⟩
    rcases zmod2_eq_zero_or_one ε with hε0 | hε1
    · left; simp [c, hε0]
    · right; simp only [c, hε1, one_smul, zmod2_sub_eq_add]
      rw [add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨c, hc, hcol | hcol⟩ T hne hle <;>
      rw [hsub4, mem_reedMullerCode_iff_forall_subsetMonomial_ortho] at hc
    · rw [hcol]; exact hc T hle
    · rw [hcol, add_dotProduct, hc T hle, dotProduct_originIndicator_subsetMonomial hne, add_zero]

/-- Row-rank equals column-span dimension over any field `F` (`rank S = dim span(range S.col)`). -/
theorem finrank_generatedBy_eq_finrank_span_range_col {F : Type*} [Field F] {s : ℕ} {ι : Type*}
    (M : Matrix (Fin s) ι F) :
    Module.finrank F M.generatedBy = Module.finrank F (Submodule.span F (Set.range M.col)) := by
  have hker : LinearMap.ker M.vecMulLinear =
      (Submodule.span F (Set.range M.col)).euclideanDual := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_euclideanDual_span]
    refine ⟨fun hv x hx ↦ ?_, fun hv ↦ funext fun j ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := hx
      rw [dotProduct_comm]
      exact congrFun hv j
    · have hj : M.col j ⬝ᵥ v = 0 := hv ⟨j, rfl⟩
      rw [dotProduct_comm] at hj
      exact hj
  have hrn := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  rw [← Matrix.generatedBy_def, hker, Module.finrank_fintype_fun_eq_card] at hrn
  have hdual := Submodule.finrank_add_finrank_euclideanDual (Submodule.span F (Set.range M.col))
  omega

/-- Full row rank `finrank M.generatedBy = s` holds iff the columns of `M` span `Fin s → F`. -/
theorem finrank_generatedBy_eq_iff_span_range_col_eq_top {F : Type*} [Field F] {s : ℕ} {ι : Type*}
    (M : Matrix (Fin s) ι F) :
    Module.finrank F M.generatedBy = s ↔ Submodule.span F (Set.range M.col) = ⊤ := by
  rw [finrank_generatedBy_eq_finrank_span_range_col]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun]),
    fun h ↦ by rw [h, finrank_top, Module.finrank_fin_fun]⟩

/-- When `χ_S = c + c(0) δ₀`, the column set of `S` is `{β ≠ 0 | c(β) = 1}`
(`\label{app:exp-support-lengths}`). -/
theorem range_col_eq_of_colIndicator_eq_add_originIndicator {s : ℕ} {ι : Type*}
    {S : Matrix (Fin s) ι (ZMod 2)} {c : (Fin s → ZMod 2) → ZMod 2}
    (hcol : colIndicator S = c + c 0 • originIndicator s) :
    Set.range S.col = {β : Fin s → ZMod 2 | β ≠ 0 ∧ c β = 1} := by
  ext β
  rw [← colIndicator_eq_one_iff, hcol, Set.mem_ofPred_eq]
  by_cases hβ : β = 0
  · subst hβ
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, originIndicator_zero, mul_one]
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
    · simp [h0]
    · simp [h1, show (1 : ZMod 2) + 1 = 0 by decide]
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, originIndicator_of_ne_zero hβ, mul_zero,
      add_zero]
    exact ⟨fun h ↦ ⟨hβ, h⟩, fun h ↦ h.2⟩

/-- **Equation `\label{eq:exp-puncture}`**: when `S` has distinct columns and
`χ_S = c + c(0) δ₀`, the block length is `|ι| = |c| - (if c 0 = 0 then 0 else 1)`. -/
theorem card_eq_hammingNorm_sub_ite_of_colIndicator_eq {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} {c : (Fin s → ZMod 2) → ZMod 2}
    (hinj : Function.Injective S.col) (hcol : colIndicator S = c + c 0 • originIndicator s) :
    Fintype.card ι = hammingNorm c - (if c 0 = 0 then 0 else 1) := by
  rw [← hammingNorm_colIndicator hinj, hcol]
  rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc1
  · simp [hc0]
  · simp only [hc1, one_ne_zero, ↓reduceIte, one_smul, hammingNorm]
    have hmem : (0 : Fin s → ZMod 2) ∈ Finset.univ.filter (fun β ↦ c β ≠ 0) := by simp [hc1]
    have herase : Finset.univ.filter (fun β ↦ (c + originIndicator s) β ≠ 0) =
        (Finset.univ.filter fun β ↦ c β ≠ 0).erase 0 := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Pi.add_apply]
      by_cases hβ : β = 0
      · subst hβ
        rw [hc1, originIndicator_zero]
        exact ⟨fun h ↦ False.elim (h (by decide)), fun h ↦ False.elim (h.1 rfl)⟩
      · rw [originIndicator_of_ne_zero hβ, add_zero]
        exact ⟨fun h ↦ ⟨hβ, h⟩, fun h ↦ h.2⟩
    rw [herase, Finset.card_erase_of_mem hmem]

/-- Full-row-rank criterion for `χ_S = c + c(0) δ₀` (`\label{thm:exp-spectrum}`):
`finrank S.generatedBy = s ↔ span {β ≠ 0 | c(β) = 1} = ⊤`. -/
theorem finrank_generatedBy_eq_iff_span_puncturedSupport_eq_top {s : ℕ} {ι : Type*}
    {S : Matrix (Fin s) ι (ZMod 2)} {c : (Fin s → ZMod 2) → ZMod 2}
    (hcol : colIndicator S = c + c 0 • originIndicator s) :
    Module.finrank (ZMod 2) S.generatedBy = s ↔
      Submodule.span (ZMod 2) {β : Fin s → ZMod 2 | β ≠ 0 ∧ c β = 1} = ⊤ := by
  rw [finrank_generatedBy_eq_iff_span_range_col_eq_top,
    range_col_eq_of_colIndicator_eq_add_originIndicator hcol]

/-- **Theorem 4.1, Part 2** (`\label{thm:exp-spectrum}`, `\label{eq:exp-puncture}`): on a
projective support (`Function.Injective S.col` and `∀ j, S.col j ≠ 0`), **S1–S3** hold iff
`χ_S = c + c(0) δ₀` for some `c ∈ RM(s - 4, s)`. -/
theorem satisfiesCHS_projective_iff {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} (hinj : Function.Injective S.col)
    (hne : ∀ j : ι, S.col j ≠ 0) :
    SatisfiesCHS S ↔
      ∃ c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s,
        colIndicator S = c + c 0 • originIndicator s := by
  rw [satisfiesCHS_iff_colIndicator_mem_or_add_originIndicator hinj]
  have hz0 : colIndicator S 0 = 0 := colIndicator_zero_of_forall_col_ne_zero hne
  constructor
  · rintro ⟨c, hc, hcol | hcol⟩
    · have hc0 : c 0 = 0 := by rw [← hcol, hz0]
      exact ⟨c, hc, by simp [hcol, hc0]⟩
    · have hc0 : c 0 = 1 := by
        have h0 := congr_fun hcol 0
        rw [hz0, Pi.add_apply, originIndicator_zero] at h0
        rcases zmod2_eq_zero_or_one (c 0) with h | h
        · rw [h, zero_add] at h0; exact False.elim (zero_ne_one h0)
        · exact h
      exact ⟨c, hc, by simp [hcol, hc0]⟩
  · rintro ⟨c, hc, hcol⟩
    refine ⟨c, hc, ?_⟩
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
    · left; simpa [h0] using hcol
    · right; simpa [h1] using hcol

/-- Canonical `s × |P|` stabilizer syndrome matrix whose columns are the vectors `β ∈ P`
(`\label{thm:exp-spectrum}`, `\label{app:exp-affine-equivalence}`). -/
def syndromeMatrix {s : ℕ} (P : Set (Fin s → ZMod 2)) : Matrix (Fin s) P (ZMod 2) :=
  Matrix.of fun l β ↦ β.1 l

theorem syndromeMatrix_def {s : ℕ} (P : Set (Fin s → ZMod 2)) :
    syndromeMatrix P = Matrix.of fun l β ↦ β.1 l := by rfl

@[simp]
theorem syndromeMatrix_apply {s : ℕ} (P : Set (Fin s → ZMod 2)) (l : Fin s) (β : P) :
    syndromeMatrix P l β = β.1 l := by rfl

@[simp]
theorem col_syndromeMatrix {s : ℕ} (P : Set (Fin s → ZMod 2)) (β : P) :
    (syndromeMatrix P).col β = β.1 := by rfl

theorem injective_col_syndromeMatrix {s : ℕ} (P : Set (Fin s → ZMod 2)) :
    Function.Injective (syndromeMatrix P).col :=
  Subtype.val_injective

@[simp]
theorem range_col_syndromeMatrix {s : ℕ} (P : Set (Fin s → ZMod 2)) :
    Set.range (syndromeMatrix P).col = P :=
  Subtype.range_coe

@[simp]
theorem colIndicator_syndromeMatrix {s : ℕ} (P : Set (Fin s → ZMod 2)) :
    colIndicator (syndromeMatrix P) = TauCeti.flatIndicator (ZMod 2) P := by
  rw [colIndicator_def, range_col_syndromeMatrix]

theorem isProjective_syndromeMatrix_iff {s : ℕ} {P : Set (Fin s → ZMod 2)} :
    (syndromeMatrix P).generatedBy.IsProjective ↔ (0 : Fin s → ZMod 2) ∉ P := by
  rw [isProjective_generatedBy_iff]
  refine ⟨fun ⟨hnz, _⟩ h0 ↦ hnz ⟨0, h0⟩ rfl, fun h0 ↦ ⟨fun β hβ ↦ h0 ?_, Subtype.val_injective⟩⟩
  have hval : β.1 = 0 := hβ
  exact hval ▸ β.2

theorem finrank_syndromeMatrix_eq_finrank_span {s : ℕ} (P : Set (Fin s → ZMod 2)) :
    Module.finrank (ZMod 2) (syndromeMatrix P).generatedBy =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) P) := by
  rw [finrank_generatedBy_eq_finrank_span_range_col, range_col_syndromeMatrix]

private lemma colIndicator_syndromeMatrix_punctured {s : ℕ} (c : (Fin s → ZMod 2) → ZMod 2) :
    colIndicator (syndromeMatrix {β : Fin s → ZMod 2 | β ≠ 0 ∧ c β = 1}) =
      c + c 0 • originIndicator s := by
  rw [colIndicator_syndromeMatrix]
  ext β
  by_cases hβ : β = 0
  · subst hβ
    rw [TauCeti.flatIndicator_of_notMem (by simp), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      originIndicator_zero, mul_one]
    rcases zmod2_eq_zero_or_one (c 0) with h | h <;> (rw [h]; decide)
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, originIndicator_of_ne_zero hβ, mul_zero,
      add_zero]
    rcases zmod2_eq_zero_or_one (c β) with h | h
    · rw [h, TauCeti.flatIndicator_of_notMem (by simp [h])]
    · rw [h, TauCeti.flatIndicator_of_mem (by simp [hβ, h])]

/-- **Theorem 4.1 (Converse realization, `\label{thm:exp-spectrum}`)**: for every codeword
`c ∈ RM(s - 4, s)`, the punctured support `P = {β ≠ 0 | c(β) = 1}` yields a projective stabilizer
matrix `syndromeMatrix P` satisfying **S1–S3**, of length `|c| - (if c 0 = 0 then 0 else 1)`, with
row rank `s` iff `span P = ⊤`. -/
theorem syndromeMatrix_puncturedSupport_properties {s : ℕ}
    {c : (Fin s → ZMod 2) → ZMod 2}
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s) :
    let P : Set (Fin s → ZMod 2) := {β : Fin s → ZMod 2 | β ≠ 0 ∧ c β = 1}
    (syndromeMatrix P).generatedBy.IsProjective ∧
      SatisfiesCHS (syndromeMatrix P) ∧
      Fintype.card P = hammingNorm c - (if c 0 = 0 then 0 else 1) ∧
      (Module.finrank (ZMod 2) (syndromeMatrix P).generatedBy = s ↔
        Submodule.span (ZMod 2) P = ⊤) := by
  intro P
  have hproj : (syndromeMatrix P).generatedBy.IsProjective :=
    isProjective_syndromeMatrix_iff.mpr fun h ↦ h.1 rfl
  have hcol := colIndicator_syndromeMatrix_punctured c
  have hinj := injective_col_syndromeMatrix P
  have hne := (isProjective_generatedBy_iff.mp hproj).1
  exact ⟨hproj, (satisfiesCHS_projective_iff hinj hne).mpr ⟨c, hc, hcol⟩,
    card_eq_hammingNorm_sub_ite_of_colIndicator_eq hinj hcol,
    finrank_generatedBy_eq_iff_span_puncturedSupport_eq_top hcol⟩

/-! ### 2. Affine support equivalence and origin-choice reduction (Appendix D.2.2) -/

/-- Action of an invertible affine map `L ∈ AGL(s, 2)` on the columns of a stabilizer matrix `S`,
sending column `j` from `S.col j` to `aglActVec L (S.col j)` (`\label{lem:exp-affine-support}`). -/
def aglTransformSyndrome {s : ℕ} {ι : Type*}
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2))
    (S : Matrix (Fin s) ι (ZMod 2)) : Matrix (Fin s) ι (ZMod 2) :=
  Matrix.of fun l j ↦ TauCeti.aglActVec L (S.col j) l

theorem aglTransformSyndrome_def {s : ℕ} {ι : Type*}
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2)) :
    aglTransformSyndrome L S = Matrix.of fun l j ↦ TauCeti.aglActVec L (S.col j) l := by rfl

@[simp]
theorem aglTransformSyndrome_apply {s : ℕ} {ι : Type*}
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2))
    (l : Fin s) (j : ι) :
    aglTransformSyndrome L S l j = TauCeti.aglActVec L (S.col j) l := by rfl

@[simp]
theorem col_aglTransformSyndrome {s : ℕ} {ι : Type*}
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2)) (j : ι) :
    (aglTransformSyndrome L S).col j = TauCeti.aglActVec L (S.col j) := by rfl

@[simp]
theorem range_col_aglTransformSyndrome {s : ℕ} {ι : Type*}
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2)) :
    Set.range (aglTransformSyndrome L S).col = TauCeti.aglActVec L '' Set.range S.col := by
  ext v; simp [Set.mem_image]

@[simp]
theorem aglTransformSyndrome_one {s : ℕ} {ι : Type*} (S : Matrix (Fin s) ι (ZMod 2)) :
    aglTransformSyndrome 1 S = S := by
  ext l j; simp [TauCeti.aglActVec_one]

theorem aglTransformSyndrome_mul {s : ℕ} {ι : Type*}
    (L₁ L₂ : TauCeti.affineGeneralLinearGroup s (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2)) :
    aglTransformSyndrome (L₁ * L₂) S = aglTransformSyndrome L₂ (aglTransformSyndrome L₁ S) := by
  ext l j; simp [TauCeti.aglActVec_mul]

@[simp]
theorem aglTransformSyndrome_inv_apply {s : ℕ} {ι : Type*}
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2)) :
    aglTransformSyndrome L⁻¹ (aglTransformSyndrome L S) = S := by
  ext l j; simp [TauCeti.aglActVec_inv_apply]

@[simp]
theorem aglTransformSyndrome_apply_inv {s : ℕ} {ι : Type*}
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2)) :
    aglTransformSyndrome L (aglTransformSyndrome L⁻¹ S) = S := by
  ext l j; simp [TauCeti.aglActVec_apply_inv]

theorem injective_col_aglTransformSyndrome_iff {s : ℕ} {ι : Type*}
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) (S : Matrix (Fin s) ι (ZMod 2)) :
    Function.Injective (aglTransformSyndrome L S).col ↔ Function.Injective S.col :=
  ⟨fun h _ _ hij ↦ h (congrArg (TauCeti.aglActVec L) hij),
    fun h _ _ hij ↦ h ((TauCeti.aglActVec_bijective L).injective hij)⟩

theorem col_aglTransformSyndrome_pureTranslation {s : ℕ} {ι : Type*}
    (a : Fin s → ZMod 2) (S : Matrix (Fin s) ι (ZMod 2)) (j : ι) :
    (aglTransformSyndrome (TauCeti.aglPureTranslation a) S).col j = S.col j + a := by
  simp [TauCeti.aglActVec_pureTranslation]

/-- Pure invertible linear transformations `glToAGLHom A` act by left multiplication `Aᵀ * S` on
`S`, preserving `NestedCSSCode.ofStacked K S` and `SatisfiesCH` at any block length
(`\label{lem:exp-affine-support}`). -/
theorem satisfiesCH_aglTransformSyndrome_glToAGLHom_iff {s : ℕ} {ι : Type*} [Fintype ι]
    (A : GL (Fin s) (ZMod 2)) (K : Matrix (Fin 3) ι (ZMod 2))
    (S : Matrix (Fin s) ι (ZMod 2)) :
    NestedCSSCode.ofStacked K (aglTransformSyndrome (TauCeti.glToAGLHom A) S) =
        NestedCSSCode.ofStacked K S ∧
      (SatisfiesCH K (aglTransformSyndrome (TauCeti.glToAGLHom A) S) ↔ SatisfiesCH K S) := by
  have hmul : aglTransformSyndrome (TauCeti.glToAGLHom A) S = A.val.transpose * S := by
    ext l j
    simp [TauCeti.aglActVec_glToAGLHom, Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm]
  have hunit : IsUnit A.val.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact A.isUnit
  have hgen : (aglTransformSyndrome (TauCeti.glToAGLHom A) S).generatedBy = S.generatedBy := by
    rw [hmul]; exact Matrix.generatedBy_mul_eq_of_isUnit _ S hunit
  exact ⟨ofStacked_eq_of_row_ops (fun _ ↦ by simp) hgen,
    ⟨fun h ↦ h.of_row_ops (fun _ ↦ by simp) (fun r ↦ hgen.symm ▸ S.row_mem_generatedBy r),
      fun h ↦ h.of_row_ops (fun _ ↦ by simp)
        (fun r ↦ hgen ▸ (aglTransformSyndrome (TauCeti.glToAGLHom A) S).row_mem_generatedBy r)⟩⟩

/-- Forward implication of even-length affine syndrome invariance
(`\label{lem:exp-affine-support}`). -/
theorem SatisfiesCH.aglTransformSyndrome {s : ℕ} {ι : Type*} [Fintype ι]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    (h : SatisfiesCH K S) (heven : Even (Fintype.card ι))
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) :
    SatisfiesCH K (aglTransformSyndrome L S) := by
  refine (h.fromRows_ones heven).of_row_ops (fun _ ↦ by simp) fun l ↦ ?_
  rw [Matrix.mem_generatedBy_iff]
  refine ⟨Sum.elim (fun k ↦ (TauCeti.aglLinearPartHom L).val k l)
    (fun _ ↦ TauCeti.aglTranslationVec L l), ?_⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.of_apply, mul_one,
    Fintype.sum_unique, Matrix.row_apply, aglTransformSyndrome_apply, TauCeti.aglActVec_def,
    Pi.add_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **General even-length affine syndrome invariance** (`\label{lem:exp-affine-support}`): whenever
`|ι|` is even, `SatisfiesCH K (aglTransformSyndrome L S) ↔ SatisfiesCH K S` for every
`L ∈ AGL(s, 2)`. -/
theorem satisfiesCH_aglTransformSyndrome_iff_of_even {s : ℕ} {ι : Type*} [Fintype ι]
    (heven : Even (Fintype.card ι)) (K : Matrix (Fin 3) ι (ZMod 2))
    (S : Matrix (Fin s) ι (ZMod 2)) (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) :
    SatisfiesCH K (aglTransformSyndrome L S) ↔ SatisfiesCH K S :=
  ⟨fun h ↦ aglTransformSyndrome_inv_apply L S ▸ h.aglTransformSyndrome heven L⁻¹,
    fun h ↦ h.aglTransformSyndrome heven L⟩

private lemma card_support_eq_hammingNorm {s : ℕ} (c : (Fin s → ZMod 2) → ZMod 2)
    [Fintype (Function.support c)] :
    Fintype.card (Function.support c) = hammingNorm c := by
  rw [hammingNorm]
  refine Finset.card_bij (fun (x : Function.support c) _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)

/-- **Lemma D.2** (`\label{lem:exp-affine-support}`): for `c ∈ RM(s - 4, s)`, an invertible affine
map `L ∈ AGL(s, 2)` on `supp(c)` preserves the nine Campbell–Howard conditions. -/
theorem satisfiesCH_aglTransformSyndrome_iff_of_mem_reedMullerCode {s : ℕ}
    {c : (Fin s → ZMod 2) → ZMod 2}
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s)
    [Fintype (Function.support c)]
    (K : Matrix (Fin 3) (Function.support c) (ZMod 2))
    (L : TauCeti.affineGeneralLinearGroup s (ZMod 2)) :
    SatisfiesCH K (syndromeMatrix (Function.support c)) ↔
      SatisfiesCH K (aglTransformSyndrome L (syndromeMatrix (Function.support c))) := by
  have heven : Even (Fintype.card (Function.support c)) := by
    rw [card_support_eq_hammingNorm]
    exact even_hammingNorm_of_mem_reedMullerCode_sub_four hc
  exact (satisfiesCH_aglTransformSyndrome_iff_of_even heven K
    (syndromeMatrix (Function.support c)) L).symm

/-- Punctured translated support `P_a = (supp(c) + a) \ {0} = {β ≠ 0 | c(β + a) = 1}` for an origin
choice `a ∈ 𝔽₂^s` (`\label{eq:exp-floor-origin}`). -/
def translatedSupport {s : ℕ} (c : (Fin s → ZMod 2) → ZMod 2) (a : Fin s → ZMod 2) :
    Set (Fin s → ZMod 2) :=
  {β : Fin s → ZMod 2 | β ≠ 0 ∧ c (β + a) = 1}

theorem translatedSupport_def {s : ℕ} (c : (Fin s → ZMod 2) → ZMod 2) (a : Fin s → ZMod 2) :
    translatedSupport c a = {β : Fin s → ZMod 2 | β ≠ 0 ∧ c (β + a) = 1} := by rfl

@[simp]
theorem mem_translatedSupport_iff {s : ℕ} {c : (Fin s → ZMod 2) → ZMod 2}
    {a β : Fin s → ZMod 2} :
    β ∈ translatedSupport c a ↔ β ≠ 0 ∧ c (β + a) = 1 := by rfl

/-- Scoped decidability of membership in `translatedSupport c a`. -/
scoped instance instDecidableMemTranslatedSupport {s : ℕ}
    (c : (Fin s → ZMod 2) → ZMod 2) (a β : Fin s → ZMod 2) :
    Decidable (β ∈ translatedSupport c a) :=
  inferInstanceAs (Decidable (β ≠ 0 ∧ c (β + a) = 1))

/-- Scoped `Fintype` instance on `translatedSupport c a`. -/
scoped instance instFintypeTranslatedSupport {s : ℕ}
    (c : (Fin s → ZMod 2) → ZMod 2) (a : Fin s → ZMod 2) :
    Fintype (translatedSupport c a) :=
  Subtype.fintype fun β ↦ β ∈ translatedSupport c a

/-- **Equation `\label{eq:exp-floor-origin}`**:
`translatedSupport c a = ((· + a) '' supp(c)) \ {0}`. -/
theorem translatedSupport_eq_image_add_sdiff_zero {s : ℕ}
    (c : (Fin s → ZMod 2) → ZMod 2) (a : Fin s → ZMod 2) :
    translatedSupport c a = ((· + a) '' Function.support c) \ {0} := by
  ext β
  simp only [mem_translatedSupport_iff, Set.mem_sdiff, Set.mem_image, Function.mem_support,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hβ0, hcβ⟩ ↦ ⟨⟨β + a, by rw [hcβ]; exact one_ne_zero,
      by rw [add_assoc, zmod2_add_self, add_zero]⟩, hβ0⟩, ?_⟩
  rintro ⟨⟨x, hx, rfl⟩, hxa⟩
  have hx1 := apply_eq_one_of_mem_support hx
  exact ⟨hxa, by rwa [add_assoc, zmod2_add_self, add_zero]⟩

@[simp]
theorem translatedSupport_zero {s : ℕ} (c : (Fin s → ZMod 2) → ZMod 2) :
    translatedSupport c 0 = {β : Fin s → ZMod 2 | β ≠ 0 ∧ c β = 1} := by
  ext β; simp

/-- Cardinality of `translatedSupport c a`: `|c|` if `c a = 0`, and `|c| - 1` if `c a = 1`
(`\label{eq:exp-floor-origin}`). -/
theorem card_translatedSupport {s : ℕ} (c : (Fin s → ZMod 2) → ZMod 2) (a : Fin s → ZMod 2) :
    Fintype.card (translatedSupport c a) = hammingNorm c - (if c a = 0 then 0 else 1) := by
  let L := TauCeti.aglPureTranslation a
  let c' := TauCeti.aglFuncRep (ZMod 2) s L⁻¹ c
  have hc'0 : c' 0 = c a := by
    simp [c', L, TauCeti.aglFuncRep_apply, TauCeti.aglPureTranslation_inv,
      TauCeti.aglActVec_pureTranslation, zmod2_neg_eq_self]
  have hset : translatedSupport c a = {β : Fin s → ZMod 2 | β ≠ 0 ∧ c' β = 1} := by
    ext β
    simp [c', L, TauCeti.aglFuncRep_apply, TauCeti.aglPureTranslation_inv,
      TauCeti.aglActVec_pureTranslation, zmod2_neg_eq_self]
  have hcol : colIndicator (syndromeMatrix (translatedSupport c a)) =
      c' + c' 0 • originIndicator s := by
    rw [hset]; exact colIndicator_syndromeMatrix_punctured c'
  rw [card_eq_hammingNorm_sub_ite_of_colIndicator_eq (injective_col_syndromeMatrix _) hcol,
    hammingNorm_aglFuncRep_inv L c, hc'0]

private lemma hammingNorm_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (w : ι → ZMod 2) : hammingNorm (w ∘ e) = hammingNorm w := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun j' _ ↦ e j') (fun j' hj' ↦ by simpa using hj')
    (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

private lemma satisfiesCH_submatrix_equiv_iff {ι ι' σ : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    SatisfiesCH (K.submatrix id e) (S.submatrix id e) ↔ SatisfiesCH K S := by
  have hev : ∀ w : ι → ZMod 2,
      Even (hammingNorm (fun j' ↦ w (e j'))) ↔ Even (hammingNorm w) :=
    fun w ↦ by rw [show (fun j' ↦ w (e j')) = w ∘ e from rfl, hammingNorm_comp_equiv]
  have hod : ∀ w : ι → ZMod 2,
      Odd (hammingNorm (fun j' ↦ w (e j'))) ↔ Odd (hammingNorm w) :=
    fun w ↦ by rw [show (fun j' ↦ w (e j')) = w ∘ e from rfl, hammingNorm_comp_equiv]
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

private def optionZeroCol {ρ ι : Type*} (M : Matrix ρ ι (ZMod 2)) : Matrix ρ (Option ι) (ZMod 2) :=
  Matrix.of fun r o ↦ Option.casesOn o 0 (fun j ↦ M r j)

private lemma satisfiesCH_optionZeroCol_iff {ι σ : Type*} [Fintype ι]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    SatisfiesCH (optionZeroCol K) (optionZeroCol S) ↔ SatisfiesCH K S := by
  classical
  have hzero : (Matrix.fromRows (optionZeroCol K) (optionZeroCol S)).col none = 0 := by
    ext r; cases r <;> rfl
  rw [← satisfiesCH_punctureCols_singleton_iff hzero]
  let e : ι ≃ ↑({(none : Option ι)} : Set (Option ι))ᶜ :=
    { toFun := fun j ↦ ⟨some j, by simp⟩
      invFun := fun o ↦ o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨o, ho⟩ ↦ Subtype.ext (by
        cases o with
        | none => exact False.elim (ho rfl)
        | some _ => rfl) }
  have hK : (punctureCols (optionZeroCol K) {none}).submatrix id e = K := by
    ext i j; simp [optionZeroCol, e]
  have hS : (punctureCols (optionZeroCol S) {none}).submatrix id e = S := by
    ext l j; simp [optionZeroCol, e]
  have he := satisfiesCH_submatrix_equiv_iff e
    (punctureCols (optionZeroCol K) {none}) (punctureCols (optionZeroCol S) {none})
  rw [hK, hS] at he
  exact he.symm

private def equivSupportTranslated {s : ℕ} {c : (Fin s → ZMod 2) → ZMod 2}
    {a : Fin s → ZMod 2} (ha0 : c a = 0) :
    Function.support c ≃ translatedSupport c a where
  toFun x := ⟨x.1 + a, by
    have hx1 := apply_eq_one_of_mem_support x.2
    refine ⟨fun h0 ↦ ?_, by rwa [add_assoc, zmod2_add_self, add_zero]⟩
    have hxa : x.1 = a := by simpa [add_assoc, zmod2_add_self] using congr_arg (· + a) h0
    rw [hxa, ha0] at hx1; exact zero_ne_one hx1⟩
  invFun β := ⟨β.1 + a, by rw [Function.mem_support, β.2.2]; exact one_ne_zero⟩
  left_inv x := Subtype.ext (by simp [add_assoc, zmod2_add_self])
  right_inv β := Subtype.ext (by simp [add_assoc, zmod2_add_self])

private lemma exists_satisfiesCH_support_of_translatedSupport {s : ℕ}
    {c : (Fin s → ZMod 2) → ZMod 2} [Fintype (Function.support c)]
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s)
    {a : Fin s → ZMod 2} {K : Matrix (Fin 3) (translatedSupport c a) (ZMod 2)}
    (hK : SatisfiesCH K (syndromeMatrix (translatedSupport c a))) :
    ∃ K_supp : Matrix (Fin 3) (Function.support c) (ZMod 2),
      SatisfiesCH K_supp (syndromeMatrix (Function.support c)) := by
  rcases zmod2_eq_zero_or_one (c a) with ha0 | ha1
  · let e := equivSupportTranslated ha0
    have hK' := (satisfiesCH_submatrix_equiv_iff e K _).mpr hK
    have hS_eq : (syndromeMatrix (translatedSupport c a)).submatrix id e =
        aglTransformSyndrome (TauCeti.aglPureTranslation a)
          (syndromeMatrix (Function.support c)) := by
      ext l x; simp [e, equivSupportTranslated, TauCeti.aglActVec_pureTranslation]
    rw [hS_eq, ← satisfiesCH_aglTransformSyndrome_iff_of_mem_reedMullerCode hc] at hK'
    exact ⟨K.submatrix id e, hK'⟩
  · have hopt := (satisfiesCH_optionZeroCol_iff K _).mpr hK
    let g : Option (translatedSupport c a) → Function.support c := fun o ↦
      match o with
      | none => ⟨a, by rw [Function.mem_support, ha1]; exact one_ne_zero⟩
      | some β => ⟨β.1 + a, by rw [Function.mem_support, β.2.2]; exact one_ne_zero⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun o₁ o₂ h ↦ ?_, fun x ↦ ?_⟩
      · cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some β₂ =>
            have h0 : β₂.1 = 0 := by
              simpa [g, add_assoc, zmod2_add_self] using
                (congr_arg (· + a) (congrArg Subtype.val h)).symm
            exact False.elim (β₂.2.1 h0)
        | some β₁ =>
          cases o₂ with
          | none =>
            have h0 : β₁.1 = 0 := by
              simpa [g, add_assoc, zmod2_add_self] using
                congr_arg (· + a) (congrArg Subtype.val h)
            exact False.elim (β₁.2.1 h0)
          | some β₂ => exact congrArg some (Subtype.ext (add_right_cancel (congrArg Subtype.val h)))
      · by_cases hxa : x.1 = a
        · exact ⟨none, Subtype.ext hxa.symm⟩
        · have hx1 := apply_eq_one_of_mem_support x.2
          have hβ : x.1 + a ∈ translatedSupport c a :=
            ⟨fun h0 ↦ hxa (by simpa [add_assoc, zmod2_add_self] using congr_arg (· + a) h0),
              by rwa [add_assoc, zmod2_add_self, add_zero]⟩
          exact ⟨some ⟨x.1 + a, hβ⟩, Subtype.ext (by simp [g, add_assoc, zmod2_add_self])⟩
    let e : Function.support c ≃ Option (translatedSupport c a) := (Equiv.ofBijective g hg_bij).symm
    have hK' := (satisfiesCH_submatrix_equiv_iff e _ _).mpr hopt
    have hS_eq : (optionZeroCol (syndromeMatrix (translatedSupport c a))).submatrix id e =
        aglTransformSyndrome (TauCeti.aglPureTranslation a)
          (syndromeMatrix (Function.support c)) := by
      ext l x
      have hgx : x.1 = (g (e x)).1 :=
        congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply g hg_bij x).symm
      simp only [Matrix.submatrix_apply, id_eq, aglTransformSyndrome_apply, col_syndromeMatrix,
        TauCeti.aglActVec_pureTranslation, Pi.add_apply, hgx]
      cases e x with
      | none => simpa [optionZeroCol, g] using (congrFun (zmod2_add_self a) l).symm
      | some β =>
        have hβa : (β.1 + a + a) l = β.1 l :=
          congrFun (by rw [add_assoc, zmod2_add_self, add_zero] : β.1 + a + a = β.1) l
        simpa [optionZeroCol, g] using hβa.symm
    rw [hS_eq, ← satisfiesCH_aglTransformSyndrome_iff_of_mem_reedMullerCode hc] at hK'
    exact ⟨(optionZeroCol K).submatrix id e, hK'⟩

/-- **Corollary D.3** (`\label{cor:exp-one-support}`): if `c ∈ RM(s - 4, s)` vanishes at `a₀` and
`translatedSupport c a₀` admits no CH label matrix, then `translatedSupport c a` admits no CH label
matrix for every origin choice `a ∈ 𝔽₂^s`. -/
theorem not_exists_satisfiesCH_translatedSupport {s : ℕ}
    {c : (Fin s → ZMod 2) → ZMod 2}
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s)
    {a₀ : Fin s → ZMod 2} (ha₀ : c a₀ = 0)
    (hno : ¬ ∃ K₀ : Matrix (Fin 3) (translatedSupport c a₀) (ZMod 2),
      SatisfiesCH K₀ (syndromeMatrix (translatedSupport c a₀)))
    (a : Fin s → ZMod 2) :
    ¬ ∃ K : Matrix (Fin 3) (translatedSupport c a) (ZMod 2),
      SatisfiesCH K (syndromeMatrix (translatedSupport c a)) := by
  classical
  rintro ⟨K, hK⟩
  obtain ⟨K_supp, hK_supp⟩ := exists_satisfiesCH_support_of_translatedSupport hc hK
  let e₀ := equivSupportTranslated ha₀
  have htr := (satisfiesCH_aglTransformSyndrome_iff_of_mem_reedMullerCode hc K_supp
    (TauCeti.aglPureTranslation a₀)).mp hK_supp
  have hS₀ : aglTransformSyndrome (TauCeti.aglPureTranslation a₀)
      (syndromeMatrix (Function.support c)) =
      (syndromeMatrix (translatedSupport c a₀)).submatrix id e₀ := by
    ext l x; simp [e₀, equivSupportTranslated, TauCeti.aglActVec_pureTranslation]
  have hK_eq : (K_supp.submatrix id e₀.symm).submatrix id e₀ = K_supp := by ext i x; simp
  rw [hS₀, ← hK_eq] at htr
  exact hno ⟨K_supp.submatrix id e₀.symm,
    (satisfiesCH_submatrix_equiv_iff e₀ (K_supp.submatrix id e₀.symm) _).mp htr⟩

private lemma equiv_of_injective_range {s : ℕ} {ι : Type*} {S : Matrix (Fin s) ι (ZMod 2)}
    {P : Set (Fin s → ZMod 2)} (hinj : Function.Injective S.col) (hrange : Set.range S.col = P) :
    ∃ e : P ≃ ι, S.submatrix id e = syndromeMatrix P := by
  let f : ι → P := fun j ↦ ⟨S.col j, hrange ▸ ⟨j, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨β, hβ⟩ ↦ by obtain ⟨j, rfl⟩ := hrange.symm ▸ hβ; exact ⟨j, rfl⟩⟩
  let e : P ≃ ι := (Equiv.ofBijective f hf).symm
  refine ⟨e, ?_⟩
  ext l β
  exact congrFun (congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply f hf β)) l

/-- **Corollary D.3** (general column-indexed form, `\label{cor:exp-one-support}`): under the
hypotheses of `not_exists_satisfiesCH_translatedSupport`, no `(K, S)` with distinct columns and
`Set.range S.col = translatedSupport c a` satisfies `SatisfiesCH K S`. -/
theorem not_satisfiesCH_of_range_col_eq_translatedSupport {s : ℕ} {ι : Type*} [Fintype ι]
    {c : (Fin s → ZMod 2) → ZMod 2}
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s)
    {a₀ : Fin s → ZMod 2} (ha₀ : c a₀ = 0)
    (hno : ¬ ∃ K₀ : Matrix (Fin 3) (translatedSupport c a₀) (ZMod 2),
      SatisfiesCH K₀ (syndromeMatrix (translatedSupport c a₀)))
    {a : Fin s → ZMod 2} {S : Matrix (Fin s) ι (ZMod 2)}
    (hinj : Function.Injective S.col) (hrange : Set.range S.col = translatedSupport c a)
    (K : Matrix (Fin 3) ι (ZMod 2)) :
    ¬ SatisfiesCH K S := by
  intro hCH
  obtain ⟨e, hSe⟩ := equiv_of_injective_range hinj hrange
  exact not_exists_satisfiesCH_translatedSupport hc ha₀ hno a
    ⟨K.submatrix id e, hSe ▸ (satisfiesCH_submatrix_equiv_iff e K S).mpr hCH⟩

private lemma col_punctureCols {ρ ι R : Type*} (M : Matrix ρ ι R) (J : Set ι) (j : ↑Jᶜ) :
    (punctureCols M J).col j = M.col j.1 := by
  ext r; simp

private lemma sdiff_singleton_zero_of_notMem {s : ℕ} {A : Set (Fin s → ZMod 2)}
    (h0 : (0 : Fin s → ZMod 2) ∉ A) : A \ {0} = A := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun h ↦ h0 (h ▸ hx)⟩⟩

/-- **Corollary D.3** (unpunctured `d_Z ≥ 3` form, `\label{cor:exp-one-support}`): if `S` has
distinct columns with `Set.range S.col = (· + a) '' supp(c)` and `3 ≤ zDist`, then `SatisfiesCH K S`
is impossible whenever `translatedSupport c a₀` (`c a₀ = 0`) admits no CH label matrix. -/
theorem not_satisfiesCH_of_range_col_eq_image_add_support {s : ℕ} {ι : Type*} [Fintype ι]
    {c : (Fin s → ZMod 2) → ZMod 2}
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s)
    {a₀ : Fin s → ZMod 2} (ha₀ : c a₀ = 0)
    (hno : ¬ ∃ K₀ : Matrix (Fin 3) (translatedSupport c a₀) (ZMod 2),
      SatisfiesCH K₀ (syndromeMatrix (translatedSupport c a₀)))
    {a : Fin s → ZMod 2} {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    (hinj : Function.Injective S.col) (hrange : Set.range S.col = (· + a) '' Function.support c)
    (hdZ : 3 ≤ (NestedCSSCode.ofStacked K S).zDist) :
    ¬ SatisfiesCH K S := by
  classical
  intro hCH
  have hmf : IsMultiplicityFree K S :=
    (isMultiplicityFree_iff_three_le_zDist_of_logicalDim_ne_zero
      (by rw [hCH.logicalDim_eq_three]; decide)).mpr hdZ
  by_cases h0 : (0 : Fin s → ZMod 2) ∈ Set.range S.col
  · obtain ⟨j₀, hj₀⟩ := h0
    have hKj₀ : K.col j₀ = 0 := (isMultiplicityFree_iff.mp hmf).1 j₀ hj₀
    have hG0 : (Matrix.fromRows K S).col j₀ = 0 := by
      ext r; cases r with | inl i => exact congrFun hKj₀ i | inr l => exact congrFun hj₀ l
    have hpunc := (satisfiesCH_punctureCols_singleton_iff hG0).mpr hCH
    have hinj' : Function.Injective (punctureCols S {j₀}).col := fun j₁ j₂ h ↦
      Subtype.ext (hinj (by simpa [col_punctureCols] using h))
    have hrange' : Set.range (punctureCols S {j₀}).col = translatedSupport c a := by
      rw [translatedSupport_eq_image_add_sdiff_zero, ← hrange]
      ext β
      simp only [Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨j, hj⟩, rfl⟩
        rw [col_punctureCols]
        exact ⟨⟨j, rfl⟩, fun hβ0 ↦ hj (hinj (hβ0.trans hj₀.symm))⟩
      · rintro ⟨⟨j, rfl⟩, hne0⟩
        exact ⟨⟨j, fun hjj₀ ↦ hne0 (hjj₀ ▸ hj₀)⟩, col_punctureCols S {j₀} _⟩
    exact not_satisfiesCH_of_range_col_eq_translatedSupport hc ha₀ hno hinj' hrange'
      (punctureCols K {j₀}) hpunc
  · have hrange' : Set.range S.col = translatedSupport c a := by
      rw [translatedSupport_eq_image_add_sdiff_zero, ← hrange, sdiff_singleton_zero_of_notMem h0]
    exact not_satisfiesCH_of_range_col_eq_translatedSupport hc ha₀ hno hinj hrange' K hCH

/-! ### 3. Affine-flat obstructions and span bounds (Lemma 4.2 & Appendix D.2.3) -/

/-- A subset `F ⊆ 𝔽₂^s` is an *affine flat of dimension `m`* if `F = v + U` for some vector
`v ∈ 𝔽₂^s` and `m`-dimensional linear subspace `U ≤ 𝔽₂^s` (`\label{lem:exp-flatobstruction}`). -/
def IsAffineFlatOfDim {s : ℕ} (F : Set (Fin s → ZMod 2)) (m : ℕ) : Prop :=
  ∃ (v : Fin s → ZMod 2) (U : Submodule (ZMod 2) (Fin s → ZMod 2)),
    Module.finrank (ZMod 2) U = m ∧ F = {v + u | u ∈ U}

theorem isAffineFlatOfDim_def {s : ℕ} (F : Set (Fin s → ZMod 2)) (m : ℕ) :
    IsAffineFlatOfDim F m =
      (∃ (v : Fin s → ZMod 2) (U : Submodule (ZMod 2) (Fin s → ZMod 2)),
        Module.finrank (ZMod 2) U = m ∧ F = {v + u | u ∈ U}) := by rfl

@[simp]
theorem isAffineFlatOfDim_iff {s : ℕ} {F : Set (Fin s → ZMod 2)} {m : ℕ} :
    IsAffineFlatOfDim F m ↔
      ∃ (v : Fin s → ZMod 2) (U : Submodule (ZMod 2) (Fin s → ZMod 2)),
        Module.finrank (ZMod 2) U = m ∧ F = {v + u | u ∈ U} := by rfl

/-- Bridge from nonempty `AffineSubspace` (`TauCeti.mem_reedMullerCode_and_hammingNorm_eq_iff`) to
`IsAffineFlatOfDim`. -/
theorem isAffineFlatOfDim_of_affineSubspace {s m : ℕ}
    {L : AffineSubspace (ZMod 2) (Fin s → ZMod 2)}
    (hL : (L : Set (Fin s → ZMod 2)).Nonempty)
    (hdim : Module.finrank (ZMod 2) L.direction = m) :
    IsAffineFlatOfDim (L : Set (Fin s → ZMod 2)) m := by
  obtain ⟨v, hv⟩ := hL
  refine ⟨v, L.direction, hdim, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ ⟨x - v, AffineSubspace.vsub_mem_direction hx hv, by abel⟩,
    fun ⟨u, hu, hvu⟩ ↦ by
      rw [← hvu]
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hu hv⟩

/-- Every affine flat of dimension `m` in `𝔽₂^s` has cardinality `2 ^ m`
(`\label{lem:exp-flatobstruction}`). -/
theorem ncard_of_isAffineFlatOfDim {s m : ℕ} {F : Set (Fin s → ZMod 2)}
    (hF : IsAffineFlatOfDim F m) : F.ncard = 2 ^ m := by
  obtain ⟨v, U, hdim, rfl⟩ := hF
  have himg : {v + u | u ∈ U} = (fun u ↦ v + u) '' (U : Set (Fin s → ZMod 2)) := rfl
  rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
  let φ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] U :=
    LinearEquiv.ofFinrankEq (Fin m → ZMod 2) U (by simp [hdim])
  have hU_eq : (U : Set (Fin s → ZMod 2)) = Set.range (fun z : Fin m → ZMod 2 ↦ (φ z).1) := by
    ext x
    exact ⟨fun hx ↦ ⟨φ.symm ⟨x, hx⟩, by simp⟩, fun ⟨z, hz⟩ ↦ hz ▸ (φ z).2⟩
  rw [hU_eq, Set.ncard_range_of_injective (fun _ _ h ↦ φ.injective (Subtype.ext h)),
    Nat.card_eq_fintype_card]
  simp [ZMod.card]

/-- **Boolean Reed–Muller product degree bound** (`\label{eq:exp-flat-product-degree}`): if
`f₁ ∈ RM(r₁, m)` and `f₂ ∈ RM(r₂, m)`, then `f₁ * f₂ ∈ RM(r₁ + r₂, m)`. -/
theorem mul_mem_reedMullerCode {r₁ r₂ m : ℕ} {f₁ f₂ : (Fin m → ZMod 2) → ZMod 2}
    (hf₁ : f₁ ∈ TauCeti.reedMullerCode (ZMod 2) (r₁ : ℤ) m)
    (hf₂ : f₂ ∈ TauCeti.reedMullerCode (ZMod 2) (r₂ : ℤ) m) :
    f₁ * f₂ ∈ TauCeti.reedMullerCode (ZMod 2) ((r₁ + r₂ : ℕ) : ℤ) m := by
  rw [TauCeti.reedMullerCode_def] at hf₁ hf₂
  induction hf₁ using Submodule.span_induction with
  | mem g₁ hg₁ =>
    obtain ⟨e₁, he₁, rfl⟩ := hg₁
    obtain ⟨_, hsum₁⟩ := TauCeti.mem_reducedExponentsLE_iff.mp he₁
    induction hf₂ using Submodule.span_induction with
    | mem g₂ hg₂ =>
      obtain ⟨e₂, he₂, rfl⟩ := hg₂
      obtain ⟨_, hsum₂⟩ := TauCeti.mem_reducedExponentsLE_iff.mp he₂
      rw [← TauCeti.monomialFun_add]
      refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) ?_
      rw [← Nat.cast_sum] at hsum₁ hsum₂
      have hadd : ∑ j : Fin m, (e₁ + e₂) j = (∑ j : Fin m, e₁ j) + ∑ j : Fin m, e₂ j :=
        Finset.sum_add_distrib
      omega
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

private lemma reedMullerCode_two_le_map_evSupport_flat {s m : ℕ} (v : Fin s → ZMod 2)
    {U : Submodule (ZMod 2) (Fin s → ZMod 2)} (φ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] U) :
    let S' : Matrix (Fin s) (Fin m → ZMod 2) (ZMod 2) := Matrix.of fun l z ↦ v l + (φ z).1 l
    TauCeti.reedMullerCode (ZMod 2) 2 m ≤
      (TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S') := by
  intro S'
  set M := (TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S')
  set L1 := Submodule.span (ZMod 2)
    (insert (1 : (Fin m → ZMod 2) → ZMod 2) (Set.range S'.row))
  have h1_mem : (1 : (Fin m → ZMod 2) → ZMod 2) ∈ M :=
    ⟨subsetMonomial ∅, subsetMonomial_mem_reedMullerCode (by simp), by ext z; simp⟩
  have hrow_mem : ∀ l : Fin s, S'.row l ∈ M := fun l ↦
    ⟨subsetMonomial {l}, subsetMonomial_mem_reedMullerCode (by simp), by ext z; simp [S']⟩
  have hrow_mul_mem : ∀ l l' : Fin s, S'.row l * S'.row l' ∈ M := fun l l' ↦ by
    by_cases hll' : l = l'
    · subst hll'; rw [zmod2_mul_self]; exact hrow_mem l
    · exact ⟨subsetMonomial {l, l'},
        subsetMonomial_mem_reedMullerCode (by simp [Finset.card_pair hll']),
        by ext z; simp [S', Finset.prod_pair hll']⟩
  have hL1_le : L1 ≤ M := by
    rw [Submodule.span_le]
    rintro _ (rfl | ⟨l, rfl⟩)
    · exact h1_mem
    · exact hrow_mem l
  have hL1_mul : ∀ {f g : (Fin m → ZMod 2) → ZMod 2}, f ∈ L1 → g ∈ L1 → f * g ∈ M := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | mem x hx =>
      induction hg using Submodule.span_induction with
      | mem y hy =>
        rcases hx with rfl | ⟨l, rfl⟩ <;> rcases hy with rfl | ⟨l', rfl⟩
        · simpa using h1_mem
        · simpa using hrow_mem l'
        · simpa using hrow_mem l
        · exact hrow_mul_mem l l'
      | zero => simp
      | add u w _ _ hu hw => rw [mul_add]; exact M.add_mem hu hw
      | smul c u _ hu => rw [mul_smul_comm]; exact M.smul_mem c hu
    | zero => simp
    | add u w _ _ hu hw => rw [add_mul]; exact M.add_mem hu hw
    | smul c u _ hu => rw [smul_mul_assoc]; exact M.smul_mem c hu
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let π : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    φ.symm.toLinearMap ∘ₗ LinearMap.fst (ZMod 2) U W ∘ₗ
      (Submodule.prodEquivOfIsCompl U W hUW).symm.toLinearMap
  have hπ_φ : ∀ z : Fin m → ZMod 2, π (φ z).1 = z := fun z ↦ by
    simp [π]
  have hcoord_mem : ∀ a : Fin m, (fun z : Fin m → ZMod 2 ↦ z a) ∈ L1 := fun a ↦ by
    have hrepr : (fun z : Fin m → ZMod 2 ↦ z a) =
        (∑ l : Fin s, π (Pi.single l 1) a • S'.row l) - π v a • 1 := by
      ext z
      have hcol_sum : S'.col z = ∑ l : Fin s, S' l z • (Pi.single l 1 : Fin s → ZMod 2) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply, S']
      have hπ_col : π (S'.col z) = z + π v := by
        have hcol_eq : S'.col z = (φ z : Fin s → ZMod 2) + v := by ext k; simp [S', add_comm]
        rw [hcol_eq, map_add, hπ_φ]
      have hπ_sum : π (S'.col z) a = ∑ l : Fin s, π (Pi.single l 1) a * S' l z := by
        conv_lhs => rw [hcol_sum, map_sum]
        simp [Finset.sum_apply, mul_comm]
      have hza : (z + π v) a - π v a = z a := by simp
      rw [← hza, ← hπ_col, hπ_sum]
      simp [Finset.sum_apply, S']
    rw [hrepr]
    exact L1.sub_mem
      (L1.sum_mem fun l _ ↦ L1.smul_mem _ (Submodule.subset_span (Or.inr ⟨l, rfl⟩)))
      (L1.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
  rw [TauCeti.reedMullerCode_def, ZMod.card 2, Submodule.span_le]
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨he_lt, he_sum⟩ := TauCeti.mem_reducedExponentsLE_iff.mp he
  rw [monomialFun_eq_subsetMonomial he_lt]
  set T : Finset (Fin m) := Finset.univ.filter fun a ↦ e a = 1
  have hT_le : T.card ≤ 2 := by
    have hsum : (∑ a : Fin m, (e a : ℤ)) = (T.card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hlt := he_lt a
      rcases (by omega : e a = 0 ∨ e a = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    omega
  rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2) with hc0 | hc1 | hc2
  · rw [Finset.card_eq_zero.mp hc0, show subsetMonomial (∅ : Finset (Fin m)) = 1 by ext z; simp]
    exact h1_mem
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    rw [ha, show subsetMonomial ({a} : Finset (Fin m)) = fun z ↦ z a by ext z; simp]
    exact hL1_le (hcoord_mem a)
  · obtain ⟨a, b, hab, habT⟩ := Finset.card_eq_two.mp hc2
    rw [habT, show subsetMonomial ({a, b} : Finset (Fin m)) = (fun z ↦ z a) * (fun z ↦ z b) by
      ext z; simp [Finset.prod_pair hab]]
    exact hL1_mul (hcoord_mem a) (hcoord_mem b)

/-- **Lemma 4.2 (Affine-flat obstruction, `\label{lem:exp-flatobstruction}`)**: if `S` has distinct
columns and `Set.range S.col` is an affine flat of dimension `m ≤ 4`, then no logical matrix `K`
satisfies `SatisfiesCH K S`. -/
theorem not_satisfiesCH_of_affineFlat_le_four {s m : ℕ} {ι : Type*} [Fintype ι] (hm : m ≤ 4)
    {S : Matrix (Fin s) ι (ZMod 2)} (hinj : Function.Injective S.col)
    {F : Set (Fin s → ZMod 2)} (hrange : Set.range S.col = F) (hF : IsAffineFlatOfDim F m)
    (K : Matrix (Fin 3) ι (ZMod 2)) :
    ¬ SatisfiesCH K S := by
  intro hCH
  obtain ⟨v, U, hdim, rfl⟩ := hF
  let φ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] U :=
    LinearEquiv.ofFinrankEq (Fin m → ZMod 2) U (by simp [hdim])
  have hmemU : ∀ j : ι, S.col j - v ∈ U := fun j ↦ by
    obtain ⟨u, hu, hvu⟩ : S.col j ∈ {v + u | u ∈ U} := hrange ▸ ⟨j, rfl⟩
    rwa [← hvu, add_sub_cancel_left]
  let f : ι → (Fin m → ZMod 2) := fun j ↦ φ.symm ⟨S.col j - v, hmemU j⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ hinj ?_, fun z ↦ ?_⟩
    · have hsub := congrArg Subtype.val (φ.symm.injective h)
      dsimp at hsub; exact sub_left_injective hsub
    · obtain ⟨j, hj⟩ : v + (φ z).1 ∈ Set.range S.col := hrange.symm ▸ ⟨(φ z).1, (φ z).2, rfl⟩
      have hsub : (⟨S.col j - v, hmemU j⟩ : U) = φ z := Subtype.ext (by dsimp; rw [hj]; abel)
      exact ⟨j, (congrArg φ.symm hsub).trans (φ.symm_apply_apply z)⟩
  let e : (Fin m → ZMod 2) ≃ ι := (Equiv.ofBijective f hf_bij).symm
  let K' := K.submatrix id e
  let S' := S.submatrix id e
  have hCH' : SatisfiesCH K' S' := (satisfiesCH_submatrix_equiv_iff e K S).mpr hCH
  have hS'_eq : S' = Matrix.of fun l z ↦ v l + (φ z).1 l := by
    ext l z
    have hfz : f (e z) = z := Equiv.ofBijective_apply_symm_apply f hf_bij z
    have hφ : (φ (f (e z))).1 = S.col (e z) - v :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨S.col (e z) - v, hmemU (e z)⟩)
    rw [hfz] at hφ
    have hcol : S.col (e z) = v + (φ z).1 := by rw [hφ]; abel
    exact congrFun hcol l
  have hle_map : TauCeti.reedMullerCode (ZMod 2) 2 m ≤
      (TauCeti.reedMullerCode (ZMod 2) 2 s).map (evSupport S') := by
    rw [hS'_eq]; exact reedMullerCode_two_le_map_evSupport_flat v φ
  have hcand_le : labelCandSubspace S' ≤ TauCeti.reedMullerCode (ZMod 2) ((m : ℤ) - 3) m := by
    have hm3 : ((m : ℤ) - 3) = (m : ℤ) - 1 - 2 := by omega
    rw [labelCandSubspace_def, hm3, ← euclideanDual_reedMullerCode_zmod_two 2 m]
    intro κ hκ
    rw [Submodule.mem_euclideanDual] at hκ ⊢
    exact fun q hq ↦ hκ q (hle_map hq)
  have hrow_rm : ∀ i : Fin 3, K'.row i ∈ TauCeti.reedMullerCode (ZMod 2) ((m : ℤ) - 3) m :=
    fun i ↦ hcand_le (mem_labelCandSubspace_iff.mpr ⟨hCH'.k1 i, hCH'.ks1 i, fun _ _ ↦ hCH'.ks3 i⟩)
  by_cases hm2 : m ≤ 2
  · have hbot : TauCeti.reedMullerCode (ZMod 2) ((m : ℤ) - 3) m = ⊥ :=
      TauCeti.reedMullerCode_of_neg (ZMod 2) (by omega) m
    have hr0 : K'.row 0 = 0 := by have hm0 := hrow_rm 0; rw [hbot] at hm0; exact hm0
    have hk3 := hCH'.k3
    simp [hr0] at hk3
  · have hcast : ((m : ℤ) - 3) = ((m - 3 : ℕ) : ℤ) := by omega
    rw [hcast] at hrow_rm
    have hprod := mul_mem_reedMullerCode (mul_mem_reedMullerCode (hrow_rm 0) (hrow_rm 1))
      (hrow_rm 2)
    have heven := even_hammingNorm_of_mem_reedMullerCode_sub_one
      (TauCeti.reedMullerCode_mono (ZMod 2) (by omega) m hprod)
    exact (Nat.not_odd_iff_even.mpr heven) hCH'.k3

/-- **Lemma 4.2 (Punctured affine-flat obstruction, `\label{lem:exp-flatobstruction}`)**: if `S`
has distinct columns and `Set.range S.col = F \ {0}` where `F` is an affine flat of dimension
`m ≤ 4`, then no logical matrix `K` satisfies `SatisfiesCH K S`. -/
theorem not_satisfiesCH_of_affineFlat_sdiff_zero_le_four {s m : ℕ} {ι : Type*} [Fintype ι]
    (hm : m ≤ 4) {S : Matrix (Fin s) ι (ZMod 2)} (hinj : Function.Injective S.col)
    {F : Set (Fin s → ZMod 2)} (hrange : Set.range S.col = F \ {0}) (hF : IsAffineFlatOfDim F m)
    (K : Matrix (Fin 3) ι (ZMod 2)) :
    ¬ SatisfiesCH K S := by
  by_cases h0F : (0 : Fin s → ZMod 2) ∈ F
  · intro hCH
    have hopt := (satisfiesCH_optionZeroCol_iff K S).mpr hCH
    have hnz : ∀ j : ι, S.col j ≠ 0 := fun j hj0 ↦ (hrange ▸ ⟨j, rfl⟩ : S.col j ∈ F \ {0}).2 hj0
    have hinj_opt : Function.Injective (optionZeroCol S).col := by
      intro o₁ o₂ h
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some j₂ => exact False.elim (hnz j₂ h.symm)
      | some j₁ =>
        cases o₂ with
        | none => exact False.elim (hnz j₁ h)
        | some j₂ => exact congrArg some (hinj h)
    have hrange_opt : Set.range (optionZeroCol S).col = F := by
      ext β
      refine ⟨?_, fun hβF ↦ ?_⟩
      · rintro ⟨o, rfl⟩
        cases o with
        | none => exact h0F
        | some j => exact (hrange ▸ ⟨j, rfl⟩ : S.col j ∈ F \ {0}).1
      · by_cases hβ0 : β = 0
        · exact ⟨none, hβ0.symm⟩
        · obtain ⟨j, hj⟩ : β ∈ Set.range S.col := hrange.symm ▸ ⟨hβF, hβ0⟩
          exact ⟨some j, hj⟩
    exact not_satisfiesCH_of_affineFlat_le_four hm hinj_opt hrange_opt hF (optionZeroCol K) hopt
  · exact not_satisfiesCH_of_affineFlat_le_four hm hinj
      (hrange.trans (sdiff_singleton_zero_of_notMem h0F)) hF K

/-- **Lemma 4.2 (Uniform exclusion of `n ∈ {15, 16}`, `\label{lem:exp-flatobstruction}`)**: for any
stabilizer rank `s`, no projective stabilizer matrix `S` of block length `15` or `16` carries a
logical matrix `K` satisfying `SatisfiesCH K S`. -/
theorem not_satisfiesCH_of_projective_card_fifteen_or_sixteen {s : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin s) ι (ZMod 2)} (hinj : Function.Injective S.col)
    (hne : ∀ j : ι, S.col j ≠ 0) (hcard : Fintype.card ι = 15 ∨ Fintype.card ι = 16)
    (K : Matrix (Fin 3) ι (ZMod 2)) :
    ¬ SatisfiesCH K S := by
  intro hCH
  obtain ⟨c, hc, hcol⟩ := (satisfiesCHS_projective_iff hinj hne).mp (satisfiesCH_iff.mp hCH).2.2
  have hlen := card_eq_hammingNorm_sub_ite_of_colIndicator_eq hinj hcol
  have heven := even_hammingNorm_of_mem_reedMullerCode_sub_four hc
  have hwt16 : hammingNorm c = 16 := by
    obtain ⟨k, hk⟩ := heven
    by_cases hc0 : c 0 = 0 <;> simp only [hc0, ↓reduceIte] at hlen <;> omega
  have hs4 : 4 ≤ s := by
    by_contra hlt
    have hbot : TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 4) s = ⊥ :=
      TauCeti.reedMullerCode_of_neg (ZMod 2) (by omega) s
    have hc0 : c = 0 := by rw [hbot] at hc; exact hc
    rw [hc0, hammingNorm_zero] at hwt16; omega
  have hc_nat : c ∈ TauCeti.reedMullerCode (ZMod 2) ((s - 4 : ℕ) : ℤ) s := by
    rwa [show ((s - 4 : ℕ) : ℤ) = (s : ℤ) - 4 by omega]
  have hwt_pow : hammingNorm c = 2 ^ (s - (s - 4)) := by
    rw [show s - (s - 4) = 4 by omega]; exact hwt16
  obtain ⟨L, hLne, hLdim, rfl⟩ :=
    (TauCeti.mem_reedMullerCode_and_hammingNorm_eq_iff (by omega) c).mp ⟨hc_nat, hwt_pow⟩
  have hflat : IsAffineFlatOfDim (L : Set (Fin s → ZMod 2)) 4 :=
    isAffineFlatOfDim_of_affineSubspace hLne (by omega)
  have hrange : Set.range S.col = (L : Set (Fin s → ZMod 2)) \ {0} := by
    rw [range_col_eq_of_colIndicator_eq_add_originIndicator hcol]
    ext β; simp [TauCeti.flatIndicator_eq_one_iff, and_comm]
  exact not_satisfiesCH_of_affineFlat_sdiff_zero_le_four (le_refl 4) hinj hrange hflat K hCH

/-- **Affine-flat span bound** (`\label{case:exp-hyperplane-origin}`): any stabilizer matrix `S`
whose columns lie inside an `m`-dimensional affine flat `F` has row rank at most `m + 1`. -/
theorem finrank_generatedBy_le_of_range_col_subset_affineFlat {s m : ℕ} {ι : Type*}
    {S : Matrix (Fin s) ι (ZMod 2)} {F : Set (Fin s → ZMod 2)}
    (hF : IsAffineFlatOfDim F m) (hsub : Set.range S.col ⊆ F) :
    Module.finrank (ZMod 2) S.generatedBy ≤ m + 1 := by
  rw [finrank_generatedBy_eq_finrank_span_range_col]
  obtain ⟨v, U, hdim, rfl⟩ := hF
  have hle : Submodule.span (ZMod 2) (Set.range S.col) ≤ Submodule.span (ZMod 2) {v} ⊔ U := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hsub hx
    exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_singleton v)) hu
  have hv_le : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.toSpanSingleton (ZMod 2) (Fin s → ZMod 2) v)
    rw [LinearMap.span_singleton_eq_range]
    have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
    omega
  have hmono := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) {v}) U
  omega

/-- **Origin-containing affine-flat span bound** (`\label{case:exp-hyperplane-origin}`): if
`Set.range S.col ⊆ F` for an `m`-dimensional affine flat `F` containing `0`, then
`Module.finrank (ZMod 2) S.generatedBy ≤ m`. -/
theorem finrank_generatedBy_le_of_zero_mem_affineFlat {s m : ℕ} {ι : Type*}
    {S : Matrix (Fin s) ι (ZMod 2)} {F : Set (Fin s → ZMod 2)}
    (hF : IsAffineFlatOfDim F m) (h0 : (0 : Fin s → ZMod 2) ∈ F)
    (hsub : Set.range S.col ⊆ F) :
    Module.finrank (ZMod 2) S.generatedBy ≤ m := by
  rw [finrank_generatedBy_eq_finrank_span_range_col]
  obtain ⟨v, U, hdim, rfl⟩ := hF
  obtain ⟨u₀, hu₀, hv0⟩ := h0
  have hvU : v ∈ U := eq_neg_of_add_eq_zero_left hv0 ▸ U.neg_mem hu₀
  have hle : Submodule.span (ZMod 2) (Set.range S.col) ≤ U := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hsub hx
    exact U.add_mem hvU hu
  exact hdim ▸ Submodule.finrank_mono hle

end Papers.arxiv_2610_09341
