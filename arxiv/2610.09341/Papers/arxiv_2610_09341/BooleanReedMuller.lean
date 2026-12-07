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
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction

/-!
# Boolean Functions, Reed–Muller Codes, and Column Indicators

Formalization of Appendix A.1 (`sections/expedited_appendix_artifacts.tex`) and Section 3.1 with
Appendix C.1 (`sections/expedited_criterion.tex`, `sections/expedited_appendix_artifacts.tex`) of
Lu and Brown (`arXiv:2610.09341v2`):

1. **XOR integer lift, Bravyi–Haah modulo-8 weight expansion, and overlap parity**:
   Lemma A.1 (`bitLift_sum`), the modulo-8 Hamming weight expansion (`hammingNorm_sum_modEq_eight`),
   and Corollary A.2 (`two_mul_bitLift_mul`, `hammingNorm_add_add_two_mul_mul`,
   `hammingNorm_add_eq_sub_two_mul_mul`, `natCast_zmod_two_hammingNorm_add`,
   `natCast_zmod_two_hammingNorm_add_mul`, `natCast_zmod_two_hammingNorm_add_mul_mul`,
   `even_hammingNorm_add_iff`, `even_hammingNorm_add_mul_iff`,
   `even_hammingNorm_add_mul_mul_iff`).
2. **Multilinear coefficient extraction, origin indicator, and affine invariance**:
   Lemma A.3 (`multilinearCoeff_eq_alternating_sum`, `topMultilinearCoeff_zmod_two_eq_sum`),
   Lemma A.4 (`originIndicator_mem_reedMullerCode`, `originIndicator_notMem_reedMullerCode_pred`,
   `dotProduct_originIndicator_subsetMonomial`), and Lemma A.5 (`support_aglFuncRep_inv`,
   `hammingNorm_aglFuncRep_inv`, `aglFuncRep_inv_mem_reedMullerCode_iff`,
   `support_affineLinearForm`).
3. **Column indicators, CH monomial bridge, and Reed–Muller coset characterization**:
   Definition 3.1 (`hammingNorm_colIndicator`, `colIndicator_zero_of_forall_col_ne_zero`),
   the Campbell–Howard inner-product bridges (`satisfiesCH_iff_colIndicator_dotProduct`,
   `satisfiesCH_iff_clause_sum`), Lemma 3.2 (`colIndicator_sub_cosetRep_mem_reedMullerCode`,
   `cosetRep_sub_mem_reedMullerCode`, `colIndicator_mem_reedMullerCode_exact`), the graph indicator
   formula (`colIndicator_stacked_append`), and the subspace-complement / `FG48` indicator formula
   (`colIndicator_subspaceComplementBlockMatrix`, `colIndicator_fg48Matrix_append`).

## Source correspondence

* `arXiv:2610.09341v2`:
  * Section 3.1 (`sections/expedited_criterion.tex`): `\label{def:exp-indicator}`,
    `\label{eq:exp-bridge}`, `\label{eq:exp-clause}`, `\label{lem:exp-coset}`,
    `\label{eq:exp-fullcoset}`, `\label{eq:exp-graphind}`, `\label{eq:exp-chiS}`.
  * Appendix A.1 (`sections/expedited_appendix_artifacts.tex`): `\label{lem:exp-xorlift}`,
    `\label{eq:exp-xorlift}`, `\label{cor:exp-xorweight}`, `\label{eq:exp-weightxor}`,
    `\label{lem:exp-coefficient-parity}`, `\label{eq:exp-topcoeff}`,
    `\label{eq:exp-topcoeff-parity}`, `\label{lem:exp-origin-indicator}`,
    `\label{fact:exp-origin-degree}`, `\label{eq:exp-deltainner}`,
    `\label{lem:exp-affine-invariance}`, `\label{eq:exp-affine-map}`,
    `\label{eq:exp-affine-hyperplane-support}`.
  * Appendix C.1 (`sections/expedited_appendix_artifacts.tex`): `\label{app:exp-coset-proof}`.
-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. XOR integer lift, Bravyi–Haah expansion, and Hamming weight parity (Appendix A.1) -/

/-- Integer `{0, 1}` lift of a bit `b : ZMod 2` (`\label{lem:exp-xorlift}`). -/
def bitLift (b : ZMod 2) : ℤ :=
  if b = 0 then 0 else 1

theorem bitLift_def (b : ZMod 2) : bitLift b = if b = 0 then 0 else 1 := by rfl

@[simp]
theorem bitLift_zero : bitLift 0 = 0 := by rfl

@[simp]
theorem bitLift_one : bitLift 1 = 1 := by decide

theorem bitLift_eq_natCast_val (b : ZMod 2) : bitLift b = (b.val : ℤ) := by
  fin_cases b <;> decide

@[simp]
theorem bitLift_mul (a b : ZMod 2) : bitLift (a * b) = bitLift a * bitLift b := by
  fin_cases a <;> fin_cases b <;> decide

@[simp]
theorem bitLift_prod {α : Type*} (s : Finset α) (a : α → ZMod 2) :
    bitLift (∏ i ∈ s, a i) = ∏ i ∈ s, bitLift (a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hxs ih => simp [Finset.prod_insert hxs, ih]

/-- Two-bit XOR expansion `a ⊕ b = a + b - 2 a b` in `ℤ` (`\label{lem:exp-xorlift}`). -/
theorem bitLift_add (a b : ZMod 2) :
    bitLift (a + b) = bitLift a + bitLift b - 2 * bitLift a * bitLift b := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Lemma A.1** (`\label{lem:exp-xorlift}`, `\label{eq:exp-xorlift}`): integer expansion of a
finite `𝔽₂`-sum (XOR) of bits over all nonempty subsets. -/
theorem bitLift_sum {α : Type*} (s : Finset α) (a : α → ZMod 2) :
    bitLift (∑ i ∈ s, a i) =
      ∑ T ∈ s.powerset.filter Finset.Nonempty, (-2 : ℤ) ^ (T.card - 1) * ∏ i ∈ T, bitLift (a i) :=
  by
  classical
  induction s using Finset.induction with
  | empty => simp [Finset.filter_singleton]
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, bitLift_add, ih]
    set Pt := t.powerset.filter Finset.Nonempty
    have hsplit : (insert x t).powerset.filter Finset.Nonempty =
        Pt ∪ ({{x}} ∪ Pt.image (insert x)) := by
      ext T
      simp only [Pt, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨hsub, hne⟩
        by_cases hxT : x ∈ T
        · by_cases hTx : T = {x}
          · exact Or.inr (Or.inl hTx)
          · refine Or.inr (Or.inr ⟨T.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxT⟩)
            · intro y hy
              rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hy)) with rfl | hyt
              · exact absurd rfl (Finset.ne_of_mem_erase hy)
              · exact hyt
            · obtain ⟨z, hzT, hzx⟩ := Finset.not_subset.mp fun h ↦
                hTx (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr hxT))
              exact ⟨z, Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hzx, hzT⟩⟩
        · refine Or.inl ⟨fun y hy ↦ ?_, hne⟩
          rcases Finset.mem_insert.mp (hsub hy) with rfl | hyt
          · exact absurd hy hxT
          · exact hyt
      · rintro (⟨hsub, hne⟩ | rfl | ⟨S, ⟨hsub, _⟩, rfl⟩)
        · exact ⟨Finset.Subset.trans hsub (Finset.subset_insert x t), hne⟩
        · exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x t), ⟨x, by simp⟩⟩
        · exact ⟨Finset.insert_subset_insert x hsub, Finset.insert_nonempty x S⟩
    have hdisj1 : Disjoint Pt ({{x}} ∪ Pt.image (insert x)) := by
      rw [Finset.disjoint_left]; intro T hT hU
      have hxnot : x ∉ T := fun hx ↦ hxt ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hx)
      rcases Finset.mem_union.mp hU with hs | hi
      · exact hxnot (Finset.mem_singleton.mp hs ▸ Finset.mem_singleton_self x)
      · rcases Finset.mem_image.mp hi with ⟨S, _, rfl⟩; exact hxnot (Finset.mem_insert_self x S)
    have hdisj2 : Disjoint ({{x}} : Finset (Finset α)) (Pt.image (insert x)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]; rintro ⟨S, hS, hins⟩
      obtain ⟨y, hyS⟩ := (Finset.mem_filter.mp hS).2
      exact hxt (Finset.mem_singleton.mp (hins ▸ Finset.mem_insert_of_mem hyS) ▸
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hyS)
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
      Finset.sum_image]
    · have himg : ∑ S ∈ Pt, (-2 : ℤ) ^ ((insert x S).card - 1) * (∏ i ∈ insert x S, bitLift (a i)) =
          -2 * bitLift (a x) * ∑ S ∈ Pt, (-2 : ℤ) ^ (S.card - 1) * (∏ i ∈ S, bitLift (a i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hxS : x ∉ S := fun hx ↦ hxt ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hx)
        have hpos : 1 ≤ S.card := (Finset.mem_filter.mp hS).2.card_pos
        rw [Finset.card_insert_of_notMem hxS, Finset.prod_insert hxS]
        have hc : S.card + 1 - 1 = (S.card - 1) + 1 := by omega
        rw [hc, pow_succ]; ring
      rw [himg]; simp only [Finset.card_singleton, Nat.sub_self, pow_zero, one_mul,
        Finset.prod_singleton]; ring
    · intro S₁ hS₁ S₂ hS₂ heq
      have hx₁ : x ∉ S₁ := fun hx ↦ hxt ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) hx)
      have hx₂ : x ∉ S₂ := fun hx ↦ hxt ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) hx)
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using
        congr_arg (fun U : Finset α ↦ U.erase x) heq

/-- Specialization of **Lemma A.1** (`\label{lem:exp-xorlift}`) to `Fin m`. -/
theorem bitLift_sum_univ {m : ℕ} (a : Fin m → ZMod 2) :
    bitLift (∑ i : Fin m, a i) =
      ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ (T.card - 1) * ∏ i ∈ T, bitLift (a i) :=
  bitLift_sum Finset.univ a

private theorem sum_bitLift_eq_hammingNorm {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    ∑ j : ι, bitLift (v j) = (hammingNorm v : ℤ) := by
  simp_rw [bitLift_eq_natCast_val]
  exact_mod_cast TauCeti.sum_val_eq_hammingNorm v

/-- Bravyi–Haah modulo-8 Hamming weight expansion of a sum of binary vectors: summing
`\label{eq:exp-xorlift}` coordinatewise and reducing modulo `8` truncates subset terms of size
`≥ 4`. -/
theorem hammingNorm_sum_modEq_eight {ι : Type*} [Fintype ι] {m : ℕ} (g : Fin m → ι → ZMod 2) :
    (hammingNorm (∑ i : Fin m, g i) : ℤ) ≡
      (∑ i : Fin m, (hammingNorm (g i) : ℤ)) -
        2 * (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
          (hammingNorm (∏ i ∈ T, g i) : ℤ)) +
        4 * (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (hammingNorm (∏ i ∈ T, g i) : ℤ)) [ZMOD 8] := by
  have hlhs : (hammingNorm (∑ i : Fin m, g i) : ℤ) =
      ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ (T.card - 1) * (hammingNorm (∏ i ∈ T, g i) : ℤ) := by
    rw [← sum_bitLift_eq_hammingNorm]
    simp_rw [Finset.sum_apply, bitLift_sum_univ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.mul_sum, ← sum_bitLift_eq_hammingNorm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_apply, bitLift_prod]
  rw [hlhs]
  set U := (Finset.univ : Finset (Fin m))
  set P1 := U.powersetCard 1; set P2 := U.powersetCard 2; set P3 := U.powersetCard 3
  set Pge4 := (U.powerset.filter Finset.Nonempty).filter (fun T ↦ 4 ≤ T.card)
  have hpart : U.powerset.filter Finset.Nonempty = (P1 ∪ P2 ∪ P3) ∪ Pge4 := by
    ext T
    simp only [P1, P2, P3, Pge4, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_powersetCard]
    refine ⟨fun ⟨hTU, hne⟩ ↦ ?_, ?_⟩
    · have hpos : 1 ≤ T.card := hne.card_pos
      by_cases h4 : 4 ≤ T.card
      · exact Or.inr ⟨⟨hTU, hne⟩, h4⟩
      · rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ T.card = 3) with h1 | h2 | h3
        · exact Or.inl (Or.inl (Or.inl ⟨hTU, h1⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hTU, h2⟩))
        · exact Or.inl (Or.inr ⟨hTU, h3⟩)
    · rintro (((⟨hTU, h1⟩ | ⟨hTU, h2⟩) | ⟨hTU, h3⟩) | ⟨⟨hTU, hne⟩, _⟩)
      · exact ⟨hTU, Finset.card_pos.mp (by omega)⟩
      · exact ⟨hTU, Finset.card_pos.mp (by omega)⟩
      · exact ⟨hTU, Finset.card_pos.mp (by omega)⟩
      · exact ⟨hTU, hne⟩
  have hd12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun T h1 h2 ↦ by
    have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
  have hd12_3 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_left.mpr fun T h12 h3 ↦ by
    have := (Finset.mem_powersetCard.mp h3).2
    rcases Finset.mem_union.mp h12 with h | h <;>
      { have := (Finset.mem_powersetCard.mp h).2; omega }
  have hd_ge4 : Disjoint (P1 ∪ P2 ∪ P3) Pge4 := Finset.disjoint_left.mpr fun T h123 h4 ↦ by
    have := (Finset.mem_filter.mp h4).2
    rcases Finset.mem_union.mp h123 with (h12 | h3)
    · rcases Finset.mem_union.mp h12 with h | h <;>
        { have := (Finset.mem_powersetCard.mp h).2; omega }
    · have := (Finset.mem_powersetCard.mp h3).2; omega
  rw [hpart, Finset.sum_union hd_ge4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hsum1 : ∑ T ∈ P1, (-2 : ℤ) ^ (T.card - 1) * (hammingNorm (∏ i ∈ T, g i) : ℤ) =
      ∑ i : Fin m, (hammingNorm (g i) : ℤ) := by
    have hp1 : P1 = Finset.univ.image (fun i : Fin m ↦ ({i} : Finset (Fin m))) := by
      ext T; simp [P1, U, Finset.mem_powersetCard, Finset.card_eq_one, eq_comm]
    rw [hp1, Finset.sum_image (fun _ _ _ _ hij ↦ Finset.singleton_injective hij)]; simp
  have hsum2 : ∑ T ∈ P2, (-2 : ℤ) ^ (T.card - 1) * (hammingNorm (∏ i ∈ T, g i) : ℤ) =
      -2 * ∑ T ∈ P2, (hammingNorm (∏ i ∈ T, g i) : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [(Finset.mem_powersetCard.mp hT).2]; ring
  have hsum3 : ∑ T ∈ P3, (-2 : ℤ) ^ (T.card - 1) * (hammingNorm (∏ i ∈ T, g i) : ℤ) =
      4 * ∑ T ∈ P3, (hammingNorm (∏ i ∈ T, g i) : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [(Finset.mem_powersetCard.mp hT).2]; ring
  have hdvd4 :
      (8 : ℤ) ∣ ∑ T ∈ Pge4, (-2 : ℤ) ^ (T.card - 1) * (hammingNorm (∏ i ∈ T, g i) : ℤ) := by
    refine Finset.dvd_sum fun T hT ↦ ?_
    have hc4 : 4 ≤ T.card := (Finset.mem_filter.mp hT).2
    rw [(by omega : T.card - 1 = 3 + (T.card - 4)), pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _
  rw [hsum1, hsum2, hsum3, Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := hdvd4
  exact ⟨-k, by linarith⟩

/-- **Corollary A.2** (bit identity, `\label{cor:exp-xorweight}`):
`2 a b = a + b - (a ⊕ b)`. -/
theorem two_mul_bitLift_mul (a b : ZMod 2) :
    2 * bitLift (a * b) = bitLift a + bitLift b - bitLift (a + b) := by
  rw [bitLift_mul, bitLift_add]; ring

/-- **Corollary A.2** (`\label{cor:exp-xorweight}`, `\label{eq:exp-weightxor}`): exact `ℕ` weight
identity `|ξ ⊕ η| + 2 |ξ ∧ η| = |ξ| + |η|`. -/
theorem hammingNorm_add_add_two_mul_mul {ι : Type*} [Fintype ι] (ξ η : ι → ZMod 2) :
    hammingNorm (ξ + η) + 2 * hammingNorm (ξ * η) = hammingNorm ξ + hammingNorm η :=
  TauCeti.hammingNorm_add_add_two_mul_hammingNorm_mul ξ η

/-- **Corollary A.2** (`\label{cor:exp-xorweight}`, `\label{eq:exp-weightxor}`): integer form
`|ξ ⊕ η| = |ξ| + |η| - 2 |ξ ∧ η|`. -/
theorem hammingNorm_add_eq_sub_two_mul_mul {ι : Type*} [Fintype ι] (ξ η : ι → ZMod 2) :
    (hammingNorm (ξ + η) : ℤ) =
      (hammingNorm ξ : ℤ) + (hammingNorm η : ℤ) - 2 * (hammingNorm (ξ * η) : ℤ) := by
  have h : (hammingNorm (ξ + η) : ℤ) + 2 * (hammingNorm (ξ * η) : ℤ) =
      (hammingNorm ξ : ℤ) + (hammingNorm η : ℤ) := by
    exact_mod_cast TauCeti.hammingNorm_add_add_two_mul_hammingNorm_mul ξ η
  linarith

/-- **Corollary A.2** (`\label{cor:exp-xorweight}`): Hamming weight parity is `𝔽₂`-linear. -/
theorem natCast_zmod_two_hammingNorm_add {ι : Type*} [Fintype ι] (ξ ξ' : ι → ZMod 2) :
    (hammingNorm (ξ + ξ') : ZMod 2) = (hammingNorm ξ : ZMod 2) + (hammingNorm ξ' : ZMod 2) := by
  have h := congr_arg (Nat.cast (R := ZMod 2))
    (TauCeti.hammingNorm_add_add_two_mul_hammingNorm_mul ξ ξ')
  have h2 : (2 : ZMod 2) = 0 := by decide
  simpa [Nat.cast_add, Nat.cast_mul, h2] using h

/-- **Corollary A.2** (`\label{cor:exp-xorweight}`): overlap-parity additivity in `ZMod 2` for
`|(ξ ⊕ ξ') ∧ η|`. -/
theorem natCast_zmod_two_hammingNorm_add_mul {ι : Type*} [Fintype ι] (ξ ξ' η : ι → ZMod 2) :
    (hammingNorm ((ξ + ξ') * η) : ZMod 2) =
      (hammingNorm (ξ * η) : ZMod 2) + (hammingNorm (ξ' * η) : ZMod 2) := by
  rw [add_mul, natCast_zmod_two_hammingNorm_add]

/-- **Corollary A.2** (`\label{cor:exp-xorweight}`): triple overlap-parity additivity in `ZMod 2`
for `|(ξ ⊕ ξ') ∧ η ∧ η'|`. -/
theorem natCast_zmod_two_hammingNorm_add_mul_mul {ι : Type*} [Fintype ι]
    (ξ ξ' η η' : ι → ZMod 2) :
    (hammingNorm ((ξ + ξ') * η * η') : ZMod 2) =
      (hammingNorm (ξ * η * η') : ZMod 2) + (hammingNorm (ξ' * η * η') : ZMod 2) := by
  rw [add_mul, add_mul, natCast_zmod_two_hammingNorm_add]

/-- **Corollary A.2** (`\label{cor:exp-xorweight}`): `Even` form of Hamming weight parity
additivity (`η = η' = 1`). -/
theorem even_hammingNorm_add_iff {ι : Type*} [Fintype ι] (ξ ξ' : ι → ZMod 2) :
    Even (hammingNorm (ξ + ξ')) ↔ (Even (hammingNorm ξ) ↔ Even (hammingNorm ξ')) := by
  have h := TauCeti.hammingNorm_add_add_two_mul_hammingNorm_mul ξ ξ'
  have hev : Even (hammingNorm (ξ + ξ') + 2 * hammingNorm (ξ * ξ')) ↔
      Even (hammingNorm (ξ + ξ')) := by simp [Nat.even_add]
  rw [← hev, h, Nat.even_add]

/-- **Corollary A.2** (`\label{cor:exp-xorweight}`): `Even` form of pairwise overlap parity
additivity (`η' = 1`). -/
theorem even_hammingNorm_add_mul_iff {ι : Type*} [Fintype ι] (ξ ξ' η : ι → ZMod 2) :
    Even (hammingNorm ((ξ + ξ') * η)) ↔
      (Even (hammingNorm (ξ * η)) ↔ Even (hammingNorm (ξ' * η))) := by
  rw [add_mul, even_hammingNorm_add_iff]

/-- **Corollary A.2** (`\label{cor:exp-xorweight}`): `Even` form of triple overlap parity
additivity. -/
theorem even_hammingNorm_add_mul_mul_iff {ι : Type*} [Fintype ι] (ξ ξ' η η' : ι → ZMod 2) :
    Even (hammingNorm ((ξ + ξ') * η * η')) ↔
      (Even (hammingNorm (ξ * η * η')) ↔ Even (hammingNorm (ξ' * η * η'))) := by
  rw [add_mul, add_mul, even_hammingNorm_add_iff]

/-! ### 2. Multilinear coefficient extraction, origin indicator, and affine invariance -/

/-- Characteristic vector `1_{T'} : Fin m → ZMod 2` of a coordinate subset `T' ⊆ Fin m`
(`\label{lem:exp-coefficient-parity}`). -/
def charVec {m : ℕ} (T' : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun i ↦ if i ∈ T' then 1 else 0

theorem charVec_def {m : ℕ} (T' : Finset (Fin m)) :
    charVec T' = fun i ↦ if i ∈ T' then 1 else 0 := by rfl

@[simp]
theorem charVec_apply {m : ℕ} (T' : Finset (Fin m)) (i : Fin m) :
    charVec T' i = if i ∈ T' then 1 else 0 := by rfl

private theorem prod_ite_charVec_eq {R : Type*} [CommSemiring R] {m : ℕ}
    (S T' : Finset (Fin m)) :
    (∏ i ∈ S, (if charVec T' i = 0 then (0 : R) else 1)) = if S ⊆ T' then 1 else 0 := by
  split_ifs with hST
  · exact Finset.prod_eq_one fun i hi ↦ by simp [hST hi]
  · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hST
    exact Finset.prod_eq_zero hiS (by simp [hiT])

private theorem alternating_sum_interval_eq_zero {R : Type*} [CommRing R] {m : ℕ}
    {S T : Finset (Fin m)} (hST : S ⊆ T) (hne : S ≠ T) :
    ∑ T' ∈ T.powerset.filter (fun T' ↦ S ⊆ T'), (-1 : R) ^ (T.card - T'.card) = 0 := by
  obtain ⟨x, hxD⟩ := Finset.sdiff_nonempty.mpr fun hTS ↦ hne (Finset.Subset.antisymm hST hTS)
  obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.mp hxD
  refine Finset.sum_involution (fun T' _ ↦ if x ∈ T' then T'.erase x else insert x T')
    (fun T' hT' ↦ ?_) (fun T' _ _ ↦ ?_) (fun T' hT' ↦ ?_) (fun T' _ ↦ ?_)
  · have hT'T := Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1
    by_cases hx : x ∈ T'
    · simp only [hx, ↓reduceIte]
      have hle : (T'.erase x).card + 1 ≤ T.card := by
        rw [Finset.card_erase_add_one hx]; exact Finset.card_le_card hT'T
      rw [← Finset.card_erase_add_one hx,
        (by omega : T.card - (T'.erase x).card = (T.card - ((T'.erase x).card + 1)) + 1),
        pow_succ]; ring
    · simp only [hx, ↓reduceIte, Finset.card_insert_of_notMem hx]
      have hle : T'.card + 1 ≤ T.card :=
        Finset.card_insert_of_notMem hx ▸ Finset.card_le_card (Finset.insert_subset hxT hT'T)
      rw [(by omega : T.card - T'.card = (T.card - (T'.card + 1)) + 1), pow_succ]; ring
  · by_cases hx : x ∈ T' <;> simp [hx]
  · obtain ⟨hT'T, hST'⟩ := Finset.mem_filter.mp hT'
    rw [Finset.mem_powerset] at hT'T
    by_cases hx : x ∈ T'
    · simp only [hx, ↓reduceIte, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.trans (Finset.erase_subset x T') hT'T,
        Finset.subset_erase.mpr ⟨hST', hxS⟩⟩
    · simp only [hx, ↓reduceIte, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hxT hT'T,
        Finset.Subset.trans hST' (Finset.subset_insert x T')⟩
  · by_cases hx : x ∈ T'
    · simp [hx, Finset.insert_erase hx]
    · simp [hx]

/-- **Lemma A.3** (`\label{lem:exp-coefficient-parity}`, `\label{eq:exp-topcoeff}`): Möbius
extraction of multilinear coefficients over any commutative ring `R` (covering `ℤ` and `𝔽₂`). -/
theorem multilinearCoeff_eq_alternating_sum {R : Type*} [CommRing R] {m : ℕ}
    (c : Finset (Fin m) → R) (T : Finset (Fin m)) :
    let F : (Fin m → ZMod 2) → R :=
      fun v ↦ ∑ S : Finset (Fin m), c S * ∏ i ∈ S, (if v i = 0 then 0 else 1)
    c T = ∑ T' ∈ T.powerset, (-1 : R) ^ (T.card - T'.card) * F (charVec T') := by
  intro F
  simp only [F, prod_ite_charVec_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum :
      ∑ S : Finset (Fin m),
        ∑ x ∈ T.powerset, (-1 : R) ^ (T.card - x.card) * (c S * if S ⊆ x then 1 else 0) =
      ∑ S : Finset (Fin m), if S = T then c T else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hrew :
        ∑ x ∈ T.powerset, (-1 : R) ^ (T.card - x.card) * (c S * if S ⊆ x then 1 else 0) =
          c S * ∑ x ∈ T.powerset.filter (fun T' ↦ S ⊆ T'), (-1 : R) ^ (T.card - x.card) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    rw [hrew]
    split_ifs with hST_eq
    · subst hST_eq
      have hsingle : S.powerset.filter (fun T' ↦ S ⊆ T') = {S} := by
        ext T'; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
          fun h ↦ h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
      rw [hsingle, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
    · by_cases hST : S ⊆ T
      · rw [alternating_sum_interval_eq_zero hST hST_eq, mul_zero]
      · have hemp : T.powerset.filter (fun T' ↦ S ⊆ T') = ∅ := by
          ext T'
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
          exact fun ⟨h1, h2⟩ ↦ hST (Finset.Subset.trans h2 h1)
        rw [hemp, Finset.sum_empty, mul_zero]
  rw [hsum]; simp

/-- **Lemma A.3** (`\label{lem:exp-coefficient-parity}`, `\label{eq:exp-topcoeff-parity}`): over
`𝔽₂`, the top-degree multilinear coefficient `c_{Finset.univ}` equals `∑_v F(v)`. -/
theorem topMultilinearCoeff_zmod_two_eq_sum {m : ℕ} (c : Finset (Fin m) → ZMod 2) :
    c Finset.univ =
      ∑ v : Fin m → ZMod 2, ∑ S : Finset (Fin m), c S * subsetMonomial S v := by
  have h1 := multilinearCoeff_eq_alternating_sum c Finset.univ
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have hite : ∀ (v : Fin m → ZMod 2) (i : Fin m),
      (if v i = 0 then (0 : ZMod 2) else 1) = v i := by
    have hb : ∀ b : ZMod 2, (if b = 0 then (0 : ZMod 2) else 1) = b := by decide
    exact fun v i ↦ hb (v i)
  simp only [hneg, one_pow, one_mul, hite, ← subsetMonomial_def] at h1
  rw [h1]
  refine Finset.sum_bij (fun T' _ ↦ charVec T') (fun _ _ ↦ Finset.mem_univ _)
    (fun T₁ _ T₂ _ h ↦ ?_) (fun v _ ↦ ?_) (fun _ _ ↦ rfl)
  · ext i
    have hi := congr_fun h i
    simp only [charVec_apply] at hi
    by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp_all
  · refine ⟨Finset.univ.filter (fun i ↦ v i = 1), Finset.mem_powerset.mpr (Finset.subset_univ _),
      ?_⟩
    have hb : ∀ b : ZMod 2, (if b = 1 then (1 : ZMod 2) else 0) = b := by decide
    ext i; simp only [charVec_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hb (v i)

/-- **Lemma A.4** (`\label{lem:exp-origin-indicator}`): `δ₀(0) = 1`. -/
theorem originIndicator_zero (m : ℕ) : originIndicator m 0 = 1 := by
  simp

/-- **Lemma A.4** (`\label{lem:exp-origin-indicator}`): `δ₀(v) = 0` for `v ≠ 0`. -/
theorem originIndicator_of_ne_zero {m : ℕ} {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    originIndicator m v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  rw [originIndicator_apply]
  have hb : ∀ b : ZMod 2, b ≠ 0 → 1 + b = 0 := by decide
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hb (v i) hi)

/-- **Lemma A.4** (`\label{lem:exp-origin-indicator}`): `δ₀` agrees with the flat indicator of
`{0}`. -/
theorem originIndicator_eq_flatIndicator (m : ℕ) :
    originIndicator m = TauCeti.flatIndicator (ZMod 2) ({0} : Set (Fin m → ZMod 2)) := by
  ext v
  by_cases hv : v = 0
  · subst hv; simp [TauCeti.flatIndicator_of_mem]
  · rw [originIndicator_of_ne_zero hv, TauCeti.flatIndicator_of_notMem (by simp [hv])]

/-- Evaluation at the origin via Euclidean inner product with `originIndicator m`. -/
theorem dotProduct_originIndicator_right (m : ℕ) (f : (Fin m → ZMod 2) → ZMod 2) :
    originIndicator m ⬝ᵥ f = f 0 := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro v _ hv; rw [originIndicator_of_ne_zero hv, zero_mul]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- **Lemma A.4** (`\label{eq:exp-deltainner}`): `⟨δ₀, 1⟩ = 1`. -/
theorem dotProduct_originIndicator_one (m : ℕ) :
    originIndicator m ⬝ᵥ (1 : (Fin m → ZMod 2) → ZMod 2) = 1 := by
  rw [dotProduct_originIndicator_right]; rfl

/-- **Lemma A.4** (`\label{eq:exp-deltainner}`): `⟨δ₀, m_T⟩ = 0` for every nonempty `T`. -/
theorem dotProduct_originIndicator_subsetMonomial {m : ℕ} {T : Finset (Fin m)}
    (hT : T.Nonempty) : originIndicator m ⬝ᵥ subsetMonomial T = 0 := by
  rw [dotProduct_originIndicator_right, subsetMonomial_apply]
  obtain ⟨i, hi⟩ := hT
  exact Finset.prod_eq_zero hi rfl

/-- **Lemma A.4** (`\label{fact:exp-origin-degree}`): `δ₀ ∈ RM(m, m)`. -/
theorem originIndicator_mem_reedMullerCode (m : ℕ) :
    originIndicator m ∈ TauCeti.reedMullerCode (ZMod 2) (m : ℤ) m := by
  have htop : TauCeti.reedMullerCode (ZMod 2) (m : ℤ) m = ⊤ :=
    TauCeti.reedMullerCode_eq_top_of_le (ZMod 2) (by simp)
  rw [htop]; trivial

/-- **Lemma A.4** (`\label{fact:exp-origin-degree}`): `δ₀ ∉ RM(m - 1, m)` (exact degree `m`). -/
theorem originIndicator_notMem_reedMullerCode_pred_int (m : ℕ) :
    originIndicator m ∉ TauCeti.reedMullerCode (ZMod 2) ((m : ℤ) - 1) m := by
  intro hmem
  have hdual : Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) 0 m) =
      TauCeti.reedMullerCode (ZMod 2) ((m : ℤ) - 1) m := by
    simp [TauCeti.euclideanDual_reedMullerCode]
  rw [← hdual, Submodule.mem_euclideanDual] at hmem
  have hone : (1 : (Fin m → ZMod 2) → ZMod 2) ∈ TauCeti.reedMullerCode (ZMod 2) 0 m := by
    rw [← TauCeti.monomialFun_zero (ZMod 2)]
    exact TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (r := 0) (by simp)
  have hzero := hmem 1 hone
  rw [dotProduct_comm, dotProduct_originIndicator_one] at hzero
  exact one_ne_zero hzero

/-- **Lemma A.4** (`\label{fact:exp-origin-degree}`, `ℕ`-indexed form for `m ≥ 1`):
`δ₀ ∉ RM((m - 1 : ℕ), m)`. -/
theorem originIndicator_notMem_reedMullerCode_pred {m : ℕ} (hm : 1 ≤ m) :
    originIndicator m ∉ TauCeti.reedMullerCode (ZMod 2) ((m - 1 : ℕ) : ℤ) m := by
  have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [hcast]
  exact originIndicator_notMem_reedMullerCode_pred_int m

/-- **Lemma A.5** (`\label{lem:exp-affine-invariance}`, `\label{eq:exp-affine-map}`): under an
invertible affine map `L ∈ AGL(m, 2)`, the pullback `c' = c ∘ L⁻¹` has support `L(supp(c))`. -/
theorem support_aglFuncRep_inv {m : ℕ} (L : TauCeti.affineGeneralLinearGroup m (ZMod 2))
    (c : (Fin m → ZMod 2) → ZMod 2) :
    Function.support (TauCeti.aglFuncRep (ZMod 2) m L⁻¹ c) =
      TauCeti.aglActVec L '' Function.support c := by
  ext y
  simp only [Function.mem_support, TauCeti.aglFuncRep_apply, Set.mem_image]
  exact ⟨fun hy ↦ ⟨TauCeti.aglActVec L⁻¹ y, hy, TauCeti.aglActVec_apply_inv L y⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (TauCeti.aglActVec_inv_apply L x).symm ▸ hx⟩

/-- **Lemma A.5** (`\label{lem:exp-affine-invariance}`): `|c ∘ L⁻¹| = |c|` for
`L ∈ AGL(m, 2)`. -/
theorem hammingNorm_aglFuncRep_inv {m : ℕ} (L : TauCeti.affineGeneralLinearGroup m (ZMod 2))
    (c : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm (TauCeti.aglFuncRep (ZMod 2) m L⁻¹ c) = hammingNorm c := by
  simp only [hammingNorm, TauCeti.aglFuncRep_apply]
  refine Finset.card_bij (fun y _ ↦ TauCeti.aglActVec L⁻¹ y)
    (fun y hy ↦ by simpa using hy)
    (fun y₁ _ y₂ _ h ↦ ?_)
    (fun x hx ↦ ⟨TauCeti.aglActVec L x, ?_, TauCeti.aglActVec_inv_apply L x⟩)
  · have h' := congr_arg (TauCeti.aglActVec L) h
    simpa [TauCeti.aglActVec_apply_inv] using h'
  · simpa [TauCeti.aglActVec_inv_apply] using hx

/-- **Lemma A.5** (`\label{lem:exp-affine-invariance}`): Reed–Muller degree preservation
`c ∘ L⁻¹ ∈ RM(r, m) ↔ c ∈ RM(r, m)` for `L ∈ AGL(m, 2)`. -/
theorem aglFuncRep_inv_mem_reedMullerCode_iff {m : ℕ}
    (L : TauCeti.affineGeneralLinearGroup m (ZMod 2)) (c : (Fin m → ZMod 2) → ZMod 2) (r : ℤ) :
    TauCeti.aglFuncRep (ZMod 2) m L⁻¹ c ∈ TauCeti.reedMullerCode (ZMod 2) r m ↔
      c ∈ TauCeti.reedMullerCode (ZMod 2) r m := by
  refine ⟨fun h ↦ ?_, fun h ↦ TauCeti.aglFuncRep_mem_reedMullerCode (ZMod 2) L⁻¹ h⟩
  have hL := TauCeti.aglFuncRep_mem_reedMullerCode (ZMod 2) L h
  have hid : TauCeti.aglFuncRep (ZMod 2) m L (TauCeti.aglFuncRep (ZMod 2) m L⁻¹ c) = c := by
    ext x; simp [TauCeti.aglFuncRep_apply, TauCeti.aglActVec_inv_apply]
  rwa [hid] at hL

/-- Affine hyperplane support formula (`\label{eq:exp-affine-hyperplane-support}`): for a degree-1
Boolean function `c(y) = a ⬝ᵥ y + ε` (`a ≠ 0`), `supp(c) = {y | a ⬝ᵥ y = 1 + ε}` is nonempty. -/
theorem support_affineLinearForm {m : ℕ} {a : Fin m → ZMod 2} (ha : a ≠ 0) (ε : ZMod 2) :
    Function.support (fun y : Fin m → ZMod 2 ↦ a ⬝ᵥ y + ε) =
        {y : Fin m → ZMod 2 | a ⬝ᵥ y = 1 + ε} ∧
      (Function.support (fun y : Fin m → ZMod 2 ↦ a ⬝ᵥ y + ε)).Nonempty := by
  have hiff : ∀ u b : ZMod 2, u + b ≠ 0 ↔ u = 1 + b := by decide
  have hsupp : Function.support (fun y : Fin m → ZMod 2 ↦ a ⬝ᵥ y + ε) =
      {y : Fin m → ZMod 2 | a ⬝ᵥ y = 1 + ε} := by
    ext y; exact hiff (a ⬝ᵥ y) ε
  refine ⟨hsupp, ?_⟩
  rw [hsupp]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hb : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  refine ⟨Pi.single i (1 + ε), ?_⟩
  simp [Set.mem_ofPred_eq, dotProduct_single, hb (a i) hi]

/-! ### 3. Column indicators, CH monomial bridge, and Reed–Muller cosets (Section 3.1 & App C.1) -/

/-- **Definition 3.1** (`\label{def:exp-indicator}`): when `M` has distinct columns, its column
indicator has Hamming weight equal to the number of columns `|ι|`. -/
theorem hammingNorm_colIndicator {ρ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype ι]
    {M : Matrix ρ ι (ZMod 2)} (hinj : Function.Injective M.col) :
    hammingNorm (colIndicator M) = Fintype.card ι := by
  rw [colIndicator_def, TauCeti.hammingNorm_flatIndicator,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

/-- **Definition 3.1** (`\label{def:exp-indicator}`): if every column of `S` is nonzero,
`χ_S(0) = 0`. -/
theorem colIndicator_zero_of_forall_col_ne_zero {ρ ι : Type*} {S : Matrix ρ ι (ZMod 2)}
    (hne : ∀ j : ι, S.col j ≠ 0) : colIndicator S 0 = 0 := by
  rw [colIndicator_eq_zero_iff]
  rintro ⟨j, hj⟩
  exact hne j hj

/-- Distinct stabilizer columns imply distinct columns of the stacked generator matrix
`G = [K; S]` (`\label{def:exp-indicator}`). -/
theorem injective_col_fromRows_of_right {κ σ ι α : Type*} {K : Matrix κ ι α}
    {S : Matrix σ ι α} (hinj : Function.Injective S.col) :
    Function.Injective (Matrix.fromRows K S).col := by
  intro i j hij
  apply hinj
  ext r
  exact congr_fun hij (Sum.inr r)

private theorem dotProduct_colIndicator_eq_sum_col {ρ ι : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] {M : Matrix ρ ι (ZMod 2)} (hinj : Function.Injective M.col)
    (f : (ρ → ZMod 2) → ZMod 2) :
    colIndicator M ⬝ᵥ f = ∑ j : ι, f (M.col j) := by
  classical
  have hterm : ∀ v : ρ → ZMod 2,
      colIndicator M v * f v = if v ∈ Finset.univ.image M.col then f v else 0 := by
    intro v
    by_cases hv : v ∈ Set.range M.col
    · have hmem : v ∈ Finset.univ.image M.col := by simpa using hv
      simp [colIndicator_eq_one_iff.mpr hv, hmem]
    · have hmem : v ∉ Finset.univ.image M.col := by simpa using hv
      simp [colIndicator_eq_zero_iff.mpr hv, hmem]
  simp only [dotProduct, hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_image fun i _ j _ h ↦ hinj h

private theorem dotProduct_colIndicator_subsetMonomial {ρ ι : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] {M : Matrix ρ ι (ZMod 2)} (hinj : Function.Injective M.col) (T : Finset ρ) :
    colIndicator M ⬝ᵥ subsetMonomial T = (hammingNorm (∏ r ∈ T, M.row r) : ZMod 2) := by
  rw [dotProduct_colIndicator_eq_sum_col hinj, ← TauCeti.dotProduct_one_eq_hammingNorm]
  simp [dotProduct, subsetMonomial_apply, Finset.prod_apply, Matrix.row_apply, Matrix.col_apply]

private theorem natCast_zmod_two_eq_zero_iff_even (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private theorem natCast_zmod_two_eq_one_iff_odd (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : ((k + k : ℕ) : ZMod 2) = 0 :=
      (natCast_zmod_two_eq_zero_iff_even (k + k)).mpr ⟨k, rfl⟩
    have hno : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    simp [h2, hno]
  · have h2 : ((2 * k : ℕ) : ZMod 2) = 0 :=
      (natCast_zmod_two_eq_zero_iff_even (2 * k)).mpr ⟨k, by ring⟩
    have hod : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [Nat.cast_add, h2, zero_add, Nat.cast_one]
    simp [hod]

private theorem sum_finset_decomp {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset (α ⊕ β)) :
    T = T.toLeft.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ T.toRight.map ⟨Sum.inr, Sum.inr_injective⟩ ∧
      Disjoint (T.toLeft.map ⟨Sum.inl, Sum.inl_injective⟩)
        (T.toRight.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  refine ⟨?_, ?_⟩
  · ext r; cases r <;> simp
  · rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hr1 hr2
    rcases hr1 with ⟨_, _, rfl⟩; rcases hr2 with ⟨_, _, h⟩; cases h

/-- CH monomial inner-product characterization under column injectivity of `G = [K; S]`
(`\label{eq:exp-bridge}`). -/
theorem satisfiesCH_iff_fromRows_dotProduct {ι : Type*} [Fintype ι] {s : ℕ}
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    (hinjG : Function.Injective (Matrix.fromRows K S).col) :
    SatisfiesCH K S ↔
      ∀ T : Finset (Fin 3 ⊕ Fin s), T.Nonempty → T.card ≤ 3 →
        colIndicator (Matrix.fromRows K S) ⬝ᵥ subsetMonomial T =
          if T = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ then 1 else 0 := by
  set G := Matrix.fromRows K S
  set K3Set : Finset (Fin 3 ⊕ Fin s) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  constructor
  · intro hCH T hTne hTle
    rw [dotProduct_colIndicator_subsetMonomial hinjG]
    obtain ⟨hT_eq, hdisj⟩ := sum_finset_decomp T
    have hcard : T.card = T.toLeft.card + T.toRight.card := by
      conv_lhs => rw [hT_eq]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hprod : (∏ r ∈ T, G.row r) = (∏ i ∈ T.toLeft, K.row i) * (∏ l ∈ T.toRight, S.row l) := by
      conv_lhs => rw [hT_eq]
      rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
    have hpos : 1 ≤ T.toLeft.card + T.toRight.card := hcard ▸ hTne.card_pos
    have hle3 : T.toLeft.card + T.toRight.card ≤ 3 := hcard ▸ hTle
    by_cases hTK3 : T.toLeft.card = 3
    · have hTS0 : T.toRight = ∅ := Finset.card_eq_zero.mp (by omega)
      have hTKu : T.toLeft = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hTK3])
      have hTK3Set : T = K3Set := by
        rw [hT_eq, hTKu, hTS0, Finset.map_empty, Finset.union_empty]
      simp only [hTK3Set, ↓reduceIte]
      rw [← hTK3Set, hprod, hTKu, hTS0, Finset.prod_empty, mul_one, Fin.prod_univ_three,
        natCast_zmod_two_eq_one_iff_odd]
      exact hCH.k3
    · have hneK3 : T ≠ K3Set := by
        intro h; apply hTK3
        have hTK : T.toLeft = Finset.univ := by ext i; simp [h, K3Set]
        simp [hTK]
      simp only [hneK3, ↓reduceIte]
      rw [hprod, natCast_zmod_two_eq_zero_iff_even]
      rcases (by omega :
          (T.toLeft.card = 1 ∧ T.toRight.card = 0) ∨ (T.toLeft.card = 2 ∧ T.toRight.card = 0) ∨
          (T.toLeft.card = 1 ∧ T.toRight.card = 1) ∨ (T.toLeft.card = 2 ∧ T.toRight.card = 1) ∨
          (T.toLeft.card = 1 ∧ T.toRight.card = 2) ∨ (T.toLeft.card = 0 ∧ T.toRight.card = 1) ∨
          (T.toLeft.card = 0 ∧ T.toRight.card = 2) ∨ (T.toLeft.card = 0 ∧ T.toRight.card = 3)) with
        ⟨hcK, hcS⟩ | ⟨hcK, hcS⟩ | ⟨hcK, hcS⟩ | ⟨hcK, hcS⟩ |
        ⟨hcK, hcS⟩ | ⟨hcK, hcS⟩ | ⟨hcK, hcS⟩ | ⟨hcK, hcS⟩
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcK
        rw [hi, Finset.card_eq_zero.mp hcS]; simpa using hCH.k1 i
      · obtain ⟨i, i', hii', hi⟩ := Finset.card_eq_two.mp hcK
        rw [hi, Finset.card_eq_zero.mp hcS, Finset.prod_pair hii']; simpa using hCH.k2 hii'
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcK
        obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcS
        rw [hi, hl]; simpa using hCH.ks1 i l
      · obtain ⟨i, i', hii', hi⟩ := Finset.card_eq_two.mp hcK
        obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcS
        rw [hi, hl, Finset.prod_pair hii']; simpa using hCH.ks2 hii' l
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcK
        obtain ⟨l, l', hll', hl⟩ := Finset.card_eq_two.mp hcS
        rw [hi, hl, Finset.prod_pair hll', ← mul_assoc]; simpa using hCH.ks3 i hll'
      · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcS
        rw [Finset.card_eq_zero.mp hcK, hl]; simpa using hCH.s1 l
      · obtain ⟨l, l', hll', hl⟩ := Finset.card_eq_two.mp hcS
        rw [Finset.card_eq_zero.mp hcK, hl, Finset.prod_pair hll']; simpa using hCH.s2 hll'
      · obtain ⟨l, l', l'', h12, h13, h23, hl⟩ := Finset.card_eq_three.mp hcS
        rw [Finset.card_eq_zero.mp hcK, Finset.prod_empty, one_mul, hl,
          Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, ← mul_assoc]
        exact hCH.s3 h12 h13 h23
  · intro hbridge
    have heval : ∀ (T : Finset (Fin 3 ⊕ Fin s)), T.Nonempty → T.card ≤ 3 →
        (hammingNorm (∏ r ∈ T, G.row r) : ZMod 2) = if T = K3Set then 1 else 0 := by
      intro T h1 h2; rw [← dotProduct_colIndicator_subsetMonomial hinjG]; exact hbridge T h1 h2
    have hnotK3_of_inr : ∀ {T : Finset (Fin 3 ⊕ Fin s)} (l : Fin s), Sum.inr l ∈ T → T ≠ K3Set := by
      intro T l hl h; rw [h] at hl; simp [K3Set] at hl
    have hnotK3_card : ∀ {T : Finset (Fin 3 ⊕ Fin s)}, T.card < 3 → T ≠ K3Set := by
      intro T hlt h; rw [h] at hlt; simp [K3Set] at hlt
    rw [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro i
      have h := heval {Sum.inl i} (by simp) (by simp)
      have hne := hnotK3_card (T := {Sum.inl i}) (by simp)
      simp only [hne, ↓reduceIte, Finset.prod_singleton, natCast_zmod_two_eq_zero_iff_even] at h
      exact h
    · intro i i' hne
      have hinl : (Sum.inl i : Fin 3 ⊕ Fin s) ≠ Sum.inl i' := by simpa using hne
      have h := heval {Sum.inl i, Sum.inl i'} (by simp) (by grind)
      have hnk := hnotK3_card (T := {Sum.inl i, Sum.inl i'}) (by rw [Finset.card_pair hinl]; decide)
      simp only [hnk, ↓reduceIte, Finset.prod_pair hinl, natCast_zmod_two_eq_zero_iff_even] at h
      exact h
    · have h := heval K3Set (by simp [K3Set]) (by simp [K3Set])
      simp only [↓reduceIte, natCast_zmod_two_eq_one_iff_odd] at h
      have hp : (∏ r ∈ K3Set, G.row r) = K.row 0 * K.row 1 * K.row 2 := by
        simp [K3Set, G, Fin.prod_univ_three]; rfl
      rwa [hp] at h
    · intro i l
      have hne : (Sum.inl i : Fin 3 ⊕ Fin s) ≠ Sum.inr l := by simp
      have h := heval {Sum.inl i, Sum.inr l} (by simp) (by grind)
      have hnk := hnotK3_of_inr (T := {Sum.inl i, Sum.inr l}) l (by simp)
      simp only [hnk, ↓reduceIte, Finset.prod_pair hne, natCast_zmod_two_eq_zero_iff_even] at h
      exact h
    · intro i i' l hne
      have hinl : (Sum.inl i : Fin 3 ⊕ Fin s) ≠ Sum.inl i' := by simpa using hne
      have h := heval {Sum.inl i, Sum.inl i', Sum.inr l} (by simp) (by grind)
      have hnk := hnotK3_of_inr (T := {Sum.inl i, Sum.inl i', Sum.inr l}) l (by simp)
      simp only [hnk, ↓reduceIte] at h
      rw [Finset.prod_insert (by simp [hinl]), Finset.prod_pair (by simp), ← mul_assoc,
        natCast_zmod_two_eq_zero_iff_even] at h
      exact h
    · intro i l l' hne
      have hinr : (Sum.inr l : Fin 3 ⊕ Fin s) ≠ Sum.inr l' := by simpa using hne
      have h := heval {Sum.inl i, Sum.inr l, Sum.inr l'} (by simp) (by grind)
      have hnk := hnotK3_of_inr (T := {Sum.inl i, Sum.inr l, Sum.inr l'}) l (by simp)
      simp only [hnk, ↓reduceIte] at h
      rw [Finset.prod_insert (by simp), Finset.prod_pair hinr, ← mul_assoc,
        natCast_zmod_two_eq_zero_iff_even] at h
      exact h
    · intro l
      have h := heval {Sum.inr l} (by simp) (by simp)
      have hnk := hnotK3_of_inr (T := {Sum.inr l}) l (by simp)
      simp only [hnk, ↓reduceIte, Finset.prod_singleton, natCast_zmod_two_eq_zero_iff_even] at h
      exact h
    · intro l l' hne
      have hinr : (Sum.inr l : Fin 3 ⊕ Fin s) ≠ Sum.inr l' := by simpa using hne
      have h := heval {Sum.inr l, Sum.inr l'} (by simp) (by grind)
      have hnk := hnotK3_of_inr (T := {Sum.inr l, Sum.inr l'}) l (by simp)
      simp only [hnk, ↓reduceIte, Finset.prod_pair hinr, natCast_zmod_two_eq_zero_iff_even] at h
      exact h
    · intro l l' l'' h12 h13 h23
      have hr12 : (Sum.inr l : Fin 3 ⊕ Fin s) ≠ Sum.inr l' := by simpa using h12
      have hr13 : (Sum.inr l : Fin 3 ⊕ Fin s) ≠ Sum.inr l'' := by simpa using h13
      have hr23 : (Sum.inr l' : Fin 3 ⊕ Fin s) ≠ Sum.inr l'' := by simpa using h23
      have h := heval {Sum.inr l, Sum.inr l', Sum.inr l''} (by simp) (by grind)
      have hnk := hnotK3_of_inr (T := {Sum.inr l, Sum.inr l', Sum.inr l''}) l (by simp)
      simp only [hnk, ↓reduceIte] at h
      rw [Finset.prod_insert (by simp [hr12, hr13]), Finset.prod_pair hr23, ← mul_assoc,
        natCast_zmod_two_eq_zero_iff_even] at h
      exact h

/-- **Equation `\label{eq:exp-bridge}`**: when `S` has distinct columns, the nine Campbell–Howard
conditions hold iff `⟨χ_G, m_T⟩` equals `1` on `T = {1, 2, 3}` and `0` on all other nonempty `T`
of size `≤ 3`. -/
theorem satisfiesCH_iff_colIndicator_dotProduct {ι : Type*} [Fintype ι] {s : ℕ}
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    (hinj : Function.Injective S.col) :
    SatisfiesCH K S ↔
      ∀ T : Finset (Fin 3 ⊕ Fin s), T.Nonempty → T.card ≤ 3 →
        colIndicator (Matrix.fromRows K S) ⬝ᵥ subsetMonomial T =
          if T = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ then 1 else 0 :=
  satisfiesCH_iff_fromRows_dotProduct (injective_col_fromRows_of_right hinj)

/-- **Equation `\label{eq:exp-clause}`** (inner-product identity): for `S` with distinct nonzero
columns and any label map `κ` agreeing with `K.col` on `S.col`, `⟨χ_G, m_T⟩` equals the clause sum
over `β ∈ 𝔽₂^s \ {0}`. -/
theorem colIndicator_fromRows_dotProduct_eq_clause_sum {ι : Type*} {s : ℕ}
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    {κ : (Fin s → ZMod 2) → (Fin 3 → ZMod 2)} (hinj : Function.Injective S.col)
    (hne : ∀ j : ι, S.col j ≠ 0) (hκ : ∀ j : ι, κ (S.col j) = K.col j)
    (T : Finset (Fin 3 ⊕ Fin s)) :
    colIndicator (Matrix.fromRows K S) ⬝ᵥ subsetMonomial T =
      ∑ β ∈ Finset.univ.filter (fun β : Fin s → ZMod 2 ↦ β ≠ 0),
        colIndicator S β *
          subsetMonomial (T.preimage Sum.inr Sum.inr_injective.injOn) β *
          subsetMonomial (T.preimage Sum.inl Sum.inl_injective.injOn) (κ β) := by
  have _ : Finite ι := Finite.of_injective S.col hinj
  cases nonempty_fintype ι
  have hzero := colIndicator_zero_of_forall_col_ne_zero hne
  have hpreL : T.preimage Sum.inl Sum.inl_injective.injOn = T.toLeft := by ext i; simp
  have hpreR : T.preimage Sum.inr Sum.inr_injective.injOn = T.toRight := by ext l; simp
  rw [hpreL, hpreR]
  have hsum_all :
      ∑ β ∈ Finset.univ.filter (fun β : Fin s → ZMod 2 ↦ β ≠ 0),
        colIndicator S β * subsetMonomial T.toRight β * subsetMonomial T.toLeft (κ β) =
      colIndicator S ⬝ᵥ fun β ↦ subsetMonomial T.toRight β * subsetMonomial T.toLeft (κ β) := by
    rw [Finset.sum_filter]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : β = 0
    · subst hβ; simp [hzero]
    · simp [hβ, mul_assoc]
  rw [hsum_all, dotProduct_colIndicator_eq_sum_col hinj,
    dotProduct_colIndicator_eq_sum_col (injective_col_fromRows_of_right hinj)]
  obtain ⟨hT_eq, hdisj⟩ := sum_finset_decomp T
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hκ j, subsetMonomial_apply]
  conv_lhs => rw [hT_eq]
  rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  simp [subsetMonomial_apply, Matrix.col_apply, mul_comm]

/-- **Equation `\label{eq:exp-clause}`**: extended label-map characterization of `SatisfiesCH K S`
over `{β ∈ 𝔽₂^s | β ≠ 0}`. -/
theorem satisfiesCH_iff_clause_sum {ι : Type*} [Fintype ι] {s : ℕ}
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    {κ : (Fin s → ZMod 2) → (Fin 3 → ZMod 2)} (hinj : Function.Injective S.col)
    (hne : ∀ j : ι, S.col j ≠ 0) (hκ : ∀ j : ι, κ (S.col j) = K.col j) :
    SatisfiesCH K S ↔
      ∀ T : Finset (Fin 3 ⊕ Fin s), T.Nonempty → T.card ≤ 3 →
        (∑ β ∈ Finset.univ.filter (fun β : Fin s → ZMod 2 ↦ β ≠ 0),
          colIndicator S β *
            subsetMonomial (T.preimage Sum.inr Sum.inr_injective.injOn) β *
            subsetMonomial (T.preimage Sum.inl Sum.inl_injective.injOn) (κ β)) =
          if T = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ then 1 else 0 := by
  rw [satisfiesCH_iff_colIndicator_dotProduct hinj]
  simp_rw [← colIndicator_fromRows_dotProduct_eq_clause_sum hinj hne hκ]

/-- The cubic logical monomial `x₁ x₂ x₃ = z 0 * z 1 * z 2` on `𝔽₂^{3 + s}`
(`\label{lem:exp-coset}`). -/
def k3Monomial {s : ℕ} (z : Fin (3 + s) → ZMod 2) : ZMod 2 :=
  z 0 * z 1 * z 2

theorem k3Monomial_def {s : ℕ} (z : Fin (3 + s) → ZMod 2) :
    k3Monomial z = z 0 * z 1 * z 2 := by rfl

@[simp]
theorem k3Monomial_apply {s : ℕ} (z : Fin (3 + s) → ZMod 2) :
    k3Monomial z = z 0 * z 1 * z 2 := by rfl

/-- Explicit special coset representative `χ_{G,0}(x, y) = ∏_{l=1}^s y_l` on `𝔽₂^{3 + s}`
(`\label{lem:exp-coset}`). -/
def specialCosetRep (s : ℕ) (z : Fin (3 + s) → ZMod 2) : ZMod 2 :=
  ∏ l : Fin s, z (Fin.natAdd 3 l)

theorem specialCosetRep_def (s : ℕ) (z : Fin (3 + s) → ZMod 2) :
    specialCosetRep s z = ∏ l : Fin s, z (Fin.natAdd 3 l) := by rfl

@[simp]
theorem specialCosetRep_apply (s : ℕ) (z : Fin (3 + s) → ZMod 2) :
    specialCosetRep s z = ∏ l : Fin s, z (Fin.natAdd 3 l) := by rfl

private theorem val_zero_one_two (s : ℕ) :
    (0 : Fin (3 + s)).val = 0 ∧ (1 : Fin (3 + s)).val = 1 ∧ (2 : Fin (3 + s)).val = 2 := by
  refine ⟨rfl, ?_, ?_⟩
  · change 1 % (3 + s) = 1; exact Nat.mod_eq_of_lt (by omega)
  · change 2 % (3 + s) = 2; exact Nat.mod_eq_of_lt (by omega)

private theorem subsetMonomial_k3Set_eq_k3Monomial (s : ℕ) :
    subsetMonomial ({0, 1, 2} : Finset (Fin (3 + s))) = k3Monomial (s := s) := by
  obtain ⟨hv0, hv1, hv2⟩ := val_zero_one_two s
  have h01 : (0 : Fin (3 + s)) ≠ 1 := fun h ↦ by have := congr_arg Fin.val h; omega
  have h02 : (0 : Fin (3 + s)) ≠ 2 := fun h ↦ by have := congr_arg Fin.val h; omega
  have h12 : (1 : Fin (3 + s)) ≠ 2 := fun h ↦ by have := congr_arg Fin.val h; omega
  ext z
  rw [subsetMonomial_apply, Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12,
    ← mul_assoc, k3Monomial_apply]

private theorem mem_reedMullerCode_sub_four_of_ortho {s : ℕ}
    {w : (Fin (3 + s) → ZMod 2) → ZMod 2}
    (hortho : ∀ T : Finset (Fin (3 + s)), T.card ≤ 3 → w ⬝ᵥ subsetMonomial T = 0) :
    w ∈ TauCeti.reedMullerCode (ZMod 2) ((3 + s : ℤ) - 4) (3 + s) := by
  have hcardF : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hdual : Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) 3 (3 + s)) =
      TauCeti.reedMullerCode (ZMod 2) ((3 + s : ℤ) - 4) (3 + s) := by
    rw [TauCeti.euclideanDual_reedMullerCode, hcardF]
    congr 1; omega
  rw [← hdual, TauCeti.reedMullerCode_def, Submodule.mem_euclideanDual_span]
  rintro _ ⟨d, hd, rfl⟩
  rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff, hcardF] at hd
  set T : Finset (Fin (3 + s)) := Finset.univ.filter (fun r ↦ d r = 1)
  have hmon : TauCeti.monomialFun (ZMod 2) d = subsetMonomial T := by
    ext z; rw [TauCeti.monomialFun_apply, subsetMonomial_apply, Finset.prod_filter]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hdr : d r < 2 := hd.1 r
    rcases (by omega : d r = 0 ∨ d r = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hTcard : T.card ≤ 3 := by
    have hsum : (∑ r : Fin (3 + s), (d r : ℤ)) = (T.card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hdr : d r < 2 := hd.1 r
      rcases (by omega : d r = 0 ∨ d r = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hle : (T.card : ℤ) ≤ 3 := hsum ▸ hd.2
    omega
  rw [hmon, dotProduct_comm]
  exact hortho T hTcard

/-- **Lemma 3.2** (`\label{lem:exp-coset}`, `\label{eq:exp-fullcoset}`): Reed–Muller coset
membership of the column indicator `χ_G` of `G = [K; S]` on `𝔽₂^{3 + s}`. -/
theorem colIndicator_sub_cosetRep_mem_reedMullerCode {ι : Type*} [Fintype ι] {s : ℕ}
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    {χ₀ : (Fin (3 + s) → ZMod 2) → ZMod 2}
    (hinjG : Function.Injective ((Matrix.fromRows K S).submatrix finSumFinEquiv.symm id).col)
    (hCH : SatisfiesCH K S) (hk3 : χ₀ ⬝ᵥ k3Monomial = 1)
    (hortho : ∀ T : Finset (Fin (3 + s)), T.card ≤ 3 → T ≠ {0, 1, 2} →
      χ₀ ⬝ᵥ subsetMonomial T = 0) :
    let G := (Matrix.fromRows K S).submatrix finSumFinEquiv.symm id
    colIndicator G - χ₀ - (Fintype.card ι : ZMod 2) • originIndicator (3 + s) ∈
      TauCeti.reedMullerCode (ZMod 2) ((3 + s : ℤ) - 4) (3 + s) := by
  intro G
  obtain ⟨hv0, hv1, hv2⟩ := val_zero_one_two s
  have hinj_sum : Function.Injective (Matrix.fromRows K S).col := by
    intro i j hij; apply hinjG; ext r; exact congr_fun hij (finSumFinEquiv.symm r)
  have hbridge := (satisfiesCH_iff_fromRows_dotProduct hinj_sum).mp hCH
  refine mem_reedMullerCode_sub_four_of_ortho fun T hTle ↦ ?_
  rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  by_cases hT0 : T = ∅
  · subst hT0
    have h1 : subsetMonomial (∅ : Finset (Fin (3 + s))) =
        (1 : (Fin (3 + s) → ZMod 2) → ZMod 2) := by ext z; simp
    have hne : (∅ : Finset (Fin (3 + s))) ≠ {0, 1, 2} := by
      intro h; have hm := Finset.mem_insert_self (0 : Fin (3 + s)) {1, 2}
      rw [← h] at hm; exact Finset.notMem_empty 0 hm
    rw [hortho ∅ (by simp) hne, h1, TauCeti.dotProduct_one_eq_hammingNorm,
      hammingNorm_colIndicator hinjG, dotProduct_originIndicator_one, mul_one, sub_zero, sub_self]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0
    rw [dotProduct_originIndicator_subsetMonomial hTne, mul_zero, sub_zero]
    set T' : Finset (Fin 3 ⊕ Fin s) := T.map finSumFinEquiv.symm.toEmbedding
    have hG_eq : colIndicator G ⬝ᵥ subsetMonomial T =
        colIndicator (Matrix.fromRows K S) ⬝ᵥ subsetMonomial T' := by
      rw [dotProduct_colIndicator_eq_sum_col hinjG, dotProduct_colIndicator_eq_sum_col hinj_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [T', subsetMonomial_apply, Finset.prod_map]
    have hsum_k3 : ∀ r : Fin (3 + s),
        (∃ i : Fin 3, Sum.inl i = finSumFinEquiv.symm r) ↔ r ∈ ({0, 1, 2} : Finset (Fin (3 + s))) :=
      by
      intro r
      constructor
      · rintro ⟨i, hi⟩
        have hreq : r = Fin.castAdd s i := by
          have := congr_arg finSumFinEquiv hi
          simpa [finSumFinEquiv_apply_left] using this.symm
        have hval : r.val = i.val := by rw [hreq, Fin.val_castAdd]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hv0, hv1, hv2]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · refine ⟨0, finSumFinEquiv.injective ?_⟩
          rw [finSumFinEquiv_apply_left, Equiv.apply_symm_apply]; exact Fin.ext hv0.symm
        · refine ⟨1, finSumFinEquiv.injective ?_⟩
          rw [finSumFinEquiv_apply_left, Equiv.apply_symm_apply]; exact Fin.ext hv1.symm
        · refine ⟨2, finSumFinEquiv.injective ?_⟩
          rw [finSumFinEquiv_apply_left, Equiv.apply_symm_apply]; exact Fin.ext hv2.symm
    have hT'K3 : T' = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ↔ T = {0, 1, 2} := by
      constructor
      · intro h
        ext r
        have hr := Finset.ext_iff.mp h (finSumFinEquiv.symm r)
        have hmemT' : finSumFinEquiv.symm r ∈ T' ↔ r ∈ T := by simp [T']
        rw [hmemT'] at hr
        exact hr.trans (by simpa using hsum_k3 r)
      · rintro rfl
        ext x
        obtain ⟨r, rfl⟩ := finSumFinEquiv.symm.surjective x
        have hmemT' : finSumFinEquiv.symm r ∈
            Finset.map finSumFinEquiv.symm.toEmbedding {0, 1, 2} ↔
            r ∈ ({0, 1, 2} : Finset (Fin (3 + s))) := by simp
        simp only [T', hmemT', Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
          true_and]
        exact (hsum_k3 r).symm
    rw [hG_eq, hbridge T' (by simpa [T'] using hTne) (by simpa [T'] using hTle)]
    by_cases hTK3 : T = {0, 1, 2}
    · have hT'eq := hT'K3.mpr hTK3
      simp only [hT'eq, ↓reduceIte, hTK3, subsetMonomial_k3Set_eq_k3Monomial, hk3, sub_self]
    · have hT'ne := mt hT'K3.mp hTK3
      simp only [hT'ne, ↓reduceIte, hortho T hTle hTK3, sub_self]

/-- **Lemma 3.2** (coset independence, `\label{lem:exp-coset}`): any two admissible coset
representatives `χ₀, χ₀'` differ by an element of `RM((3 + s : ℤ) - 4, 3 + s)`. -/
theorem cosetRep_sub_mem_reedMullerCode {s : ℕ}
    {χ₀ χ₀' : (Fin (3 + s) → ZMod 2) → ZMod 2}
    (hk3 : χ₀ ⬝ᵥ k3Monomial = 1)
    (hortho : ∀ T : Finset (Fin (3 + s)), T.card ≤ 3 → T ≠ {0, 1, 2} →
      χ₀ ⬝ᵥ subsetMonomial T = 0)
    (hk3' : χ₀' ⬝ᵥ k3Monomial = 1)
    (hortho' : ∀ T : Finset (Fin (3 + s)), T.card ≤ 3 → T ≠ {0, 1, 2} →
      χ₀' ⬝ᵥ subsetMonomial T = 0) :
    χ₀ - χ₀' ∈ TauCeti.reedMullerCode (ZMod 2) ((3 + s : ℤ) - 4) (3 + s) := by
  refine mem_reedMullerCode_sub_four_of_ortho fun T hTle ↦ ?_
  rw [sub_dotProduct]
  by_cases hTK3 : T = {0, 1, 2}
  · rw [hTK3, subsetMonomial_k3Set_eq_k3Monomial, hk3, hk3', sub_self]
  · rw [hortho T hTle hTK3, hortho' T hTle hTK3, sub_self]

private theorem fin_add_cases_eq {a b : ℕ} (r : Fin (a + b)) :
    (∃ i : Fin a, r = Fin.castAdd b i) ∨ (∃ l : Fin b, r = Fin.natAdd a l) := by
  by_cases hr : r.val < a
  · exact Or.inl ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨r.val - a, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Admissibility of the explicit special solution `χ_{G,0}(x, y) = ∏_{l=1}^s y_l`
(`\label{lem:exp-coset}`). -/
theorem specialCosetRep_dotProduct_subsetMonomial {s : ℕ} (T : Finset (Fin (3 + s)))
    (hTle : T.card ≤ 3) :
    specialCosetRep s ⬝ᵥ subsetMonomial T = if T = {0, 1, 2} then 1 else 0 := by
  obtain ⟨hv0, hv1, hv2⟩ := val_zero_one_two s
  let hequiv : ((Fin 3 → ZMod 2) × (Fin s → ZMod 2)) ≃ (Fin (3 + s) → ZMod 2) :=
    { toFun := fun p ↦ Fin.append p.1 p.2
      invFun := fun z ↦ (fun i ↦ z (Fin.castAdd s i), fun l ↦ z (Fin.natAdd 3 l))
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      right_inv := fun z ↦ by
        ext r; rcases fin_add_cases_eq r with ⟨i, rfl⟩ | ⟨l, rfl⟩ <;> simp }
  simp only [dotProduct]
  rw [← Equiv.sum_comp hequiv, Fintype.sum_prod_type]
  have hy_only_one : ∀ x : Fin 3 → ZMod 2,
      (∑ y : Fin s → ZMod 2,
        specialCosetRep s (Fin.append x y) * subsetMonomial T (Fin.append x y)) =
      subsetMonomial T (Fin.append x 1) := by
    intro x
    rw [Finset.sum_eq_single 1]
    · simp [specialCosetRep_apply]
    · intro y _ hy1
      have h0 : specialCosetRep s (Fin.append x y) = 0 := by
        obtain ⟨l, hl⟩ := Function.ne_iff.mp hy1
        rw [specialCosetRep_apply]
        have hb : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hb (y l) hl])
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ 1) h
  change (∑ x : Fin 3 → ZMod 2, ∑ y : Fin s → ZMod 2,
      specialCosetRep s (Fin.append x y) * subsetMonomial T (Fin.append x y)) = _
  simp_rw [hy_only_one]
  set TK : Finset (Fin 3) := T.preimage (Fin.castAdd s) (Fin.castAdd_injective 3 s).injOn
  set TS : Finset (Fin s) := T.preimage (Fin.natAdd 3) (Fin.natAdd_injective s 3).injOn
  have hT_split : T = TK.map ⟨Fin.castAdd s, Fin.castAdd_injective 3 s⟩ ∪
      TS.map ⟨Fin.natAdd 3, Fin.natAdd_injective s 3⟩ := by
    ext r
    rcases fin_add_cases_eq r with ⟨i, rfl⟩ | ⟨l, rfl⟩ <;>
      { simp only [TK, TS, Finset.mem_union, Finset.mem_map, Finset.mem_preimage,
          Function.Embedding.coeFn_mk]
        exact ⟨fun h ↦ by grind, fun h ↦ by grind⟩ }
  have hdisj : Disjoint (TK.map ⟨Fin.castAdd s, Fin.castAdd_injective 3 s⟩)
      (TS.map ⟨Fin.natAdd 3, Fin.natAdd_injective s 3⟩) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨i, _, rfl⟩; rcases h2 with ⟨l, _, h⟩
    have hv := congr_arg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  have hsub_app : ∀ x : Fin 3 → ZMod 2, subsetMonomial T (Fin.append x 1) = ∏ i ∈ TK, x i := by
    intro x; rw [subsetMonomial_apply, hT_split, Finset.prod_union hdisj, Finset.prod_map,
      Finset.prod_map]
    simp
  simp_rw [hsub_app]
  have h3sum : ∀ U : Finset (Fin 3),
      (∑ x : Fin 3 → ZMod 2, ∏ i ∈ U, x i) = if U = Finset.univ then 1 else 0 := by decide
  rw [h3sum TK]
  have hiff : TK = Finset.univ ↔ T = {0, 1, 2} := by
    constructor
    · intro hTKu
      have hcard : T.card = TK.card + TS.card := by
        rw [hT_split, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      have hTKc : TK.card = 3 := by rw [hTKu]; simp
      have hTS0 : TS = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hT_split, hTKu, hTS0, Finset.map_empty, Finset.union_empty]
      ext r; simp only [Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; simp only [Fin.ext_iff, hv0, hv1, hv2, Fin.val_castAdd]; omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, Fin.ext hv0.symm⟩
        · exact ⟨1, Fin.ext hv1.symm⟩
        · exact ⟨2, Fin.ext hv2.symm⟩
    · rintro rfl
      ext i; simp only [TK, Finset.mem_preimage, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_univ, iff_true, Fin.ext_iff, Fin.val_castAdd, hv0, hv1, hv2]
      omega
  simp [hiff]

/-- **Lemma 3.2** (even-length specialization and exact degree `s`, `\label{eq:exp-fullcoset}`):
when `Even (Fintype.card ι)`, `χ_G - ∏_l y_l ∈ RM((s : ℤ) - 1, 3 + s)` and `χ_G` has exact
degree `s` (`χ_G ∈ RM(s, 3 + s) \ RM((s : ℤ) - 1, 3 + s)`). -/
theorem colIndicator_mem_reedMullerCode_exact {ι : Type*} [Fintype ι] {s : ℕ}
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    (heven : Even (Fintype.card ι))
    (hinjG : Function.Injective ((Matrix.fromRows K S).submatrix finSumFinEquiv.symm id).col)
    (hCH : SatisfiesCH K S) :
    let G := (Matrix.fromRows K S).submatrix finSumFinEquiv.symm id
    colIndicator G - specialCosetRep s ∈
        TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 1) (3 + s) ∧
      colIndicator G ∈ TauCeti.reedMullerCode (ZMod 2) (s : ℤ) (3 + s) ∧
      colIndicator G ∉ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 1) (3 + s) := by
  intro G
  have hk3 : specialCosetRep s ⬝ᵥ k3Monomial = 1 := by
    rw [← subsetMonomial_k3Set_eq_k3Monomial]
    have hle : ({0, 1, 2} : Finset (Fin (3 + s))).card ≤ 3 := by grind
    simpa using specialCosetRep_dotProduct_subsetMonomial (s := s) {0, 1, 2} hle
  have hortho : ∀ T : Finset (Fin (3 + s)), T.card ≤ 3 → T ≠ {0, 1, 2} →
      specialCosetRep s ⬝ᵥ subsetMonomial T = 0 := by
    intro T hle hne
    rw [specialCosetRep_dotProduct_subsetMonomial T hle]
    simp [hne]
  have hcoset := colIndicator_sub_cosetRep_mem_reedMullerCode hinjG hCH hk3 hortho
  dsimp only at hcoset
  have hcard0 : (Fintype.card ι : ZMod 2) = 0 :=
    (natCast_zmod_two_eq_zero_iff_even (Fintype.card ι)).mpr heven
  have hsub : ((3 + s : ℤ) - 4) = (s : ℤ) - 1 := by omega
  rw [hcard0, zero_smul, sub_zero, hsub] at hcoset
  have hspec_mem : specialCosetRep s ∈ TauCeti.reedMullerCode (ZMod 2) (s : ℤ) (3 + s) := by
    set d : Fin (3 + s) → ℕ := fun r ↦ if 3 ≤ r.val then 1 else 0
    have hd_eq : specialCosetRep s = TauCeti.monomialFun (ZMod 2) d := by
      ext z; rw [TauCeti.monomialFun_apply, specialCosetRep_apply]
      have hsplit := Fin.prod_univ_add (M := ZMod 2) (a := 3) (b := s) (fun r ↦ z r ^ d r)
      rw [hsplit]
      have h1 : (∏ i : Fin 3, z (Fin.castAdd s i) ^ d (Fin.castAdd s i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [d, Nat.not_le.mpr i.isLt]
      have h2 : (∏ l : Fin s, z (Fin.natAdd 3 l) ^ d (Fin.natAdd 3 l)) =
          ∏ l : Fin s, z (Fin.natAdd 3 l) :=
        Finset.prod_congr rfl fun l _ ↦ by simp [d]
      rw [h1, h2, one_mul]
    rw [hd_eq]
    refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) ?_
    rw [Fin.sum_univ_add]
    have hs1 : (∑ i : Fin 3, d (Fin.castAdd s i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [d, Nat.not_le.mpr i.isLt]
    have hs2 : (∑ l : Fin s, d (Fin.natAdd 3 l)) = s := by simp [d]
    omega
  have hspec_not :
      specialCosetRep s ∉ TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 1) (3 + s) := by
    intro hmem
    have hdual : Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) 3 (3 + s)) =
        TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 1) (3 + s) := by
      rw [TauCeti.euclideanDual_reedMullerCode, ZMod.card 2]
      congr 1; omega
    rw [← hdual, Submodule.mem_euclideanDual] at hmem
    have hk3_mem : (k3Monomial : (Fin (3 + s) → ZMod 2) → ZMod 2) ∈
        TauCeti.reedMullerCode (ZMod 2) 3 (3 + s) := by
      set d0 : Fin (3 + s) → ℕ := fun r ↦ if r.val < 3 then 1 else 0
      have hd0 : (k3Monomial : (Fin (3 + s) → ZMod 2) → ZMod 2) =
          TauCeti.monomialFun (ZMod 2) d0 := by
        ext z; rw [TauCeti.monomialFun_apply, Fin.prod_univ_add]
        obtain ⟨hv0, hv1, hv2⟩ := val_zero_one_two s
        have h1 : (∏ i : Fin 3, z (Fin.castAdd s i) ^ d0 (Fin.castAdd s i)) =
            k3Monomial z := by
          have hc0 : Fin.castAdd s (0 : Fin 3) = 0 := Fin.ext hv0.symm
          have hc1 : Fin.castAdd s (1 : Fin 3) = 1 := Fin.ext hv1.symm
          have hc2 : Fin.castAdd s (2 : Fin 3) = 2 := Fin.ext hv2.symm
          simp [d0, Fin.prod_univ_three, k3Monomial_apply, hc0, hc1, hc2]
        have h2 : (∏ l : Fin s, z (Fin.natAdd 3 l) ^ d0 (Fin.natAdd 3 l)) = 1 :=
          Finset.prod_eq_one fun l _ ↦ by simp [d0]
        rw [h1, h2, mul_one]
      rw [hd0]
      refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (r := 3) ?_
      rw [Fin.sum_univ_add]
      have hs1 : (∑ i : Fin 3, d0 (Fin.castAdd s i)) = 3 := by simp [d0]
      have hs2 : (∑ l : Fin s, d0 (Fin.natAdd 3 l)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [d0]
      omega
    have hzero := hmem k3Monomial hk3_mem
    rw [dotProduct_comm, hk3] at hzero
    exact one_ne_zero hzero
  refine ⟨hcoset, ?_, ?_⟩
  · have hsub_le : TauCeti.reedMullerCode (ZMod 2) ((s : ℤ) - 1) (3 + s) ≤
        TauCeti.reedMullerCode (ZMod 2) (s : ℤ) (3 + s) :=
      TauCeti.reedMullerCode_mono (ZMod 2) (by omega) (3 + s)
    have hadd := Submodule.add_mem _ (hsub_le hcoset) hspec_mem
    simpa using hadd
  · intro hG_low
    have hdiff := Submodule.sub_mem _ hG_low hcoset
    have heq : colIndicator G - (colIndicator G - specialCosetRep s) = specialCosetRep s := by
      abel
    rw [heq] at hdiff
    exact hspec_not hdiff

/-- **Graph indicator formula** (`\label{eq:exp-graphind}`): for `G = [K; S]` on `𝔽₂^{3 + s}` and
any label map `κ` with `κ(S.col j) = K.col j`,
`χ_G(x, β) = χ_S(β) ∏_{i=1}^3 (1 + x_i + κ_i(β))`. -/
theorem colIndicator_stacked_append {ι : Type*} {s : ℕ}
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix (Fin s) ι (ZMod 2)}
    {κ : (Fin s → ZMod 2) → (Fin 3 → ZMod 2)} (hκ : ∀ j : ι, κ (S.col j) = K.col j)
    (x : Fin 3 → ZMod 2) (β : Fin s → ZMod 2) :
    colIndicator ((Matrix.fromRows K S).submatrix finSumFinEquiv.symm id) (Fin.append x β) =
      colIndicator S β * ∏ i : Fin 3, (1 + x i + κ β i) := by
  set G := (Matrix.fromRows K S).submatrix finSumFinEquiv.symm id
  have hprod_eq : (∏ i : Fin 3, (1 + x i + κ β i)) = if x = κ β then 1 else 0 := by
    have h3 : ∀ u v : Fin 3 → ZMod 2,
        (∏ i : Fin 3, (1 + u i + v i)) = if u = v then 1 else 0 := by decide
    exact h3 x (κ β)
  rw [hprod_eq]
  have hrange : Fin.append x β ∈ Set.range G.col ↔ β ∈ Set.range S.col ∧ x = κ β := by
    constructor
    · rintro ⟨j, hj⟩
      have hβ : S.col j = β := by
        ext l
        have := congr_fun hj (Fin.natAdd 3 l)
        simpa [G, Matrix.col_apply, finSumFinEquiv_symm_apply_natAdd] using this
      have hx : K.col j = x := by
        ext i
        have := congr_fun hj (Fin.castAdd s i)
        simpa [G, Matrix.col_apply, finSumFinEquiv_symm_apply_castAdd] using this
      exact ⟨⟨j, hβ⟩, hx.symm.trans ((hκ j).symm.trans (congr_arg κ hβ))⟩
    · rintro ⟨⟨j, rfl⟩, rfl⟩
      refine ⟨j, ?_⟩
      ext r
      rcases fin_add_cases_eq r with ⟨i, rfl⟩ | ⟨l, rfl⟩
      · simp [G, Matrix.col_apply, finSumFinEquiv_symm_apply_castAdd, hκ j]
      · simp [G, Matrix.col_apply, finSumFinEquiv_symm_apply_natAdd]
  by_cases hβ : β ∈ Set.range S.col
  · rw [colIndicator_eq_one_iff.mpr hβ, one_mul]
    by_cases hx : x = κ β
    · subst hx
      simp only [↓reduceIte, colIndicator_eq_one_iff]
      exact hrange.mpr ⟨hβ, rfl⟩
    · simp only [hx, ↓reduceIte, colIndicator_eq_zero_iff]
      exact fun h ↦ hx (hrange.mp h).2
  · rw [colIndicator_eq_zero_iff.mpr hβ, zero_mul, colIndicator_eq_zero_iff]
    exact fun h ↦ hβ (hrange.mp h).1

/-- **Subspace-complement column indicator** (`\label{eq:exp-chiS}`):
`χ_{S}(u, w) = 1 - δ₀(w) = 1 - ∏_{l=1}^q (1 + w_l)`. -/
theorem colIndicator_subspaceComplementBlockMatrix (p q : ℕ)
    (u : Fin p → ZMod 2) (w : Fin q → ZMod 2) :
    colIndicator (subspaceComplementBlockMatrix p q) (Fin.append u w) =
      1 - originIndicator q w := by
  have hrange : Fin.append u w ∈ Set.range (subspaceComplementBlockMatrix p q).col ↔ w ≠ 0 := by
    constructor
    · rintro ⟨c, hc⟩ hw0
      apply c.1.2
      ext l
      have h := congr_fun hc (Fin.natAdd p l)
      simpa [Matrix.col_apply, hw0] using h
    · intro hw
      refine ⟨(⟨w, hw⟩, u), ?_⟩
      ext r
      rcases fin_add_cases_eq r with ⟨i, rfl⟩ | ⟨l, rfl⟩ <;> simp [Matrix.col_apply]
  by_cases hw : w = 0
  · subst hw
    rw [originIndicator_zero, sub_self, colIndicator_eq_zero_iff]
    simpa using hrange
  · rw [originIndicator_of_ne_zero hw, sub_zero, colIndicator_eq_one_iff]
    exact hrange.mpr hw

/-- **Worked Example (`FG48` column indicator, `\label{eq:exp-chiS}`)**: for `(p, q) = (4, 2)`,
`χ_{S_{FG48}}(u, w) = w₁ + w₂ + w₁ w₂`. -/
theorem colIndicator_fg48Matrix_append (u : Fin 4 → ZMod 2) (w : Fin 2 → ZMod 2) :
    colIndicator fg48Matrix (Fin.append u w) = w 0 + w 1 + w 0 * w 1 := by
  rw [fg48Matrix_def, colIndicator_subspaceComplementBlockMatrix, originIndicator_apply,
    Fin.prod_univ_two]
  have h2 : ∀ a b : ZMod 2, 1 - (1 + a) * (1 + b) = a + b + a * b := by decide
  exact h2 (w 0) (w 1)

end Papers.arxiv_2610_09341
