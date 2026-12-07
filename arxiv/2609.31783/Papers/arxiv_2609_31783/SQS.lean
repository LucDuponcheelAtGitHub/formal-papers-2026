module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Alesandroni, Christopher Chin, and Noah Ripke, "Characterizing Steiner systems via
Betti numbers of monomial ideals", arXiv:2609.31783v1 (arXiv:2609.31783v1),
https://arxiv.org/abs/2609.31783v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_31783.Defs

/-!
# Characterization of Steiner Quadruple Systems via Shadow Ideals

Combinatorial double-counting bounds and commutative-algebraic total Betti number characterizations
for Steiner quadruple systems `S(3, 4, n)` (`SQS(n)`) via `2`-shadow designs and `2`-shadow
monomial ideals, formalizing Section 4 of Guillermo Alesandroni, Christopher Chin, and Noah Ripke,
*Characterizing Steiner systems via Betti numbers of monomial ideals* (`arXiv:2609.31783`), together
with reusable `(t, k)` uncovered, excess, and private subset double-counting inequalities used for
higher Steiner systems `S(t, k, n)`.

We establish:
1. The concrete `2`-shadow design and `2`-shadow ideal example on `Fin 6` for
   `B = {{0, 1, 2}, {1, 2, 5}}`.
2. Cover-freeness of the `(t - 1)`-shadow design `shadowDesign (t - 1) B`, strict block-count lower
   bound `k.choose (t - 1) < #B` for `1 ≤ t ≤ k < n`, and total Betti number formulas for
   `shadowIdeal K (t - 1) B` of any Steiner system `S(t, k, n)`.
3. Existence of a private `2`-subset in any block `m ∈ B` sharing `3` points with another block
   `m' ∈ B` when `B` is `4`-uniform and `shadowDesign 2 B` is `4`-cover-free.
4. General `(t, k)` double-counting identities and bounds relating `uncoveredCount`,
   `excessCount`, and `privateCount`, culminating in `steinerBound_of_private_excess_uncovered`.
5. The sharp upper bound `4 * #B ≤ n.choose 3` and equality characterization of `S(3, 4, n)` for
   `4`-uniform block families on `Fin n` (`n > 10`) with `4`-cover-free `2`-shadow design, and the
   bidirectional total Betti characterization of `S(3, 4, n)` via `shadowIdeal K 2 B` in degrees
   `0 ≤ i ≤ 5`.
6. The affine boolean quadruple system `boolQuadBlocks d` (`AG(d, 2)`) as a `3`-`(2 ^ d, 4, 1)`
   design (nonempty for `2 ≤ d`), specialized to `d = 4` (`fin16BoolQuadBlocks`) as a concrete
   `140`-block `S(3, 4, 16)` witness satisfying `10 < 16` and all Betti number identities.

## Main declarations

* `Papers.arxiv_2609_31783.example_shadowDesign_finSix_eq`,
  `Papers.arxiv_2609_31783.example_shadowDesign_finSix`: concrete `2`-shadow design and `2`-shadow
  ideal total Betti numbers on `Fin 6`.
* `Papers.arxiv_2609_31783.shadowDesign_isCoverFree_of_isSteinerSystem`,
  `Papers.arxiv_2609_31783.IsSteinerSystem.choose_lt_card`,
  `Papers.arxiv_2609_31783.proposition2'_of_le`, `Papers.arxiv_2609_31783.proposition2'`,
  `Papers.arxiv_2609_31783.proposition2'_card`: `(k.choose (t - 1) - 1)` cover-freeness,
  block-count lower bound, and total Betti formulas for `(t - 1)`-shadow ideals of Steiner
  systems.
* `Papers.arxiv_2609_31783.lemma3'`: existence of a private `2`-subset when `shadowDesign 2 B` is
  `4`-cover-free and two `4`-blocks intersect in `3` points.
* `Papers.arxiv_2609_31783.uncoveredCount`, `Papers.arxiv_2609_31783.excessCount`,
  `Papers.arxiv_2609_31783.privateCount`,
  `Papers.arxiv_2609_31783.card_mul_choose_add_uncoveredCount`,
  `Papers.arxiv_2609_31783.excessCount_le_privateCount_mul`,
  `Papers.arxiv_2609_31783.privateCount_mul_sub_le_mul_uncoveredCount`,
  `Papers.arxiv_2609_31783.steinerBound_of_excessCount_le`,
  `Papers.arxiv_2609_31783.steinerBound_of_private_excess_uncovered`: reusable `(t, k)`
  double-counting API.
* `Papers.arxiv_2609_31783.theorem4'`, `Papers.arxiv_2609_31783.theorem4'_rat`: block-count upper
  bound and equality characterization of `S(3, 4, n)` for `n > 10` under `4`-cover-freeness of
  `shadowDesign 2 B`.
* `Papers.arxiv_2609_31783.corollary5'`, `Papers.arxiv_2609_31783.corollary5'_mul`,
  `Papers.arxiv_2609_31783.corollary5'_rat`: total Betti number characterizations of `S(3, 4, n)`
  for `n > 10`.
* `Papers.arxiv_2609_31783.boolQuadBlocks`, `Papers.arxiv_2609_31783.isTDesign_boolQuadBlocks`,
  `Papers.arxiv_2609_31783.boolQuadBlocks_nonempty`,
  `Papers.arxiv_2609_31783.fin16BoolQuadBlocks`,
  `Papers.arxiv_2609_31783.witness_sqs16_corollary5'`: algebraic `AG(d, 2)` construction and
  concrete `140`-block `S(3, 4, 16)` witness.

## Source correspondence

* `main.tex`:
  - Section 4, shadow design and shadow ideal example (lines 363–366):
    `Papers.arxiv_2609_31783.example_shadowDesign_finSix_eq`,
    `Papers.arxiv_2609_31783.example_shadowDesign_finSix`.
  - Section 4, `\label{Prop 2'}` (lines 370–376):
    `Papers.arxiv_2609_31783.shadowDesign_isCoverFree_of_isSteinerSystem`,
    `Papers.arxiv_2609_31783.IsSteinerSystem.choose_lt_card`,
    `Papers.arxiv_2609_31783.proposition2'_of_le`, `Papers.arxiv_2609_31783.proposition2'`,
    `Papers.arxiv_2609_31783.proposition2'_card`.
  - Section 4, `\label{Lemma 3'}` (lines 378–380): `Papers.arxiv_2609_31783.lemma3'`.
  - Section 4, `\label{Th 4'}` (lines 385–416): `Papers.arxiv_2609_31783.uncoveredCount`,
    `Papers.arxiv_2609_31783.uncoveredCount_def`, `Papers.arxiv_2609_31783.uncoveredCount_eq`,
    `Papers.arxiv_2609_31783.excessCount`, `Papers.arxiv_2609_31783.excessCount_def`,
    `Papers.arxiv_2609_31783.excessCount_eq`, `Papers.arxiv_2609_31783.privateCount`,
    `Papers.arxiv_2609_31783.privateCount_def`, `Papers.arxiv_2609_31783.privateCount_eq`,
    `Papers.arxiv_2609_31783.card_mul_choose_add_uncoveredCount`,
    `Papers.arxiv_2609_31783.excessCount_le_privateCount_mul`,
    `Papers.arxiv_2609_31783.privateCount_mul_sub_le_mul_uncoveredCount`,
    `Papers.arxiv_2609_31783.steinerBound_of_excessCount_le`,
    `Papers.arxiv_2609_31783.steinerBound_of_private_excess_uncovered`,
    `Papers.arxiv_2609_31783.theorem4'`, `Papers.arxiv_2609_31783.theorem4'_rat`.
  - Section 4, `\label{Cor 5'}` (lines 418–424): `Papers.arxiv_2609_31783.corollary5'`,
    `Papers.arxiv_2609_31783.corollary5'_mul`, `Papers.arxiv_2609_31783.corollary5'_rat`,
    `Papers.arxiv_2609_31783.boolQuadBlocks`, `Papers.arxiv_2609_31783.boolQuadBlocks_def`,
    `Papers.arxiv_2609_31783.isTDesign_boolQuadBlocks`,
    `Papers.arxiv_2609_31783.boolQuadBlocks_nonempty`,
    `fin16BoolQuadBlocks`, `fin16BoolQuadBlocks_def`,
    `Papers.arxiv_2609_31783.witness_sqs16_corollary5'`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_31783

/-! ### 1. Shadow design and shadow ideal example on `Fin 6` -/

section ShadowExample

/-- Explicit evaluation of the `2`-shadow design of `{{0, 1, 2}, {1, 2, 5}}` on `Fin 6`. -/
theorem example_shadowDesign_finSix_eq :
    shadowDesign 2 ({{0, 1, 2}, {1, 2, 5}} : Finset (Finset (Fin 6))) =
      {{{0, 1}, {1, 2}, {0, 2}}, {{1, 2}, {2, 5}, {1, 5}}} := by
  rw [shadowDesign_eq]
  decide

/-- Concrete properties of the `2`-shadow design and `2`-shadow ideal over `ℚ` for
`B = {{0, 1, 2}, {1, 2, 5}}` on `Fin 6`: `#(shadowDesign 2 B) = 2`, every shadow block has
cardinality `3`, and the degree-`0` and degree-`1` total Betti numbers are `1` and `2`. -/
theorem example_shadowDesign_finSix :
    let B : Finset (Finset (Fin 6)) := {{0, 1, 2}, {1, 2, 5}}
    #(shadowDesign 2 B) = 2 ∧
      (∀ β ∈ shadowBlocks 2 B, #β = 3) ∧
      bettiNumber ℚ (shadowIdeal ℚ 2 B) 0 = 1 ∧
      bettiNumber ℚ (shadowIdeal ℚ 2 B) 1 = 2 := by
  let B : Finset (Finset (Fin 6)) := {{0, 1, 2}, {1, 2, 5}}
  have hk : ∀ m ∈ B, #m = 3 := by
    intro m hm
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> decide
  have hcardB : #B = 2 := Finset.card_pair (by decide)
  have hsd : #(shadowDesign 2 B) = 2 := by
    rw [card_shadowDesign_eq (by omega) (fun m hm ↦ by have := hk m hm; omega), hcardB]
  have hsb : ∀ β ∈ shadowBlocks 2 B, #β = 3 := shadowBlocks_card_eq hk
  have hcf : (shadowDesign (3 - 1) B).IsCoverFree 1 :=
    shadowDesign_isCoverFree_iff_shadowBlocks.mpr
      (isCoverFree_one_of_card_eq (by decide) (shadowBlocks_card_eq hk))
  have hbetti := (lemma5_shadowIdeal_forall (t := 3) (k := 3) (K := ℚ)
    (by omega) (by omega) hk 1).mp hcf
  have hb0 : bettiNumber ℚ (shadowIdeal ℚ 2 B) 0 = 1 := by
    simpa [hcardB] using hbetti 0 (by omega)
  have hb1 : bettiNumber ℚ (shadowIdeal ℚ 2 B) 1 = 2 := by
    simpa [hcardB] using hbetti 1 (by omega)
  exact ⟨hsd, hsb, hb0, hb1⟩

end ShadowExample

/-! ### 2. Shadow ideals of Steiner systems -/

section Proposition2'

private lemma isCoverFree_of_card_inter_le_one {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ : Finset (Finset α)} (hd : 1 ≤ d) (hunif : ∀ A ∈ ℱ, #A = d)
    (hinter : ∀ A ∈ ℱ, ∀ B ∈ ℱ, B ≠ A → #(A ∩ B) ≤ 1) :
    ℱ.IsCoverFree (d - 1) := by
  rw [Finset.isCoverFree_iff]
  refine ⟨fun A hA ↦ Finset.card_pos.mp (by have := hunif A hA; omega),
    fun A hA ℬ hℬ hcard hcov ↦ ?_⟩
  have hsub : A ⊆ ℬ.biUnion (fun B ↦ A ∩ B) := fun x hx ↦ by
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp (hcov hx)
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr ⟨hx, hxB⟩⟩
  have hle1 : #A ≤ ∑ B ∈ ℬ, #(A ∩ B) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle2 : ∑ B ∈ ℬ, #(A ∩ B) ≤ #ℬ := by
    calc
      ∑ B ∈ ℬ, #(A ∩ B) ≤ ∑ B ∈ ℬ, (1 : ℕ) := Finset.sum_le_sum fun B hB ↦ by
        have hmem := Finset.mem_erase.mp (hℬ hB)
        exact hinter A hA B hmem.2 hmem.1
      _ = #ℬ := by simp
  have hAcard : #A = d := hunif A hA
  omega

/-- For any Steiner system `S(t, k, n)` with `2 ≤ t ≤ k`, the `(t - 1)`-shadow design
`shadowDesign (t - 1) B` is `(k.choose (t - 1) - 1)`-cover-free. -/
theorem shadowDesign_isCoverFree_of_isSteinerSystem {n t k : ℕ}
    {B : Finset (Finset (Fin n))} (hB : IsSteinerSystem t k B) (ht : 2 ≤ t) (htk : t ≤ k) :
    (shadowDesign (t - 1) B).IsCoverFree (k.choose (t - 1) - 1) := by
  refine isCoverFree_of_card_inter_le_one (Nat.choose_pos (by omega)) (fun X hX ↦ ?_)
    (fun X hX Y hY hne ↦ ?_)
  · obtain ⟨m, hm, rfl⟩ := mem_shadowDesign_iff.mp hX
    rw [Finset.card_powersetCard, hB.card_block hm]
  · obtain ⟨m₁, hm₁, rfl⟩ := mem_shadowDesign_iff.mp hX
    obtain ⟨m₂, hm₂, rfl⟩ := mem_shadowDesign_iff.mp hY
    have hm_ne : m₁ ≠ m₂ := fun heq ↦ hne (heq ▸ rfl)
    have hinter_eq :
        m₁.powersetCard (t - 1) ∩ m₂.powersetCard (t - 1) =
          (m₁ ∩ m₂).powersetCard (t - 1) := by
      ext S
      simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_inter_iff]
      tauto
    rw [hinter_eq, Finset.card_powersetCard]
    have hlt : #(m₁ ∩ m₂) < t := hB.card_inter_lt hm₁ hm₂ hm_ne
    by_cases hlt' : #(m₁ ∩ m₂) < t - 1
    · rw [Nat.choose_eq_zero_of_lt hlt']
      omega
    · have heq_card : #(m₁ ∩ m₂) = t - 1 := by omega
      rw [heq_card, Nat.choose_self]

/-- In any Steiner system `S(t, k, n)` with `1 ≤ t ≤ k < n`, the number of blocks strictly
exceeds `k.choose (t - 1)`. -/
theorem IsSteinerSystem.choose_lt_card {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem t k B) (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k < n) :
    k.choose (t - 1) < #B := by
  have htn : t ≤ n := (htk.trans_lt hkn).le
  obtain ⟨m, hm⟩ := hB.isTDesign.nonempty htn
  have hm_card : #m = k := hB.card_block hm
  have hsdiff_pos : 0 < #((Finset.univ : Finset (Fin n)) \ m) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ m),
      Finset.card_univ, Fintype.card_fin, hm_card]
    omega
  obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp hsdiff_pos
  have hx_not_m : x ∉ m := (Finset.mem_sdiff.mp hx_mem).2
  have hex_block : ∀ e ∈ m.powersetCard (t - 1), ∃ m' ∈ B, m' ≠ m ∧ insert x e ⊆ m' := by
    intro e he
    obtain ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp he
    have hx_not_e : x ∉ e := fun h ↦ hx_not_m (he_sub h)
    have hins_card : #(insert x e) = t := by
      rw [Finset.card_insert_of_notMem hx_not_e, he_card]
      omega
    have hfilt_pos : 0 < #(B.filter (insert x e ⊆ ·)) := by
      rw [hB.card_filter_subset_eq hins_card]
      omega
    obtain ⟨m', hm'_filt⟩ := Finset.card_pos.mp hfilt_pos
    obtain ⟨hm'B, hins_sub⟩ := Finset.mem_filter.mp hm'_filt
    refine ⟨m', hm'B, ?_, hins_sub⟩
    intro heq
    exact hx_not_m (heq ▸ hins_sub (Finset.mem_insert_self x e))
  let extBlock : Finset (Fin n) → Finset (Fin n) :=
    fun e ↦ if h : ∃ m' ∈ B, m' ≠ m ∧ insert x e ⊆ m' then h.choose else m
  have hext : ∀ e ∈ m.powersetCard (t - 1),
      extBlock e ∈ B ∧ extBlock e ≠ m ∧ insert x e ⊆ extBlock e := by
    intro e he
    dsimp only [extBlock]
    split_ifs with h
    · exact h.choose_spec
    · exact False.elim (h (hex_block e he))
  have hinj : Set.InjOn extBlock (m.powersetCard (t - 1) : Set (Finset (Fin n))) := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨he₁_sub, he₁_card⟩ := Finset.mem_powersetCard.mp he₁
    obtain ⟨he₂_sub, he₂_card⟩ := Finset.mem_powersetCard.mp he₂
    obtain ⟨hm'B, hm'_ne, hins₁⟩ := hext e₁ he₁
    have hins₂ : insert x e₂ ⊆ extBlock e₁ := heq ▸ (hext e₂ he₂).2.2
    have hinter_lt : #(m ∩ extBlock e₁) < t := hB.card_inter_lt hm hm'B hm'_ne.symm
    have he₁_inter : e₁ ⊆ m ∩ extBlock e₁ :=
      Finset.subset_inter he₁_sub ((Finset.subset_insert x e₁).trans hins₁)
    have he₂_inter : e₂ ⊆ m ∩ extBlock e₁ :=
      Finset.subset_inter he₂_sub ((Finset.subset_insert x e₂).trans hins₂)
    have he₁_eq : e₁ = m ∩ extBlock e₁ :=
      Finset.eq_of_subset_of_card_le he₁_inter (by omega)
    have he₂_eq : e₂ = m ∩ extBlock e₁ :=
      Finset.eq_of_subset_of_card_le he₂_inter (by omega)
    exact he₁_eq.trans he₂_eq.symm
  have himg_sub : (m.powersetCard (t - 1)).image extBlock ⊆ B.erase m := by
    intro m' hm'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm'
    obtain ⟨hm'B, hm'_ne, _⟩ := hext e he
    exact Finset.mem_erase.mpr ⟨hm'_ne, hm'B⟩
  have hle_erase : k.choose (t - 1) ≤ #(B.erase m) := by
    calc
      k.choose (t - 1) = #(m.powersetCard (t - 1)) := by
        rw [Finset.card_powersetCard, hm_card]
      _ = #((m.powersetCard (t - 1)).image extBlock) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(B.erase m) := Finset.card_le_card himg_sub
  have herase_add : #(B.erase m) + 1 = #B := Finset.card_erase_add_one hm
  omega

/-- Block-cardinality form of the total Betti numbers of the `(t - 1)`-shadow ideal of a Steiner
system `S(t, k, n)` (`2 ≤ t ≤ k`): for `i ≤ k.choose (t - 1) - 1`,
`bettiNumber K (shadowIdeal K (t - 1) B) i = (#B).choose i`. -/
theorem proposition2'_card {n t k : ℕ} {K : Type*} [Field K]
    {B : Finset (Finset (Fin n))} (hB : IsSteinerSystem t k B)
    (ht : 2 ≤ t) (htk : t ≤ k) {i : ℕ} (hi : i ≤ k.choose (t - 1) - 1) :
    bettiNumber K (shadowIdeal K (t - 1) B) i = (#B).choose i :=
  (lemma5_shadowIdeal_forall ht htk (fun m hm ↦ hB.card_block (b := m) hm)
    (k.choose (t - 1) - 1)).mp
    (shadowDesign_isCoverFree_of_isSteinerSystem hB ht htk) i hi

/-- For any Steiner system `S(t, k, n)` with `2 ≤ t ≤ k`, `k.choose t ∣ n.choose t` and for every
`i ≤ k.choose (t - 1) - 1`, the `i`-th total Betti number of `shadowIdeal K (t - 1) B` equals
`(n.choose t / k.choose t).choose i`. -/
theorem proposition2'_of_le {n t k : ℕ} {K : Type*} [Field K]
    {B : Finset (Finset (Fin n))} (hB : IsSteinerSystem t k B) (ht : 2 ≤ t) (htk : t ≤ k) :
    k.choose t ∣ n.choose t ∧
      ∀ i ≤ k.choose (t - 1) - 1,
        bettiNumber K (shadowIdeal K (t - 1) B) i = (n.choose t / k.choose t).choose i :=
  ⟨hB.card_dvd, fun i hi ↦
    (proposition2'_card (i := i) hB ht htk hi).trans (by rw [hB.card_blocks htk])⟩

/-- For any Steiner system `S(t, k, n)` with `2 ≤ t < k < n`, `k.choose t ∣ n.choose t` and for
every `i ≤ k.choose (t - 1) - 1`, the `i`-th total Betti number of `shadowIdeal K (t - 1) B`
equals `(n.choose t / k.choose t).choose i`. -/
theorem proposition2' {n t k : ℕ} {K : Type*} [Field K]
    {B : Finset (Finset (Fin n))} (hB : IsSteinerSystem t k B)
    (ht : 2 ≤ t) (htk : t < k) (hkn : k < n) :
    k.choose t ∣ n.choose t ∧
      ∀ i ≤ k.choose (t - 1) - 1,
        bettiNumber K (shadowIdeal K (t - 1) B) i = (n.choose t / k.choose t).choose i := by
  have hlt_card : k.choose (t - 1) < #B := hB.choose_lt_card (by omega) htk.le hkn
  have hchoose_pos : 1 ≤ k.choose (t - 1) := Nat.choose_pos (by omega)
  have hr : (k.choose (t - 1) - 1) + 1 ≤ #B := by omega
  have hcf := shadowDesign_isCoverFree_of_isSteinerSystem hB ht htk.le
  refine ⟨hB.card_dvd, fun i hi ↦ ?_⟩
  rcases eq_or_lt_of_le hi with rfl | hi_lt
  · rw [← hB.card_blocks htk.le]
    exact (lemma5_shadowIdeal_of_le (K := K) ht htk.le
      (fun m hm ↦ hB.card_block (b := m) hm) hr).mp hcf
  · exact (proposition2'_of_le (K := K) hB ht htk.le).2 i hi_lt.le

end Proposition2'

/-! ### 3. Existence of private `2`-subsets under `4`-cover-freeness -/

section Lemma3'

/-- If `B` is a `4`-uniform block family on `V` whose `2`-shadow design `shadowDesign 2 B` is
`4`-cover-free, and `m, m' ∈ B` satisfy `#(m ∩ m') = 3`, then `m` contains a `2`-element subset
that is private in `B`. -/
theorem lemma3' {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    (hk : ∀ b ∈ B, #b = 4) (hcf : (shadowDesign 2 B).IsCoverFree 4)
    {m m' : Finset V} (hm : m ∈ B) (hm' : m' ∈ B) (hinter : #(m ∩ m') = 3) :
    ∃ e ⊆ m, #e = 2 ∧ IsPrivate B e := by
  classical
  by_contra hno
  push Not at hno
  have hm_ne : m' ≠ m := fun heq ↦ by
    rw [heq, Finset.inter_self, hk m hm] at hinter
    omega
  let I₂ : Finset (Finset V) := (m ∩ m').powersetCard 2
  have hI₂_sub : I₂ ⊆ m.powersetCard 2 := Finset.powersetCard_mono Finset.inter_subset_left
  have hI₂_card : #I₂ = 3 := by
    rw [Finset.card_powersetCard, hinter]
    decide
  have hm₂_card : #(m.powersetCard 2) = 6 := by
    rw [Finset.card_powersetCard, hk m hm]
    decide
  let D : Finset (Finset V) := m.powersetCard 2 \ I₂
  have hD_card : #D = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI₂_sub, hm₂_card, hI₂_card]
  have hex_other : ∀ e ∈ D, ∃ l ∈ B, l ≠ m ∧ e ⊆ l := fun e he ↦ by
    have hem : e ∈ m.powersetCard 2 := (Finset.mem_sdiff.mp he).1
    obtain ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp hem
    exact exists_mem_ne_of_isPublic
      (isPublic_of_mem_of_not_isPrivate hm he_sub (hno e he_sub he_card)) m
  let otherBlock : Finset V → Finset V :=
    fun e ↦ if h : ∃ l ∈ B, l ≠ m ∧ e ⊆ l then h.choose else m
  have hother : ∀ e ∈ D, otherBlock e ∈ B ∧ otherBlock e ≠ m ∧ e ⊆ otherBlock e := fun e he ↦ by
    dsimp only [otherBlock]
    split_ifs with h
    · exact h.choose_spec
    · exact False.elim (h (hex_other e he))
  let ℬ : Finset (Finset (Finset V)) :=
    insert (m'.powersetCard 2) (D.image (fun e ↦ (otherBlock e).powersetCard 2))
  have hℬ_card : #ℬ ≤ 4 := by
    calc
      #ℬ ≤ #(D.image (fun e ↦ (otherBlock e).powersetCard 2)) + 1 :=
        Finset.card_insert_le _ _
      _ ≤ #D + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 4 := by rw [hD_card]
  have hℬ_mem : ∀ Y ∈ ℬ, Y ∈ shadowDesign 2 B ∧ Y ≠ m.powersetCard 2 := by
    intro Y hY
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · refine ⟨powersetCard_mem_shadowDesign 2 hm', fun heq ↦ hm_ne ?_⟩
      exact powersetCard_injective_of_le (by omega)
        (by rw [hk m' hm']; omega) (by rw [hk m hm]; omega) heq
    · obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp hY'
      obtain ⟨hlB, hl_ne, _⟩ := hother e heD
      refine ⟨powersetCard_mem_shadowDesign 2 hlB, fun heq ↦ hl_ne ?_⟩
      exact powersetCard_injective_of_le (by omega)
        (by rw [hk _ hlB]; omega) (by rw [hk m hm]; omega) heq
  obtain ⟨S, hSm, hS_not⟩ :=
    (Finset.isCoverFree_def 4 (shadowDesign 2 B)).mp hcf |>.2
      (m.powersetCard 2) (powersetCard_mem_shadowDesign 2 hm) ℬ hℬ_mem hℬ_card
  obtain ⟨hS_sub_m, hS_card⟩ := Finset.mem_powersetCard.mp hSm
  by_cases hS_sub_m' : S ⊆ m'
  · exact hS_not (m'.powersetCard 2) (Finset.mem_insert_self _ _)
      (Finset.mem_powersetCard.mpr ⟨hS_sub_m', hS_card⟩)
  · have hS_not_I₂ : S ∉ I₂ := fun hSI ↦
      hS_sub_m' ((Finset.mem_powersetCard.mp hSI).1.trans Finset.inter_subset_right)
    have hS_D : S ∈ D := Finset.mem_sdiff.mpr ⟨hSm, hS_not_I₂⟩
    have hmemℬ : (otherBlock S).powersetCard 2 ∈ ℬ :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hS_D)
    exact hS_not _ hmemℬ (Finset.mem_powersetCard.mpr ⟨(hother S hS_D).2.2, hS_card⟩)

end Lemma3'

/-! ### 4. Reusable `(t, k)` uncovered, excess, and private double-counting API -/

section DoubleCountingAPI

/-- The number `U` of `t`-element subsets of `Fin n` that are uncovered by `B`
(`IsUncovered B l`). -/
noncomputable def uncoveredCount (n t : ℕ) (B : Finset (Finset (Fin n))) : ℕ := by
  classical exact #(((Finset.univ : Finset (Fin n)).powersetCard t).filter (IsUncovered B))

/-- Definitional unfolding of `SteinerBetti.uncoveredCount`. -/
theorem uncoveredCount_def (n t : ℕ) (B : Finset (Finset (Fin n))) :
    uncoveredCount n t B =
      (by classical exact
        #(((Finset.univ : Finset (Fin n)).powersetCard t).filter (IsUncovered B))) := rfl

/-- Explicit filter-cardinality formula for `SteinerBetti.uncoveredCount` via `blockCount`. -/
@[simp, grind =]
theorem uncoveredCount_eq (n t : ℕ) (B : Finset (Finset (Fin n))) :
    uncoveredCount n t B =
      #(((Finset.univ : Finset (Fin n)).powersetCard t).filter (fun l ↦ blockCount B l = 0)) := by
  rw [uncoveredCount_def]
  congr 1
  ext l
  simp only [Finset.mem_filter, isUncovered_iff]

/-- The total excess coverage `E = ∑_{l ∈ univ.powersetCard t} (blockCount B l - 1)` of `t`-element
subsets of `Fin n` by `B`. -/
noncomputable def excessCount (n t : ℕ) (B : Finset (Finset (Fin n))) : ℕ :=
  ∑ l ∈ (Finset.univ : Finset (Fin n)).powersetCard t, (blockCount B l - 1)

/-- Definitional unfolding of `SteinerBetti.excessCount`. -/
theorem excessCount_def (n t : ℕ) (B : Finset (Finset (Fin n))) :
    excessCount n t B =
      ∑ l ∈ (Finset.univ : Finset (Fin n)).powersetCard t, (blockCount B l - 1) := rfl

/-- Explicit sum formula for `SteinerBetti.excessCount`. -/
@[simp, grind =]
theorem excessCount_eq (n t : ℕ) (B : Finset (Finset (Fin n))) :
    excessCount n t B =
      ∑ l ∈ (Finset.univ : Finset (Fin n)).powersetCard t, (#(B.filter (l ⊆ ·)) - 1) := by
  rw [excessCount_def]
  simp only [blockCount_eq]

/-- The number `P` of `s`-element subsets of `Fin n` that are private in `B` (`IsPrivate B e`). -/
noncomputable def privateCount (n s : ℕ) (B : Finset (Finset (Fin n))) : ℕ := by
  classical exact #(((Finset.univ : Finset (Fin n)).powersetCard s).filter (IsPrivate B))

/-- Definitional unfolding of `SteinerBetti.privateCount`. -/
theorem privateCount_def (n s : ℕ) (B : Finset (Finset (Fin n))) :
    privateCount n s B =
      (by classical exact
        #(((Finset.univ : Finset (Fin n)).powersetCard s).filter (IsPrivate B))) := rfl

/-- Explicit filter-cardinality formula for `SteinerBetti.privateCount` via `blockCount`. -/
@[simp, grind =]
theorem privateCount_eq (n s : ℕ) (B : Finset (Finset (Fin n))) :
    privateCount n s B =
      #(((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun e ↦ blockCount B e = 1)) := by
  rw [privateCount_def]
  congr 1
  ext e
  simp only [Finset.mem_filter, isPrivate_iff]

/-- Double-counting identity for any `k`-uniform block family `B` on `Fin n`:
`#B * k.choose t + uncoveredCount n t B = n.choose t + excessCount n t B`. -/
theorem card_mul_choose_add_uncoveredCount {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hk : ∀ b ∈ B, #b = k) :
    #B * k.choose t + uncoveredCount n t B = n.choose t + excessCount n t B := by
  let U := (Finset.univ : Finset (Fin n)).powersetCard t
  have hsum_blockCount : ∑ l ∈ U, blockCount B l = #B * k.choose t := by
    calc
      ∑ l ∈ U, blockCount B l
        = ∑ l ∈ U, ∑ b ∈ B, if l ⊆ b then 1 else 0 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [blockCount_eq (l := l), Finset.card_filter]
      _ = ∑ b ∈ B, ∑ l ∈ U, if l ⊆ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ B, #(U.filter (· ⊆ b)) :=
            Finset.sum_congr rfl fun b _ ↦ (Finset.card_filter (· ⊆ b) U).symm
      _ = ∑ b ∈ B, k.choose t := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have heq : U.filter (· ⊆ b) = b.powersetCard t := by
              ext l
              simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and]
              tauto
            rw [heq, Finset.card_powersetCard, hk b hb]
      _ = #B * k.choose t := by simp
  have hsum_pt :
      ∑ l ∈ U, (blockCount B l + (if blockCount B l = 0 then 1 else 0)) =
        ∑ l ∈ U, (1 + (blockCount B l - 1)) :=
    Finset.sum_congr rfl fun l _ ↦ by split_ifs with h0 <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
  have huncov : ∑ l ∈ U, (if blockCount B l = 0 then 1 else 0) = uncoveredCount n t B := by
    rw [uncoveredCount_eq, Finset.card_filter]
  have hu_card : ∑ l ∈ U, (1 : ℕ) = n.choose t := by
    simp [U]
  rw [hsum_blockCount, huncov, hu_card, ← excessCount_def] at hsum_pt
  exact hsum_pt

/-- Upper bound on `excessCount n t B` in terms of `privateCount n (t - 1) B`: if `2 ≤ t < k`, `B`
is `k`-uniform, and every block `m ∈ B` sharing at least `t` elements with another block `m' ∈ B`
contains a private `(t - 1)`-subset, then
`excessCount n t B ≤ privateCount n (t - 1) B * (k.choose t - (k - t + 1))`. -/
theorem excessCount_le_privateCount_mul {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hk : ∀ b ∈ B, #b = k)
    (hpriv_hit : ∀ m ∈ B, ∀ m' ∈ B, m ≠ m' → t ≤ #(m ∩ m') →
      ∃ e ∈ m.powersetCard (t - 1), IsPrivate B e) :
    excessCount n t B ≤ privateCount n (t - 1) B * (k.choose t - (k - t + 1)) := by
  classical
  let U := (Finset.univ : Finset (Fin n)).powersetCard t
  let Pub := U.filter (IsPublic B)
  let Pset := ((Finset.univ : Finset (Fin n)).powersetCard (t - 1)).filter (IsPrivate B)
  have hPset_card : #Pset = privateCount n (t - 1) B := by
    rw [privateCount_def]
  have hex_le_pub : excessCount n t B ≤ ∑ l ∈ Pub, blockCount B l := by
    rw [excessCount_def]
    calc
      ∑ l ∈ U, (blockCount B l - 1)
        ≤ ∑ l ∈ U, if IsPublic B l then blockCount B l else 0 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          split_ifs with hpub
          · omega
          · rw [isPublic_iff] at hpub
            omega
      _ = ∑ l ∈ Pub, blockCount B l := by
          rw [← Finset.sum_filter]
  have hpub_double :
      ∑ l ∈ Pub, blockCount B l =
        ∑ m ∈ B, #((m.powersetCard t).filter (IsPublic B)) := by
    calc
      ∑ l ∈ Pub, blockCount B l
        = ∑ l ∈ Pub, ∑ m ∈ B, if l ⊆ m then 1 else 0 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [blockCount_eq, Finset.card_filter]
      _ = ∑ m ∈ B, ∑ l ∈ Pub, if l ⊆ m then 1 else 0 := Finset.sum_comm
      _ = ∑ m ∈ B, #(Pub.filter (· ⊆ m)) :=
            Finset.sum_congr rfl fun m _ ↦ (Finset.card_filter (· ⊆ m) Pub).symm
      _ = ∑ m ∈ B, #((m.powersetCard t).filter (IsPublic B)) := by
            refine Finset.sum_congr rfl fun m _ ↦ congrArg Finset.card ?_
            ext l
            simp only [Pub, U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and]
            tauto
  let Bpub := B.filter (fun m ↦ ((m.powersetCard t).filter (IsPublic B)).Nonempty)
  have hsum_Bpub :
      ∑ m ∈ B, #((m.powersetCard t).filter (IsPublic B)) =
        ∑ m ∈ Bpub, #((m.powersetCard t).filter (IsPublic B)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ B) fun m hm hnot ↦ ?_
    rw [Finset.mem_filter, not_and] at hnot
    exact Finset.not_nonempty_iff_eq_empty.mp (hnot hm) ▸ Finset.card_empty
  have hex_priv : ∀ m ∈ Bpub, ∃ e ∈ m.powersetCard (t - 1), IsPrivate B e := by
    intro m hm
    obtain ⟨hmB, ⟨l, hl⟩⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl_mem, hl_pub⟩ := Finset.mem_filter.mp hl
    obtain ⟨hl_sub_m, hl_card⟩ := Finset.mem_powersetCard.mp hl_mem
    obtain ⟨m', hm'B, hm'_ne, hl_sub_m'⟩ := exists_mem_ne_of_isPublic hl_pub m
    have hinter_ge : t ≤ #(m ∩ m') := by
      rw [← hl_card]
      exact Finset.card_le_card (Finset.subset_inter hl_sub_m hl_sub_m')
    exact hpriv_hit m hmB m' hm'B hm'_ne.symm hinter_ge
  let pickPriv : Finset (Fin n) → Finset (Fin n) :=
    fun m ↦ if h : ∃ e ∈ m.powersetCard (t - 1), IsPrivate B e then h.choose else ∅
  have hpick : ∀ m ∈ Bpub, pickPriv m ∈ m.powersetCard (t - 1) ∧ IsPrivate B (pickPriv m) := by
    intro m hm
    dsimp only [pickPriv]
    split_ifs with h
    · exact h.choose_spec
    · exact False.elim (h (hex_priv m hm))
  have hterm_le : ∀ m ∈ Bpub,
      #((m.powersetCard t).filter (IsPublic B)) ≤ k.choose t - (k - t + 1) := by
    intro m hm
    have hmB : m ∈ B := (Finset.mem_filter.mp hm).1
    obtain ⟨he_mem, he_priv⟩ := hpick m hm
    obtain ⟨he_sub_m, he_card⟩ := Finset.mem_powersetCard.mp he_mem
    let Fpub := (m.powersetCard t).filter (IsPublic B)
    let Fpriv := (m.powersetCard t).filter (pickPriv m ⊆ ·)
    have hdisj : Disjoint Fpub Fpriv := by
      rw [Finset.disjoint_left]
      intro l hl_pub hl_priv
      have hpub : IsPublic B l := (Finset.mem_filter.mp hl_pub).2
      have he_sub_l : pickPriv m ⊆ l := (Finset.mem_filter.mp hl_priv).2
      obtain ⟨m', hm'B, hm'_ne, hl_sub_m'⟩ := exists_mem_ne_of_isPublic hpub m
      have hm'_eq := (eq_privateBlock he_priv hm'B (he_sub_l.trans hl_sub_m')).trans
        (eq_privateBlock he_priv hmB he_sub_m).symm
      exact hm'_ne hm'_eq
    have hunion_sub : Fpub ∪ Fpriv ⊆ m.powersetCard t :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_union : #Fpub + #Fpriv ≤ k.choose t := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card hunion_sub).trans_eq
        (by rw [Finset.card_powersetCard, hk m hmB])
    have hcard_Fpriv : #Fpriv = k - t + 1 := by
      rw [Finset.card_filter_powersetCard_subset (pickPriv m) m t he_sub_m (by omega),
        hk m hmB, he_card]
      have hsub1 : k - (t - 1) = k - t + 1 := by omega
      have hsub2 : t - (t - 1) = 1 := by omega
      rw [hsub1, hsub2, Nat.choose_one_right]
    dsimp only [Fpub] at hcard_union
    omega
  have hBpub_le_Pset : #Bpub ≤ #Pset := by
    have hinj : Set.InjOn pickPriv (Bpub : Set (Finset (Fin n))) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hm₁B : m₁ ∈ B := (Finset.mem_filter.mp hm₁).1
      have hm₂B : m₂ ∈ B := (Finset.mem_filter.mp hm₂).1
      obtain ⟨he₁_mem, he₁_priv⟩ := hpick m₁ hm₁
      have he₁_sub : pickPriv m₁ ⊆ m₁ := (Finset.mem_powersetCard.mp he₁_mem).1
      have he₂_sub : pickPriv m₁ ⊆ m₂ :=
        heq ▸ (Finset.mem_powersetCard.mp (hpick m₂ hm₂).1).1
      exact (eq_privateBlock he₁_priv hm₁B he₁_sub).trans
        (eq_privateBlock he₁_priv hm₂B he₂_sub).symm
    have himg_sub : Bpub.image pickPriv ⊆ Pset := by
      intro e he
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨he_mem, he_priv⟩ := hpick m hm
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.mem_powersetCard.mp he_mem).2⟩, he_priv⟩
    calc
      #Bpub = #(Bpub.image pickPriv) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #Pset := Finset.card_le_card himg_sub
  calc
    excessCount n t B ≤ ∑ l ∈ Pub, blockCount B l := hex_le_pub
    _ = ∑ m ∈ Bpub, #((m.powersetCard t).filter (IsPublic B)) := hpub_double.trans hsum_Bpub
    _ ≤ ∑ m ∈ Bpub, (k.choose t - (k - t + 1)) := Finset.sum_le_sum hterm_le
    _ = #Bpub * (k.choose t - (k - t + 1)) := by simp
    _ ≤ #Pset * (k.choose t - (k - t + 1)) := Nat.mul_le_mul_right _ hBpub_le_Pset
    _ = privateCount n (t - 1) B * (k.choose t - (k - t + 1)) := by rw [hPset_card]

/-- Lower bound on `t * uncoveredCount n t B` in terms of `privateCount n (t - 1) B * (n - k)` for
any `k`-uniform block family `B` on `Fin n` (`1 ≤ t ≤ k ≤ n`). -/
theorem privateCount_mul_sub_le_mul_uncoveredCount {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) (hk : ∀ b ∈ B, #b = k) :
    privateCount n (t - 1) B * (n - k) ≤ t * uncoveredCount n t B := by
  classical
  let Pset := ((Finset.univ : Finset (Fin n)).powersetCard (t - 1)).filter (IsPrivate B)
  let Uncov := ((Finset.univ : Finset (Fin n)).powersetCard t).filter (IsUncovered B)
  have hPset_card : #Pset = privateCount n (t - 1) B := by
    rw [privateCount_def]
  have hUncov_card : #Uncov = uncoveredCount n t B := by
    rw [uncoveredCount_def]
  have hleft : ∀ e ∈ Pset, n - k ≤ #(Uncov.filter (e ⊆ ·)) := by
    intro e he
    obtain ⟨he_pow, he_priv⟩ := Finset.mem_filter.mp he
    have he_card : #e = t - 1 := (Finset.mem_powersetCard.mp he_pow).2
    let m := privateBlock he_priv
    have hmB : m ∈ B := privateBlock_mem he_priv
    have hem : e ⊆ m := subset_privateBlock he_priv
    have hm_card : #m = k := hk m hmB
    let All_e := ((Finset.univ : Finset (Fin n)).powersetCard t).filter (e ⊆ ·)
    let Cov_e := (m.powersetCard t).filter (e ⊆ ·)
    have hCov_sub_All : Cov_e ⊆ All_e := by
      intro l hl
      obtain ⟨hl_pow, hel⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.mem_powersetCard.mp hl_pow).2⟩, hel⟩
    have hsdiff_eq : All_e \ Cov_e = Uncov.filter (e ⊆ ·) := by
      ext l
      simp only [All_e, Cov_e, Uncov, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨hl_card, hel⟩, hnot_cov⟩
        refine ⟨⟨hl_card, ?_⟩, hel⟩
        rw [isUncovered_iff_forall_not_subset]
        intro m' hm'B hlm'
        have hm'_eq : m' = m := eq_privateBlock he_priv hm'B (hel.trans hlm')
        exact hnot_cov ⟨⟨hm'_eq ▸ hlm', hl_card⟩, hel⟩
      · rintro ⟨⟨hl_card, hl_uncov⟩, hel⟩
        refine ⟨⟨hl_card, hel⟩, fun ⟨⟨hlm, _⟩, _⟩ ↦ ?_⟩
        exact (isUncovered_iff_forall_not_subset.mp hl_uncov) m hmB hlm
    have hAll_card : #All_e = n - (t - 1) := by
      rw [Finset.card_filter_powersetCard_subset e Finset.univ t (Finset.subset_univ e)
        (by omega), Finset.card_univ, Fintype.card_fin, he_card]
      have h1 : t - (t - 1) = 1 := by omega
      rw [h1, Nat.choose_one_right]
    have hCov_card : #Cov_e = k - (t - 1) := by
      rw [Finset.card_filter_powersetCard_subset e m t hem (by omega), hm_card, he_card]
      have h1 : t - (t - 1) = 1 := by omega
      rw [h1, Nat.choose_one_right]
    have hUncov_e_card : #(Uncov.filter (e ⊆ ·)) = (n - (t - 1)) - (k - (t - 1)) := by
      rw [← hsdiff_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub_All,
        hAll_card, hCov_card]
    have hadd_eq : (n - k) + (k - (t - 1)) = n - (t - 1) := by
      rw [← Nat.add_sub_assoc ((Nat.sub_le t 1).trans htk), Nat.sub_add_cancel hkn]
    omega
  have hswap :
      ∑ e ∈ Pset, #(Uncov.filter (e ⊆ ·)) = ∑ l ∈ Uncov, #(Pset.filter (· ⊆ l)) := by
    calc
      ∑ e ∈ Pset, #(Uncov.filter (e ⊆ ·))
        = ∑ e ∈ Pset, ∑ l ∈ Uncov, if e ⊆ l then 1 else 0 :=
            Finset.sum_congr rfl fun e _ ↦ Finset.card_filter (e ⊆ ·) Uncov
      _ = ∑ l ∈ Uncov, ∑ e ∈ Pset, if e ⊆ l then 1 else 0 := Finset.sum_comm
      _ = ∑ l ∈ Uncov, #(Pset.filter (· ⊆ l)) :=
            Finset.sum_congr rfl fun l _ ↦ (Finset.card_filter (· ⊆ l) Pset).symm
  have hright : ∀ l ∈ Uncov, #(Pset.filter (· ⊆ l)) ≤ t := by
    intro l hl
    have hl_card : #l = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hl).1).2
    have hsub : Pset.filter (· ⊆ l) ⊆ l.powersetCard (t - 1) := by
      intro e he
      obtain ⟨heP, hel⟩ := Finset.mem_filter.mp he
      exact Finset.mem_powersetCard.mpr
        ⟨hel, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heP).1).2⟩
    calc
      #(Pset.filter (· ⊆ l)) ≤ #(l.powersetCard (t - 1)) := Finset.card_le_card hsub
      _ = t.choose (t - 1) := by rw [Finset.card_powersetCard, hl_card]
      _ = t := by rw [Nat.choose_symm ht, Nat.choose_one_right]
  calc
    privateCount n (t - 1) B * (n - k)
      = #Pset * (n - k) := by rw [hPset_card]
    _ = ∑ e ∈ Pset, (n - k) := by simp
    _ ≤ ∑ e ∈ Pset, #(Uncov.filter (e ⊆ ·)) := Finset.sum_le_sum hleft
    _ = ∑ l ∈ Uncov, #(Pset.filter (· ⊆ l)) := hswap
    _ ≤ ∑ l ∈ Uncov, t := Finset.sum_le_sum hright
    _ = #Uncov * t := by simp
    _ = t * uncoveredCount n t B := by rw [hUncov_card, Nat.mul_comm]

/-- Combining the double-counting identity, `privateCount_mul_sub_le_mul_uncoveredCount`, and an
upper bound `excessCount n t B ≤ privateCount n (t - 1) B * (k.choose t - (k - t + 1))` yields
`k.choose t * #B ≤ n.choose t`, with equality implying `IsSteinerSystem t k B` whenever
`k + t * (k.choose t - (k - t + 1)) < n`. -/
theorem steinerBound_of_excessCount_le {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (ht : 1 ≤ t) (htk : t ≤ k) (hn : k + t * (k.choose t - (k - t + 1)) < n)
    (hk : ∀ b ∈ B, #b = k)
    (hexcess : excessCount n t B ≤ privateCount n (t - 1) B * (k.choose t - (k - t + 1))) :
    k.choose t * #B ≤ n.choose t ∧ (k.choose t * #B = n.choose t → IsSteinerSystem t k B) := by
  have hkn : k ≤ n := by omega
  have hident := card_mul_choose_add_uncoveredCount (t := t) hk
  have huncov := privateCount_mul_sub_le_mul_uncoveredCount ht htk hkn hk
  let P := privateCount n (t - 1) B
  let U := uncoveredCount n t B
  let E := excessCount n t B
  let C := k.choose t - (k - t + 1)
  have hmul_ident : t * (k.choose t * #B) + t * U = t * n.choose t + t * E := by
    have := congrArg (t * ·) hident
    simpa only [Nat.mul_add, Nat.mul_comm #B (k.choose t)] using this
  have hE_mul : t * E ≤ P * (t * C) := by
    calc
      t * E ≤ t * (P * C) := Nat.mul_le_mul_left t hexcess
      _ = P * (t * C) := by ring
  have hPC_lt : t * C + 1 ≤ n - k := by
    dsimp only [C]
    omega
  have hP_step : P * (t * C) + P ≤ P * (n - k) := by
    calc
      P * (t * C) + P = P * (t * C + 1) := by ring
      _ ≤ P * (n - k) := Nat.mul_le_mul_left P hPC_lt
  have hmain_ineq : t * (k.choose t * #B) + P ≤ t * n.choose t := by
    have h1 : t * (k.choose t * #B) + P * (t * C) + P ≤ t * n.choose t + P * (t * C) := by
      calc
        t * (k.choose t * #B) + P * (t * C) + P
          = t * (k.choose t * #B) + (P * (t * C) + P) := by omega
        _ ≤ t * (k.choose t * #B) + P * (n - k) := Nat.add_le_add_left hP_step _
        _ ≤ t * (k.choose t * #B) + t * U := Nat.add_le_add_left huncov _
        _ = t * n.choose t + t * E := hmul_ident
        _ ≤ t * n.choose t + P * (t * C) := Nat.add_le_add_left hE_mul _
    omega
  have hbound : k.choose t * #B ≤ n.choose t := by
    have ht_mul : t * (k.choose t * #B) ≤ t * n.choose t := by omega
    exact Nat.le_of_mul_le_mul_left ht_mul (by omega)
  refine ⟨hbound, fun heq ↦ ?_⟩
  have hP_zero : P = 0 := by
    rw [heq] at hmain_ineq
    omega
  have hE_zero : E = 0 := by
    have : E ≤ 0 * C := hP_zero ▸ hexcess
    omega
  have hU_zero : U = 0 := by
    have hident' : #B * k.choose t + U = n.choose t + E := hident
    rw [Nat.mul_comm, heq, hE_zero] at hident'
    omega
  rw [isSteinerSystem_iff]
  refine ⟨hk, fun T hT ↦ ?_⟩
  have hT_mem : T ∈ (Finset.univ : Finset (Fin n)).powersetCard t :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
  have hU_eq :
      #(((Finset.univ : Finset (Fin n)).powersetCard t).filter
        (fun l ↦ blockCount B l = 0)) = 0 := by
    simpa only [U, uncoveredCount_eq] using hU_zero
  have hnot_zero : blockCount B T ≠ 0 := by
    intro h0
    have hmem_filt : T ∈ ((Finset.univ : Finset (Fin n)).powersetCard t).filter
        (fun l ↦ blockCount B l = 0) :=
      Finset.mem_filter.mpr ⟨hT_mem, h0⟩
    have hpos : 0 < #(((Finset.univ : Finset (Fin n)).powersetCard t).filter
        (fun l ↦ blockCount B l = 0)) := Finset.card_pos.mpr ⟨T, hmem_filt⟩
    omega
  have hE_sum :
      ∑ l ∈ (Finset.univ : Finset (Fin n)).powersetCard t, (blockCount B l - 1) = 0 := by
    simpa only [E, excessCount_def] using hE_zero
  have hsub_zero : blockCount B T - 1 = 0 :=
    Finset.sum_eq_zero_iff.mp hE_sum T hT_mem
  have hbc_one : blockCount B T = 1 := by omega
  rwa [blockCount_eq] at hbc_one

/-- For `2 ≤ t < k`, `k + t * (k.choose t - (k - t + 1)) < n`, and any `k`-uniform family `B` on
`Fin n` in which every pair of distinct blocks meeting in at least `t` points yields a private
`(t - 1)`-subset, we have `k.choose t * #B ≤ n.choose t`, with equality implying
`IsSteinerSystem t k B`. -/
theorem steinerBound_of_private_excess_uncovered {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hn : k + t * (k.choose t - (k - t + 1)) < n)
    (hk : ∀ b ∈ B, #b = k)
    (hpriv_hit : ∀ m ∈ B, ∀ m' ∈ B, m ≠ m' → t ≤ #(m ∩ m') →
      ∃ e ∈ m.powersetCard (t - 1), IsPrivate B e) :
    k.choose t * #B ≤ n.choose t ∧ (k.choose t * #B = n.choose t → IsSteinerSystem t k B) :=
  steinerBound_of_excessCount_le (by omega) htk.le hn hk
    (excessCount_le_privateCount_mul ht htk hk hpriv_hit)

end DoubleCountingAPI

/-! ### 5. Characterization of Steiner quadruple systems `S(3, 4, n)` -/

section Theorem4'AndCorollary5'

/-- For `10 < n` and any `4`-uniform block family `B` on `Fin n` whose `2`-shadow design
`shadowDesign 2 B` is `4`-cover-free, we have `4 * #B ≤ n.choose 3`, with equality `4 * #B =
n.choose 3` if and only if `B` is a Steiner quadruple system `S(3, 4, n)`. -/
theorem theorem4' {n : ℕ} {B : Finset (Finset (Fin n))}
    (hn : 10 < n) (hk : ∀ b ∈ B, #b = 4) (hcf : (shadowDesign 2 B).IsCoverFree 4) :
    4 * #B ≤ n.choose 3 ∧ (4 * #B = n.choose 3 ↔ IsSteinerSystem 3 4 B) := by
  have hpriv_hit : ∀ m ∈ B, ∀ m' ∈ B, m ≠ m' → 3 ≤ #(m ∩ m') →
      ∃ e ∈ m.powersetCard (3 - 1), IsPrivate B e := by
    intro m hm m' hm' hne hinter_ge
    have hinter_le : #(m ∩ m') ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (hk m hm)
    have hinter_ne_four : #(m ∩ m') ≠ 4 := fun h4 ↦ hne <| by
      have heq_inter : m ∩ m' = m :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hk m hm, h4])
      have hsub : m ⊆ m' := heq_inter ▸ Finset.inter_subset_right
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hk m' hm', hk m hm])
    have hinter_eq : #(m ∩ m') = 3 := by omega
    obtain ⟨e, he_sub, he_card, he_priv⟩ := lemma3' hk hcf hm hm' hinter_eq
    exact ⟨e, Finset.mem_powersetCard.mpr ⟨he_sub, he_card⟩, he_priv⟩
  have hn' : 4 + 3 * ((4 : ℕ).choose 3 - (4 - 3 + 1)) < n := by
    have hc : (4 : ℕ).choose 3 = 4 := by decide
    omega
  have hbound := steinerBound_of_private_excess_uncovered (t := 3) (k := 4)
    (by omega) (by omega) hn' hk hpriv_hit
  have hc4 : (4 : ℕ).choose 3 = 4 := by decide
  rw [hc4] at hbound
  refine ⟨hbound.1, ⟨hbound.2, fun hB ↦ ?_⟩⟩
  have hmul := hB.card_mul_choose
  rw [hc4, Nat.mul_comm] at hmul
  exact hmul

/-- Rational-division form of the `S(3, 4, n)` upper bound and equality characterization for
`10 < n` and `4`-cover-free `shadowDesign 2 B`: `(#B : ℚ) ≤ (n.choose 3 : ℚ) / 4`, with equality
if and only if `IsSteinerSystem 3 4 B`. -/
theorem theorem4'_rat {n : ℕ} {B : Finset (Finset (Fin n))}
    (hn : 10 < n) (hk : ∀ b ∈ B, #b = 4) (hcf : (shadowDesign 2 B).IsCoverFree 4) :
    (#B : ℚ) ≤ (n.choose 3 : ℚ) / 4 ∧
      ((#B : ℚ) = (n.choose 3 : ℚ) / 4 ↔ IsSteinerSystem 3 4 B) := by
  obtain ⟨hle, heq_iff⟩ := theorem4' hn hk hcf
  have hle_q : (4 : ℚ) * (#B : ℚ) ≤ (n.choose 3 : ℚ) := by exact_mod_cast hle
  refine ⟨by linarith, ?_⟩
  rw [← heq_iff]
  constructor
  · intro hq
    have hmul_q : (4 : ℚ) * (#B : ℚ) = (n.choose 3 : ℚ) := by linarith
    exact_mod_cast hmul_q
  · intro hmul
    have hmul_q : (4 : ℚ) * (#B : ℚ) = (n.choose 3 : ℚ) := by exact_mod_cast hmul
    linarith

/-- Total Betti number characterization of Steiner quadruple systems `S(3, 4, n)` for `10 < n` and
any `4`-uniform block family `B` on `Fin n` over a field `K`: `B` is an `S(3, 4, n)` if and only
if `4 ∣ n.choose 3` and `bettiNumber K (shadowIdeal K 2 B) i = (n.choose 3 / 4).choose i` for all
`i ≤ 5`. -/
theorem corollary5' {n : ℕ} {K : Type*} [Field K] {B : Finset (Finset (Fin n))}
    (hn : 10 < n) (hk : ∀ b ∈ B, #b = 4) :
    IsSteinerSystem 3 4 B ↔
      4 ∣ n.choose 3 ∧
        ∀ i ≤ 5, bettiNumber K (shadowIdeal K 2 B) i = (n.choose 3 / 4).choose i := by
  constructor
  · intro hB
    have hprop := proposition2'_of_le (K := K) hB (by omega) (by omega)
    have hc43 : (4 : ℕ).choose 3 = 4 := by decide
    have hc42 : (4 : ℕ).choose (3 - 1) - 1 = 5 := by decide
    rw [hc43] at hprop
    exact ⟨hprop.1, fun i hi ↦ hprop.2 i (hc42 ▸ hi)⟩
  · rintro ⟨hdvd, hbetti⟩
    have hb1 : bettiNumber K (shadowIdeal K 2 B) 1 = #B :=
      bettiNumber_shadowIdeal_one K (t := 3) (k := 4) (by omega) (by omega) hk
    have hp_eq : #B = n.choose 3 / 4 := by
      have h1 := hbetti 1 (by omega)
      rw [hb1, Nat.choose_one_right] at h1
      exact h1
    have h4B : 4 * #B = n.choose 3 := by
      rw [hp_eq]
      exact Nat.mul_div_cancel' hdvd
    have hcf5 : (shadowDesign 2 B).IsCoverFree 5 := by
      refine (lemma5_shadowIdeal_forall (t := 3) (k := 4) (K := K)
        (by omega) (by omega) hk 5).mpr ?_
      intro i hi
      rw [hp_eq]
      exact hbetti i hi
    have hcf4 : (shadowDesign 2 B).IsCoverFree 4 := hcf5.mono_left (by omega)
    exact (theorem4' hn hk hcf4).2.mp h4B

/-- Division-free multiplicative form of the total Betti characterization of `S(3, 4, n)` for
`10 < n` and `4`-uniform `B`: `B` is an `S(3, 4, n)` iff
`4 * bettiNumber K (shadowIdeal K 2 B) 1 = n.choose 3` and
`bettiNumber K (shadowIdeal K 2 B) i = (bettiNumber K (shadowIdeal K 2 B) 1).choose i` for all
`i ≤ 5`. -/
theorem corollary5'_mul {n : ℕ} {K : Type*} [Field K] {B : Finset (Finset (Fin n))}
    (hn : 10 < n) (hk : ∀ b ∈ B, #b = 4) :
    IsSteinerSystem 3 4 B ↔
      4 * bettiNumber K (shadowIdeal K 2 B) 1 = n.choose 3 ∧
        ∀ i ≤ 5,
          bettiNumber K (shadowIdeal K 2 B) i =
            (bettiNumber K (shadowIdeal K 2 B) 1).choose i := by
  rw [corollary5' (K := K) hn hk]
  constructor
  · rintro ⟨hdvd, hbetti⟩
    have hb1 : bettiNumber K (shadowIdeal K 2 B) 1 = n.choose 3 / 4 := by
      simpa using hbetti 1 (by omega)
    refine ⟨by rw [hb1]; exact Nat.mul_div_cancel' hdvd, fun i hi ↦ ?_⟩
    rw [hb1]
    exact hbetti i hi
  · rintro ⟨hmul, hbetti⟩
    have hdvd : 4 ∣ n.choose 3 := ⟨bettiNumber K (shadowIdeal K 2 B) 1, hmul.symm⟩
    have hb1 : bettiNumber K (shadowIdeal K 2 B) 1 = n.choose 3 / 4 := by
      omega
    refine ⟨hdvd, fun i hi ↦ ?_⟩
    rw [← hb1]
    exact hbetti i hi

/-- Rational-division form of the total Betti characterization of `S(3, 4, n)` for `10 < n` and
`4`-uniform `B`. -/
theorem corollary5'_rat {n : ℕ} {K : Type*} [Field K] {B : Finset (Finset (Fin n))}
    (hn : 10 < n) (hk : ∀ b ∈ B, #b = 4) :
    IsSteinerSystem 3 4 B ↔
      (bettiNumber K (shadowIdeal K 2 B) 1 : ℚ) = (n.choose 3 : ℚ) / 4 ∧
        ∀ i ≤ 5,
          bettiNumber K (shadowIdeal K 2 B) i =
            (bettiNumber K (shadowIdeal K 2 B) 1).choose i := by
  rw [corollary5'_mul (K := K) hn hk]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro hmul
    have hq : (4 : ℚ) * (bettiNumber K (shadowIdeal K 2 B) 1 : ℚ) = (n.choose 3 : ℚ) := by
      exact_mod_cast hmul
    linarith
  · intro hq
    have hmul_q : (4 : ℚ) * (bettiNumber K (shadowIdeal K 2 B) 1 : ℚ) = (n.choose 3 : ℚ) := by
      linarith
    exact_mod_cast hmul_q

end Theorem4'AndCorollary5'

/-! ### 6. Concrete non-degenerate `S(3, 4, 16)` (`AG(4, 2)`) witness -/

section ConcreteWitnessSQS16

/-- The affine boolean quadruple family `AG(d, 2)` on `Fin d → ZMod 2`, consisting of all
`4`-element subsets `b` whose vector sum `∑ x ∈ b, x` equals `0`. -/
noncomputable def boolQuadBlocks (d : ℕ) : Finset (Finset (Fin d → ZMod 2)) :=
  ((Finset.univ : Finset (Fin d → ZMod 2)).powersetCard 4).filter (fun b ↦ ∑ x ∈ b, x = 0)

/-- Definitional formula for `SteinerBetti.boolQuadBlocks`. -/
theorem boolQuadBlocks_def (d : ℕ) :
    boolQuadBlocks d =
      ((Finset.univ : Finset (Fin d → ZMod 2)).powersetCard 4).filter
        (fun b ↦ ∑ x ∈ b, x = 0) := rfl

private lemma zmod2_add_self (u : ZMod 2) : u + u = 0 := by
  fin_cases u <;> decide

private lemma finZMod2_add_self {d : ℕ} (v : Fin d → ZMod 2) : v + v = 0 :=
  funext fun j ↦ zmod2_add_self (v j)

private lemma finZMod2_eq_of_add_eq_zero {d : ℕ} {x y : Fin d → ZMod 2} (h : x + y = 0) :
    x = y := by
  calc
    x = x + (y + y) := by rw [finZMod2_add_self, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

/-- For every `d : ℕ`, the affine plane family `boolQuadBlocks d` on `Fin d → ZMod 2` satisfies
`Finset.IsTDesign 3 (2 ^ d) 4 1` (forming a non-degenerate affine Steiner quadruple system
`S(3, 4, 2 ^ d)` whenever `2 ≤ d`). -/
theorem isTDesign_boolQuadBlocks (d : ℕ) :
    (boolQuadBlocks d).IsTDesign 3 (2 ^ d) 4 1 := by
  rw [Finset.isTDesign_iff]
  have hcard_ground : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
    simp [ZMod.card]
  refine ⟨hcard_ground, Nat.one_pos, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rw [boolQuadBlocks_def, Finset.mem_filter, Finset.mem_powersetCard] at hβ
    exact hβ.1.2
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
    let w : Fin d → ZMod 2 := a + b + c
    have hw_def : a + b + c = w := rfl
    have hsumT : ∑ x ∈ ({a, b, c} : Finset (Fin d → ZMod 2)), x = w := by
      have ha_not : a ∉ ({b, c} : Finset (Fin d → ZMod 2)) := by
        simp [hab, hac]
      rw [Finset.sum_insert ha_not, Finset.sum_pair hbc, ← add_assoc, hw_def]
    have hw_ne_a : w ≠ a := fun hwa ↦ hbc <| finZMod2_eq_of_add_eq_zero <| by
      calc
        b + c = (a + a) + (b + c) := by rw [finZMod2_add_self, zero_add]
        _ = a + (a + b + c) := by abel
        _ = a + a := by rw [hw_def, hwa]
        _ = 0 := finZMod2_add_self a
    have hw_ne_b : w ≠ b := fun hwb ↦ hac <| finZMod2_eq_of_add_eq_zero <| by
      calc
        a + c = (b + b) + (a + c) := by rw [finZMod2_add_self, zero_add]
        _ = b + (a + b + c) := by abel
        _ = b + b := by rw [hw_def, hwb]
        _ = 0 := finZMod2_add_self b
    have hw_ne_c : w ≠ c := fun hwc ↦ hab <| finZMod2_eq_of_add_eq_zero <| by
      calc
        a + b = (a + b + c) + c := by
          rw [add_assoc (a + b) c c, finZMod2_add_self, add_zero]
        _ = c + c := by rw [hw_def, hwc]
        _ = 0 := finZMod2_add_self c
    have hw_notMem : w ∉ ({a, b, c} : Finset (Fin d → ZMod 2)) := by
      simp [hw_ne_a, hw_ne_b, hw_ne_c]
    let β₀ : Finset (Fin d → ZMod 2) := insert w {a, b, c}
    have hβ₀_card : #β₀ = 4 := by
      rw [Finset.card_insert_of_notMem hw_notMem, hT]
    have hβ₀_mem : β₀ ∈ boolQuadBlocks d := by
      rw [boolQuadBlocks_def, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hβ₀_card⟩, ?_⟩
      rw [Finset.sum_insert hw_notMem, hsumT, finZMod2_add_self]
    have hfilt_eq : (boolQuadBlocks d).filter ({a, b, c} ⊆ ·) = {β₀} := by
      ext β
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hβ, hsub⟩ ↦ ?_, fun h ↦ h ▸ ⟨hβ₀_mem, Finset.subset_insert w _⟩⟩
      rw [boolQuadBlocks_def, Finset.mem_filter, Finset.mem_powersetCard] at hβ
      have hsdiff_card : #(β \ {a, b, c}) = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hβ.1.2, hT]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hz_mem : z ∈ β \ {a, b, c} := hz_eq ▸ Finset.mem_singleton_self z
      have hz_not : z ∉ ({a, b, c} : Finset (Fin d → ZMod 2)) :=
        (Finset.mem_sdiff.mp hz_mem).2
      have hβ_ins : β = insert z {a, b, c} := by
        calc
          β = β \ {a, b, c} ∪ {a, b, c} := (Finset.sdiff_union_of_subset hsub).symm
          _ = {z} ∪ {a, b, c} := by rw [hz_eq]
          _ = insert z {a, b, c} := Finset.singleton_union z {a, b, c}
      have hsum_zero : z + w = 0 := by
        have hsumβ := hβ.2
        rw [hβ_ins, Finset.sum_insert hz_not, hsumT] at hsumβ
        exact hsumβ
      have hzw : z = w := finZMod2_eq_of_add_eq_zero hsum_zero
      rw [hβ_ins, hzw]
    rw [hfilt_eq, Finset.card_singleton]

/-- For every `2 ≤ d`, `boolQuadBlocks d` is nonempty (`4 ≤ 2 ^ d`). -/
theorem boolQuadBlocks_nonempty {d : ℕ} (hd : 2 ≤ d) :
    (boolQuadBlocks d).Nonempty := by
  refine (isTDesign_boolQuadBlocks d).nonempty ?_
  calc
    3 ≤ 2 ^ 2 := by decide
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd

/-- The concrete `140`-block Steiner quadruple system `S(3, 4, 16)` on `Fin 16`, obtained by
transporting `boolQuadBlocks 4` (`AG(4, 2)`) across `Fintype.equivFinOfCardEq`. -/
noncomputable def fin16BoolQuadBlocks : Finset (Finset (Fin 16)) :=
  (boolQuadBlocks 4).map
    (Finset.mapEmbedding
      (Fintype.equivFinOfCardEq
        (by simp [ZMod.card] : Fintype.card (Fin 4 → ZMod 2) = 16)).toEmbedding).toEmbedding

/-- Definitional formula for `SteinerBetti.fin16BoolQuadBlocks`. -/
theorem fin16BoolQuadBlocks_def :
    fin16BoolQuadBlocks =
      (boolQuadBlocks 4).map
        (Finset.mapEmbedding
          (Fintype.equivFinOfCardEq
            (by simp [ZMod.card] :
              Fintype.card (Fin 4 → ZMod 2) = 16)).toEmbedding).toEmbedding := rfl

/-- Non-vacuity witness on `Fin 16` (`10 < 16`): `fin16BoolQuadBlocks` is a Steiner quadruple
system `S(3, 4, 16)` of cardinality `140`, and its `2`-shadow ideal over `ℚ` has total Betti
numbers `bettiNumber ℚ (shadowIdeal ℚ 2 fin16BoolQuadBlocks) i = Nat.choose 140 i` for all
`i ≤ 5`. -/
theorem witness_sqs16_corollary5' :
    10 < 16 ∧
      IsSteinerSystem 3 4 fin16BoolQuadBlocks ∧
      #fin16BoolQuadBlocks = 140 ∧
      ∀ i ≤ 5, bettiNumber ℚ (shadowIdeal ℚ 2 fin16BoolQuadBlocks) i = Nat.choose 140 i := by
  have hB : IsSteinerSystem 3 4 fin16BoolQuadBlocks := by
    rw [isSteinerSystem_def, fin16BoolQuadBlocks_def, Equiv.isTDesign_map_iff]
    exact isTDesign_boolQuadBlocks 4
  have hcard : #fin16BoolQuadBlocks = 140 := by
    rw [hB.card_blocks (by omega)]
    decide
  have hcor := (corollary5' (K := ℚ) (by omega : 10 < 16)
    (fun b hb ↦ hB.card_block (b := b) hb)).mp hB
  have hc16 : (16 : ℕ).choose 3 / 4 = 140 := by decide
  refine ⟨by omega, hB, hcard, fun i hi ↦ ?_⟩
  simpa only [hc16] using hcor.2 i hi

end ConcreteWitnessSQS16

end Papers.arxiv_2609_31783

