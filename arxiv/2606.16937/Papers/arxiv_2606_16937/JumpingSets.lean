module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayelet Amsalem, Adi Jarden, Michał
   Pawlikowski, Piotr Szewczak, Boaz Tsaban, Lyubomyr Zdomskyy, "Combinatorial covering
   properties in an uncountable setting: canonical examples", arXiv:2606.16937 (v1),
   https://arxiv.org/abs/2606.16937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Invariants

import Papers.arxiv_2606_16937.BlockPartition

/-!
# Block Unions, Simultaneous Complement Jumping, and Special Splitting Sets

Combinatorial jumping constructions on `κ.ord.ToType` for regular cardinals `κ : Cardinal.{u}`
under standard Lean axioms, building splitting subsets in `splitSubsets κ` for the
$\kappa$-Hurewicz Problem in `arXiv:2606.16937v1`:

1. **Block unions (`blockUnion`)**: unions of half-open intervals
   `⋃ α ∈ I, Set.Ico (a α) (a (Order.succ α))` along strictly monotone enumerations, together
   with monotonicity and membership in `largeSubsets κ` and `splitSubsets κ`.
2. **Jumping over `< 𝔡_κ`-sized families**: for `Y ⊆ largeSubsets κ` with
   `#Y < kappaDominatingNumber κ` and `a ∈ largeSubsets κ`, existence of `I ∈ largeSubsets κ`
   whose block union along `enumLarge hκ ha` strictly exceeds (`¬ LeModSmall`) and cofinally
   dominates (`LeFreqLarge`) every `y ∈ Y` on `κ`-many coordinates.
3. **Simultaneous jumping by a block union and its complement**: for `d ∈ largeSubsets κ`,
   existence of `a ∈ largeSubsets κ` such that for every `I ∈ splitSubsets κ`, both
   `x = blockUnion (enumLarge hκ ha) I` and `xᶜ` strictly exceed and cofinally dominate `d` on
   `κ`-many coordinates.
4. **Special splitting dominating sets**: refining any `I ∈ largeSubsets κ` to a splitting subset
   `I' ⊆ I`, and constructing `x ∈ splitSubsets κ` such that `x` cofinally dominates every
   `y ∈ Y` while `xᶜ` cofinally dominates `d`.

## Main declarations

- `Papers.arxiv_2606_16937.blockUnion`, `Papers.arxiv_2606_16937.blockUnion_def`,
  `Papers.arxiv_2606_16937.mem_blockUnion_iff`, `Papers.arxiv_2606_16937.blockUnion_mono`,
  `Papers.arxiv_2606_16937.blockUnion_mem_largeSubsets`,
  `Papers.arxiv_2606_16937.blockUnion_mem_splitSubsets`
- `Papers.arxiv_2606_16937.exists_largeSubset_not_leModSmall_blockUnion`,
  `Papers.arxiv_2606_16937.exists_largeSubset_leFreqLarge_blockUnion`
- `Papers.arxiv_2606_16937.exists_largeSubset_blockUnion_and_compl_jump`,
  `Papers.arxiv_2606_16937.exists_largeSubset_blockUnion_and_compl_leFreqLarge`
- `Papers.arxiv_2606_16937.exists_subset_splitSubsets_of_largeSubsets`,
  `Papers.arxiv_2606_16937.exists_splitSubset_not_leModSmall`,
  `Papers.arxiv_2606_16937.exists_splitSubset_leFreqLarge`

## Source correspondence

- `HBS_v1.tex` (`arXiv:2606.16937v1`), Section 4:
  - Lemma 4.12 (L761–853):
    `Papers.arxiv_2606_16937.blockUnion`, `Papers.arxiv_2606_16937.blockUnion_def`,
    `Papers.arxiv_2606_16937.mem_blockUnion_iff`, `Papers.arxiv_2606_16937.blockUnion_mono`,
    `Papers.arxiv_2606_16937.blockUnion_mem_largeSubsets`,
    `Papers.arxiv_2606_16937.exists_largeSubset_leFreqLarge_blockUnion` (strengthened to strict
    jumps in `Papers.arxiv_2606_16937.exists_largeSubset_not_leModSmall_blockUnion`).
  - Lemma 4.13 (L855–886):
    `Papers.arxiv_2606_16937.blockUnion_mem_splitSubsets`,
    `Papers.arxiv_2606_16937.exists_largeSubset_blockUnion_and_compl_leFreqLarge` (strengthened
    to strict jumps in `Papers.arxiv_2606_16937.exists_largeSubset_blockUnion_and_compl_jump`).
  - Lemma 4.14 (L888–907):
    `Papers.arxiv_2606_16937.exists_subset_splitSubsets_of_largeSubsets`,
    `Papers.arxiv_2606_16937.exists_splitSubset_leFreqLarge` (strengthened to strict jumps in
    `Papers.arxiv_2606_16937.exists_splitSubset_not_leModSmall`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16937

open Cardinal Function Order Ordinal Set
open scoped Cardinal Ordinal

universe u

variable {κ : Cardinal.{u}}

/-! ### 1. Block unions and jumping over `< 𝔡_κ`-sized families -/

section BlockUnionAndJumping

/-- The union of half-open blocks `⋃ α ∈ I, Set.Ico (a α) (a (Order.succ α))`. -/
noncomputable def blockUnion (a : κ.ord.ToType → κ.ord.ToType) (I : Set κ.ord.ToType) :
    Set κ.ord.ToType :=
  ⋃ α ∈ I, Set.Ico (a α) (a (Order.succ α))

/-- Unfolding equation for `blockUnion`. -/
theorem blockUnion_def (a : κ.ord.ToType → κ.ord.ToType) (I : Set κ.ord.ToType) :
    blockUnion a I = ⋃ α ∈ I, Set.Ico (a α) (a (Order.succ α)) := by
  rfl

/-- Membership characterization of `blockUnion`. -/
@[simp, grind =]
theorem mem_blockUnion_iff {a : κ.ord.ToType → κ.ord.ToType} {I : Set κ.ord.ToType}
    {ξ : κ.ord.ToType} :
    ξ ∈ blockUnion a I ↔ ∃ α ∈ I, a α ≤ ξ ∧ ξ < a (Order.succ α) := by
  simp only [blockUnion, Set.mem_iUnion, Set.mem_Ico, exists_prop]

/-- Monotonicity of `blockUnion` in the index set. -/
theorem blockUnion_mono {a : κ.ord.ToType → κ.ord.ToType} {I J : Set κ.ord.ToType}
    (hIJ : I ⊆ J) : blockUnion a I ⊆ blockUnion a J := fun _ hξ ↦
  let ⟨α, hαI, h1, h2⟩ := mem_blockUnion_iff.mp hξ
  mem_blockUnion_iff.mpr ⟨α, hIJ hαI, h1, h2⟩

private lemma disjoint_blockUnion_Ico_of_notMem {a : κ.ord.ToType → κ.ord.ToType}
    (ha : StrictMono a) {I : Set κ.ord.ToType} {α : κ.ord.ToType} (hα : α ∉ I) :
    Disjoint (blockUnion a I) (Set.Ico (a α) (a (Order.succ α))) := by
  rw [Set.disjoint_left]; intro ξ hξu hξico
  obtain ⟨β, hβI, hβ1, hβ2⟩ := mem_blockUnion_iff.mp hξu
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · exact hβ2.not_ge ((ha.monotone (Order.succ_le_of_lt hlt)).trans hξico.1)
  · exact hα hβI
  · exact hξico.2.not_ge ((ha.monotone (Order.succ_le_of_lt hgt)).trans hβ1)

/-- For regular `κ`, strictly monotone `a`, and `I ∈ largeSubsets κ`,
`blockUnion a I ∈ largeSubsets κ`. -/
theorem blockUnion_mem_largeSubsets (hκ : κ.IsRegular) {a : κ.ord.ToType → κ.ord.ToType}
    (ha : StrictMono a) {I : Set κ.ord.ToType} (hI : I ∈ largeSubsets κ) :
    blockUnion a I ∈ largeSubsets κ := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  rw [mem_largeSubsets_iff] at hI ⊢
  refine le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_
  have hsub : a '' I ⊆ blockUnion a I := by
    rintro _ ⟨α, hαI, rfl⟩
    exact mem_blockUnion_iff.mpr ⟨α, hαI, le_rfl, ha (Order.lt_succ_of_not_isMax (not_isMax α))⟩
  exact (hI.symm.trans (mk_image_eq ha.injective).symm).trans_le (mk_le_mk_of_subset hsub)

/-- For regular `κ`, strictly monotone `a`, and `I ∈ splitSubsets κ`,
`blockUnion a I ∈ splitSubsets κ`. -/
theorem blockUnion_mem_splitSubsets (hκ : κ.IsRegular) {a : κ.ord.ToType → κ.ord.ToType}
    (ha : StrictMono a) {I : Set κ.ord.ToType} (hI : I ∈ splitSubsets κ) :
    blockUnion a I ∈ splitSubsets κ := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  refine ⟨blockUnion_mem_largeSubsets hκ ha hI.1,
    le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_⟩
  have hsub : a '' Iᶜ ⊆ (blockUnion a I)ᶜ := by
    rintro _ ⟨α, hαc, rfl⟩ hmem
    exact Set.disjoint_left.mp (disjoint_blockUnion_Ico_of_notMem ha hαc) hmem
      ⟨le_rfl, ha (Order.lt_succ_of_not_isMax (not_isMax α))⟩
  exact (hI.2.symm.trans (mk_image_eq ha.injective).symm).trans_le (mk_le_mk_of_subset hsub)

private lemma exists_three_lt_of_four_le {S : Set κ.ord.ToType} (hS : 4 ≤ #S) :
    ∃ γ₁ γ₂ γ₃, γ₁ ∈ S ∧ γ₂ ∈ S ∧ γ₃ ∈ S ∧ γ₁ < γ₂ ∧ γ₂ < γ₃ := by
  have hne₁ : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Cardinal.mk_eq_zero] at hS; exact (by norm_num : ¬ (4 : Cardinal.{u}) ≤ 0) hS
  let γ₁ := WellFounded.min wellFounded_lt S hne₁
  have hγ₁ : γ₁ ∈ S := WellFounded.min_mem wellFounded_lt S hne₁
  have hne₂ : (S \ {γ₁}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have h1 : #S ≤ 1 := (mk_le_mk_of_subset hemp).trans_eq (mk_singleton γ₁)
    exact (by norm_num : ¬ (4 : Cardinal.{u}) ≤ 1) (hS.trans h1)
  let γ₂ := WellFounded.min wellFounded_lt (S \ {γ₁}) hne₂
  have hγ₂_mem : γ₂ ∈ S \ {γ₁} := WellFounded.min_mem wellFounded_lt _ hne₂
  have h12 : γ₁ < γ₂ := lt_of_le_of_ne
    (le_of_not_gt fun hlt ↦ WellFounded.not_lt_min wellFounded_lt S hγ₂_mem.1 hlt)
    (Ne.symm hγ₂_mem.2)
  have hne₃ : (S \ ({γ₁} ∪ {γ₂})).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have h2 : #S ≤ 2 := (mk_le_mk_of_subset hemp).trans
      ((mk_union_le _ _).trans (by rw [mk_singleton, mk_singleton]; norm_num))
    exact (by norm_num : ¬ (4 : Cardinal.{u}) ≤ 2) (hS.trans h2)
  let γ₃ := WellFounded.min wellFounded_lt (S \ ({γ₁} ∪ {γ₂})) hne₃
  have hγ₃_mem : γ₃ ∈ S \ ({γ₁} ∪ {γ₂}) := WellFounded.min_mem wellFounded_lt _ hne₃
  have hγ₃_diff : γ₃ ∈ S \ {γ₁} := ⟨hγ₃_mem.1, fun h ↦ hγ₃_mem.2 (Or.inl h)⟩
  have h23 : γ₂ < γ₃ := lt_of_le_of_ne
    (le_of_not_gt fun hlt ↦ WellFounded.not_lt_min wellFounded_lt (S \ {γ₁}) hγ₃_diff hlt)
    (fun h ↦ hγ₃_mem.2 (Or.inr h.symm))
  exact ⟨γ₁, γ₂, γ₃, hγ₁, hγ₂_mem.1, hγ₃_mem.1, h12, h23⟩

/-- For regular `κ`, a family `Y ⊆ largeSubsets κ` of cardinality `< kappaDominatingNumber κ`, and
`a ∈ largeSubsets κ`, there exists `I ∈ largeSubsets κ` whose block union `d` along `enumLarge a`
strictly exceeds every `y ∈ Y` on `κ`-many coordinates (`¬ LeModSmall κ d y`). -/
theorem exists_largeSubset_not_leModSmall_blockUnion (hκ : κ.IsRegular)
    {Y : Set (Set κ.ord.ToType)} (hYsub : Y ⊆ largeSubsets κ)
    (hYcard : #Y < kappaDominatingNumber κ) {a : Set κ.ord.ToType} (ha : a ∈ largeSubsets κ) :
    ∃ (I : Set κ.ord.ToType) (hI : I ∈ largeSubsets κ),
      ∀ y (hy : y ∈ Y),
        ¬ LeModSmall κ
          (enumLarge hκ (blockUnion_mem_largeSubsets hκ (strictMono_enumLarge hκ ha) hI))
          (enumLarge hκ (hYsub hy)) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  set haBar := dirSupClosure_mem_largeSubsets hκ ha
  set eBar := enumLarge hκ haBar
  have heBar_norm : Order.IsNormal eBar := isNormal_enumLarge_dirSupClosure hκ ha
  have heBar_mono : StrictMono eBar := heBar_norm.strictMono
  let yLift : Y → κ.ord.ToType → κ.ord.ToType :=
    fun p α ↦ Order.succ (enumLarge hκ (hYsub p.2) α)
  let yTilde : Y → κ.ord.ToType → κ.ord.ToType := fun p ↦ iterJump hκ (yLift p)
  have hyTilde_mono : ∀ p : Y, StrictMono (yTilde p) := fun p ↦
    strictMono_iterJump hκ
      ((strictMono_succ_ord_toType hκ.aleph0_le).comp (strictMono_enumLarge hκ (hYsub p.2)))
  let Q : Set (Set κ.ord.ToType) := Set.range fun p : Y ↦ blockQuot (Set.range (yTilde p)) eBar
  have hQsub : Q ⊆ largeSubsets κ := by
    rintro _ ⟨p, rfl⟩
    exact blockQuot_mem_largeSubsets hκ
      (range_mem_largeSubsets_of_strictMono (hyTilde_mono p)) heBar_norm
  obtain ⟨b, hb_mono, hb_big⟩ :=
    exists_strictMono_card_inter_Ioo_ge_four hκ hQsub (mk_range_le.trans_lt hYcard)
  let d' : Set κ.ord.ToType :=
    ⋃ ξ : κ.ord.ToType, Set.Ico (eBar (b ξ)) (eBar (Order.succ (Order.succ (b ξ))))
  have hd'_large : d' ∈ largeSubsets κ := by
    rw [mem_largeSubsets_iff]
    refine le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_
    have hsub : Set.range (fun ξ ↦ eBar (b ξ)) ⊆ d' := by
      rintro _ ⟨ξ, rfl⟩
      exact Set.mem_iUnion.mpr ⟨ξ, le_rfl,
        heBar_mono ((Order.lt_succ_of_not_isMax (not_isMax (b ξ))).trans
          (Order.lt_succ_of_not_isMax (not_isMax _)))⟩
    exact ((mk_ord_toType κ).symm.trans
      (mk_range_eq _ (heBar_mono.comp hb_mono).injective).symm).trans_le (mk_le_mk_of_subset hsub)
  have hd'_gap : ∀ α, Disjoint d'
      (Set.Ico (eBar (Order.succ (Order.succ (b α)))) (eBar (b (Order.succ α)))) := fun α ↦ by
    rw [Set.disjoint_left]; intro z hzd' hzico
    obtain ⟨ξ, hξ1, hξ2⟩ := Set.mem_iUnion.mp hzd'
    by_cases hξα : ξ ≤ α
    · exact hξ2.not_ge ((heBar_mono.monotone
        (Order.succ_le_succ (Order.succ_le_succ (hb_mono.monotone hξα)))).trans hzico.1)
    · exact hzico.2.not_ge ((heBar_mono.monotone
        (hb_mono.monotone (Order.succ_le_of_lt (not_le.mp hξα)))).trans hξ1)
  have hd'_jump : ∀ p : Y,
      ¬ LeModSmall κ (enumLarge hκ hd'_large) (enumLarge hκ (hYsub p.2)) := fun p ↦ by
    rw [not_leModSmall_iff_ltFreqLarge]
    refine le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_
    let J : Set κ.ord.ToType :=
      {α | 4 ≤ #((blockQuot (Set.range (yTilde p)) eBar ∩
        Set.Ioo (b α) (b (Order.succ α)) : Set κ.ord.ToType))}
    have hpoint : ∀ α : J, ∃ β : κ.ord.ToType,
        eBar (b α.1) < β ∧ β < eBar (b (Order.succ α.1)) ∧
        enumLarge hκ (hYsub p.2) β < enumLarge hκ hd'_large β := fun α ↦ by
      obtain ⟨γ₁, γ₂, γ₃, hγ₁, hγ₂, hγ₃, h12, h23⟩ := exists_three_lt_of_four_le α.2
      obtain ⟨_, ⟨η₂, rfl⟩, hη₂_lo, hη₂_hi⟩ := mem_blockQuot_iff.mp hγ₂.1
      obtain ⟨_, ⟨η₃, rfl⟩, hη₃_lo, hη₃_hi⟩ := mem_blockQuot_iff.mp hγ₃.1
      have h23_le : Order.succ γ₂ ≤ γ₃ := Order.succ_le_of_lt h23
      have hη_lt : η₂ < η₃ := (hyTilde_mono p).lt_iff_lt.mp
        (hη₂_hi.trans_le ((heBar_mono.monotone h23_le).trans hη₃_lo))
      have hlt_left : enumLarge hκ (hYsub p.2) (yTilde p η₂) < eBar (b (Order.succ α.1)) := by
        calc enumLarge hκ (hYsub p.2) (yTilde p η₂)
            < yLift p (yTilde p η₂) := Order.lt_succ_of_not_isMax (not_isMax _)
          _ < Order.succ (yLift p (yTilde p η₂)) := Order.lt_succ_of_not_isMax (not_isMax _)
          _ = yTilde p (Order.succ η₂) := (iterJump_succ hκ (yLift p) η₂).symm
          _ ≤ yTilde p η₃ := (hyTilde_mono p).monotone (Order.succ_le_of_lt hη_lt)
          _ < eBar (Order.succ γ₃) := hη₃_hi
          _ ≤ eBar (b (Order.succ α.1)) := heBar_mono.monotone (Order.succ_le_of_lt hγ₃.2.2)
      have h0_le : Order.succ (Order.succ (b α.1)) ≤ γ₂ :=
        Order.succ_le_of_lt ((Order.succ_le_of_lt hγ₁.2.1).trans_lt h12)
      have hge_d' : eBar (b (Order.succ α.1)) ≤ enumLarge hκ hd'_large (yTilde p η₂) := by
        by_contra! hlt_d'
        exact Set.disjoint_left.mp (hd'_gap α.1) (enumLarge_mem hκ hd'_large _)
          ⟨((heBar_mono.monotone h0_le).trans hη₂_lo).trans (id_le_enumLarge hκ hd'_large _),
           hlt_d'⟩
      exact ⟨yTilde p η₂, (heBar_mono (hγ₁.2.1.trans h12)).trans_le hη₂_lo,
        hη₂_hi.trans (heBar_mono (h23_le.trans_lt hγ₃.2.2)), hlt_left.trans_le hge_d'⟩
    choose β hβ_lo hβ_hi hβ_lt using hpoint
    have hβ_mono : StrictMono β := fun α₁ α₂ hlt ↦
      (hβ_hi α₁).trans ((heBar_mono.monotone
        (hb_mono.monotone (Order.succ_le_of_lt hlt))).trans_lt (hβ_lo α₂))
    let φ : J → ↥{ξ : κ.ord.ToType | enumLarge hκ (hYsub p.2) ξ < enumLarge hκ hd'_large ξ} :=
      fun α ↦ ⟨β α, hβ_lt α⟩
    exact (hb_big _ ⟨p, rfl⟩).symm.trans_le
      (mk_le_of_injective (f := φ) fun _ _ h ↦ hβ_mono.injective (congrArg Subtype.val h))
  let I : Set κ.ord.ToType :=
    {γ : κ.ord.ToType | Set.Ico (enumLarge hκ ha γ) (enumLarge hκ ha (Order.succ γ)) ⊆ d'}
  have hI_mem : ∀ ξ : κ.ord.ToType, ∃ γ ∈ I, enumLarge hκ ha γ = eBar (Order.succ (b ξ)) := by
    intro ξ
    have hmem : eBar (Order.succ (b ξ)) ∈ Set.range (enumLarge hκ ha) := by
      rw [range_enumLarge]; exact enumLarge_dirSupClosure_succ_mem hκ ha (b ξ)
    obtain ⟨γ, hγ⟩ := hmem
    have hγsucc : enumLarge hκ ha (Order.succ γ) = eBar (Order.succ (Order.succ (b ξ))) :=
      enumLarge_succ_eq_of_eq_dirSupClosure hκ ha hγ
    refine ⟨γ, fun z ⟨hz1, hz2⟩ ↦ Set.mem_iUnion.mpr
      ⟨ξ, (heBar_mono.monotone (Order.le_succ (b ξ))).trans (hγ ▸ hz1), hγsucc ▸ hz2⟩, hγ⟩
  choose γI hγI_mem hγI_eq using hI_mem
  have hI_large : I ∈ largeSubsets κ := by
    rw [mem_largeSubsets_iff]
    refine le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_
    let ψ : κ.ord.ToType → I := fun ξ ↦ ⟨γI ξ, hγI_mem ξ⟩
    have hinj : Injective ψ := fun ξ₁ ξ₂ h ↦ by
      have hγeq : γI ξ₁ = γI ξ₂ := congrArg Subtype.val h
      have h1 : eBar (Order.succ (b ξ₁)) = eBar (Order.succ (b ξ₂)) := by
        rw [← hγI_eq ξ₁, ← hγI_eq ξ₂, hγeq]
      exact hb_mono.injective ((strictMono_succ_ord_toType hκ.aleph0_le).injective
        (heBar_mono.injective h1))
    exact (mk_ord_toType κ).symm.trans_le (mk_le_of_injective hinj)
  have hd_sub : blockUnion (enumLarge hκ ha) I ⊆ d' := fun z hz ↦ by
    obtain ⟨γ, hγI, hz1, hz2⟩ := mem_blockUnion_iff.mp hz; exact hγI ⟨hz1, hz2⟩
  have hd_large := blockUnion_mem_largeSubsets hκ (strictMono_enumLarge hκ ha) hI_large
  refine ⟨I, hI_large, fun y hyY ↦ ?_⟩
  have hanti := enumLarge_anti hκ hd_large hd'_large hd_sub
  have hlt := not_leModSmall_iff_ltFreqLarge.mp (hd'_jump ⟨y, hyY⟩)
  rw [not_leModSmall_iff_ltFreqLarge]
  exact le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ))
    (hlt.symm.trans_le (mk_le_mk_of_subset fun ξ hξ ↦ lt_of_lt_of_le hξ (hanti ξ)))

/-- For regular `κ`, a family `Y ⊆ largeSubsets κ` of cardinality `< kappaDominatingNumber κ`, and
`a ∈ largeSubsets κ`, there exists `I ∈ largeSubsets κ` whose block union along `enumLarge a`
cofinally dominates every `y ∈ Y`. -/
theorem exists_largeSubset_leFreqLarge_blockUnion (hκ : κ.IsRegular)
    {Y : Set (Set κ.ord.ToType)} (hYsub : Y ⊆ largeSubsets κ)
    (hYcard : #Y < kappaDominatingNumber κ) {a : Set κ.ord.ToType} (ha : a ∈ largeSubsets κ) :
    ∃ (I : Set κ.ord.ToType) (hI : I ∈ largeSubsets κ),
      ∀ y (hy : y ∈ Y),
        LeFreqLarge κ (enumLarge hκ (hYsub hy))
          (enumLarge hκ (blockUnion_mem_largeSubsets hκ (strictMono_enumLarge hκ ha) hI)) := by
  obtain ⟨I, hI, hjump⟩ := exists_largeSubset_not_leModSmall_blockUnion hκ hYsub hYcard ha
  exact ⟨I, hI, fun y hy ↦ leFreqLarge_of_not_leModSmall (hjump y hy)⟩

end BlockUnionAndJumping

/-! ### 2. Simultaneous jumping by a block union and its complement -/

section SimultaneousJumping

/-- For regular `κ` and `d ∈ largeSubsets κ`, there exists `a ∈ largeSubsets κ` such that for
every `I ∈ splitSubsets κ`, both the block union `x = blockUnion (enumLarge hκ ha) I` and its
complement `xᶜ` strictly exceed `enumLarge hκ hd` on `κ`-many coordinates. -/
theorem exists_largeSubset_blockUnion_and_compl_jump (hκ : κ.IsRegular)
    {d : Set κ.ord.ToType} (hd : d ∈ largeSubsets κ) :
    ∃ (a : Set κ.ord.ToType) (ha : a ∈ largeSubsets κ),
      ∀ (I : Set κ.ord.ToType) (hI : I ∈ splitSubsets κ),
        let hx := blockUnion_mem_splitSubsets hκ (strictMono_enumLarge hκ ha) hI
        ¬ LeModSmall κ (enumLarge hκ hx.1) (enumLarge hκ hd) ∧
        ¬ LeModSmall κ (enumLarge hκ hx.2) (enumLarge hκ hd) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  let d' : κ.ord.ToType → κ.ord.ToType := fun α ↦ Order.succ (enumLarge hκ hd α)
  let f : κ.ord.ToType → κ.ord.ToType := iterJump hκ d'
  have hf_mono : StrictMono f := strictMono_iterJump hκ
    ((strictMono_succ_ord_toType hκ.aleph0_le).comp (strictMono_enumLarge hκ hd))
  have ha : Set.range f ∈ largeSubsets κ := range_mem_largeSubsets_of_strictMono hf_mono
  have hea : enumLarge hκ ha = f := enumLarge_range hκ hf_mono
  refine ⟨Set.range f, ha, fun I hI ↦ ?_⟩
  dsimp only
  set hx := blockUnion_mem_splitSubsets hκ (strictMono_enumLarge hκ ha) hI
  have hstep : ∀ α, enumLarge hκ hd (f α) < f (Order.succ α) := fun α ↦ by
    calc enumLarge hκ hd (f α)
        < d' (f α) := Order.lt_succ_of_not_isMax (not_isMax _)
      _ < Order.succ (d' (f α)) := Order.lt_succ_of_not_isMax (not_isMax _)
      _ = f (Order.succ α) := (iterJump_succ hκ d' α).symm
  refine ⟨?_, ?_⟩
  · rw [not_leModSmall_iff_ltFreqLarge]
    refine le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_
    have hsub : f '' Iᶜ ⊆ {ξ : κ.ord.ToType | enumLarge hκ hd ξ < enumLarge hκ hx.1 ξ} := by
      rintro _ ⟨α, hαc, rfl⟩
      refine (hstep α).trans_le (le_of_not_gt fun hlt ↦ ?_)
      exact Set.disjoint_left.mp (disjoint_blockUnion_Ico_of_notMem (strictMono_enumLarge hκ ha)
        hαc) (enumLarge_mem hκ hx.1 (f α))
        ⟨(congrFun hea α).symm ▸ id_le_enumLarge hκ hx.1 (f α),
         (congrFun hea (Order.succ α)).symm ▸ hlt⟩
    exact (hI.2.symm.trans (mk_image_eq hf_mono.injective).symm).trans_le (mk_le_mk_of_subset hsub)
  · rw [not_leModSmall_iff_ltFreqLarge]
    refine le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_
    have hsub : f '' I ⊆ {ξ : κ.ord.ToType | enumLarge hκ hd ξ < enumLarge hκ hx.2 ξ} := by
      rintro _ ⟨α, hαI, rfl⟩
      refine (hstep α).trans_le (le_of_not_gt fun hlt ↦ enumLarge_mem hκ hx.2 (f α) ?_)
      exact mem_blockUnion_iff.mpr ⟨α, hαI,
        (congrFun hea α).symm ▸ id_le_enumLarge hκ hx.2 (f α),
        (congrFun hea (Order.succ α)).symm ▸ hlt⟩
    exact (hI.1.symm.trans (mk_image_eq hf_mono.injective).symm).trans_le (mk_le_mk_of_subset hsub)

/-- For regular `κ` and `d ∈ largeSubsets κ`, there exists `a ∈ largeSubsets κ` such that for
every `I ∈ splitSubsets κ`, both `x = blockUnion (enumLarge hκ ha) I` and `xᶜ` cofinally dominate
`enumLarge hκ hd`. -/
theorem exists_largeSubset_blockUnion_and_compl_leFreqLarge (hκ : κ.IsRegular)
    {d : Set κ.ord.ToType} (hd : d ∈ largeSubsets κ) :
    ∃ (a : Set κ.ord.ToType) (ha : a ∈ largeSubsets κ),
      ∀ (I : Set κ.ord.ToType) (hI : I ∈ splitSubsets κ),
        let hx := blockUnion_mem_splitSubsets hκ (strictMono_enumLarge hκ ha) hI
        LeFreqLarge κ (enumLarge hκ hd) (enumLarge hκ hx.1) ∧
        LeFreqLarge κ (enumLarge hκ hd) (enumLarge hκ hx.2) := by
  obtain ⟨a, ha, hjump⟩ := exists_largeSubset_blockUnion_and_compl_jump hκ hd
  exact ⟨a, ha, fun I hI ↦
    ⟨leFreqLarge_of_not_leModSmall (hjump I hI).1,
     leFreqLarge_of_not_leModSmall (hjump I hI).2⟩⟩

end SimultaneousJumping

/-! ### 3. Special splitting dominating sets -/

section SpecialSplittingSet

/-- For regular `κ`, every `I ∈ largeSubsets κ` contains a subset `I' ∈ splitSubsets κ`. -/
theorem exists_subset_splitSubsets_of_largeSubsets (hκ : κ.IsRegular)
    {I : Set κ.ord.ToType} (hI : I ∈ largeSubsets κ) :
    ∃ I' ⊆ I, I' ∈ splitSubsets κ := by
  have heq : #(κ.ord.ToType ⊕ κ.ord.ToType) = #I := by
    rw [mk_sum, mk_ord_toType, Cardinal.lift_id, Cardinal.add_eq_left hκ.aleph0_le le_rfl,
      mem_largeSubsets_iff.mp hI]
  let e : κ.ord.ToType ⊕ κ.ord.ToType ≃ I := Classical.choice (Cardinal.eq.mp heq)
  let fL : κ.ord.ToType → κ.ord.ToType := fun α ↦ (e (Sum.inl α)).1
  let fR : κ.ord.ToType → κ.ord.ToType := fun α ↦ (e (Sum.inr α)).1
  have hfL_inj : Injective fL := fun α β h ↦ Sum.inl.inj (e.injective (Subtype.ext h))
  have hfR_inj : Injective fR := fun α β h ↦ Sum.inr.inj (e.injective (Subtype.ext h))
  refine ⟨Set.range fL, by rintro _ ⟨α, rfl⟩; exact (e (Sum.inl α)).2,
    by rw [mk_range_eq fL hfL_inj, mk_ord_toType],
    le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_⟩
  have hsub : Set.range fR ⊆ (Set.range fL)ᶜ := by
    rintro _ ⟨α, rfl⟩ ⟨β, hβ⟩; exact Sum.inl_ne_inr (e.injective (Subtype.ext hβ))
  exact ((mk_ord_toType κ).symm.trans (mk_range_eq fR hfR_inj).symm).trans_le
    (mk_le_mk_of_subset hsub)

/-- For regular `κ`, `Y ⊆ largeSubsets κ` with `#Y < kappaDominatingNumber κ`, and
`d ∈ largeSubsets κ`, there exists `x ∈ splitSubsets κ` such that `x` strictly exceeds every
`y ∈ Y` on `κ`-many coordinates and `xᶜ` strictly exceeds `d` on `κ`-many coordinates. -/
theorem exists_splitSubset_not_leModSmall (hκ : κ.IsRegular)
    {Y : Set (Set κ.ord.ToType)} (hYsub : Y ⊆ largeSubsets κ)
    (hYcard : #Y < kappaDominatingNumber κ) {d : Set κ.ord.ToType} (hd : d ∈ largeSubsets κ) :
    ∃ (x : Set κ.ord.ToType) (hx : x ∈ splitSubsets κ),
      (∀ y (hy : y ∈ Y), ¬ LeModSmall κ (enumLarge hκ hx.1) (enumLarge hκ (hYsub hy))) ∧
      ¬ LeModSmall κ (enumLarge hκ hx.2) (enumLarge hκ hd) := by
  obtain ⟨a, ha, ha_jump⟩ := exists_largeSubset_blockUnion_and_compl_jump hκ hd
  obtain ⟨I, hI, hI_jump⟩ := exists_largeSubset_not_leModSmall_blockUnion hκ hYsub hYcard ha
  obtain ⟨I', hI'sub, hI'split⟩ := exists_subset_splitSubsets_of_largeSubsets hκ hI
  set x₀_large := blockUnion_mem_largeSubsets hκ (strictMono_enumLarge hκ ha) hI
  set hx := blockUnion_mem_splitSubsets hκ (strictMono_enumLarge hκ ha) hI'split
  have hanti := enumLarge_anti hκ hx.1 x₀_large (blockUnion_mono hI'sub)
  refine ⟨blockUnion (enumLarge hκ ha) I', hx, fun y hyY ↦ ?_, (ha_jump I' hI'split).2⟩
  have hlt := not_leModSmall_iff_ltFreqLarge.mp (hI_jump y hyY)
  rw [not_leModSmall_iff_ltFreqLarge]
  exact le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ))
    (hlt.symm.trans_le (mk_le_mk_of_subset fun ξ hξ ↦ lt_of_lt_of_le hξ (hanti ξ)))

/-- For regular `κ`, `Y ⊆ largeSubsets κ` with `#Y < kappaDominatingNumber κ`, and
`d ∈ largeSubsets κ`, there exists `x ∈ splitSubsets κ` such that `x` cofinally dominates every
`y ∈ Y` and `xᶜ` cofinally dominates `d`. -/
theorem exists_splitSubset_leFreqLarge (hκ : κ.IsRegular)
    {Y : Set (Set κ.ord.ToType)} (hYsub : Y ⊆ largeSubsets κ)
    (hYcard : #Y < kappaDominatingNumber κ) {d : Set κ.ord.ToType} (hd : d ∈ largeSubsets κ) :
    ∃ (x : Set κ.ord.ToType) (hx : x ∈ splitSubsets κ),
      (∀ y (hy : y ∈ Y), LeFreqLarge κ (enumLarge hκ (hYsub hy)) (enumLarge hκ hx.1)) ∧
      LeFreqLarge κ (enumLarge hκ hd) (enumLarge hκ hx.2) := by
  obtain ⟨x, hx, hY, hd'⟩ := exists_splitSubset_not_leModSmall hκ hYsub hYcard hd
  exact ⟨x, hx, fun y hy ↦ leFreqLarge_of_not_leModSmall (hY y hy),
    leFreqLarge_of_not_leModSmall hd'⟩

end SpecialSplittingSet

end Papers.arxiv_2606_16937
