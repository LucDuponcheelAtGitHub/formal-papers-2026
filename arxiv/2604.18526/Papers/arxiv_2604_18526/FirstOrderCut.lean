module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abilio Rodrigues, Marcelo E. Coniglio,
   "Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth",
   arXiv:2604.18526 (v1), https://arxiv.org/abs/2604.18526. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18526.FirstOrderDeduction
import Mathlib.Data.Set.Finite.Lattice

/-!
# Compactness, Cut Elimination, and Mutual Derivability in $ND_{QF}$

This module proves syntactic compactness (`NDQF.iff_exists_finite_subset`), simultaneous and
single-premise cut (`NDQF.cut`, `NDQF.cut_insert` under `[Infinite L.Constants]`), and mutual
derivability (`QFormula.MutuallyDerivable`) for `NDQF`.

## Main declarations

- `NDQF.iff_exists_finite_subset`: finite support (syntactic compactness) of `NDQF`.
- `NDQF.cut`, `NDQF.cut_insert`: cut elimination for `NDQF` when `L.Constants` is infinite.
- `QFormula.MutuallyDerivable`, `QFormula.equivalence_mutuallyDerivable_qsent`: mutual
  derivability relation on sentences.

## Source correspondence

`QLETF+.tex`:
- **Section 4.1**, **Definition 4.1**: standard natural-deduction compactness and cut metatheory
  supporting **Section 4.4** (Theorem 4.18) and **Section 5** (Theorem 5.4).

-/

universe u v

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

section CompactnessCut
variable {L : Language.{u, v}}

/-! ### 1. Syntactic Compactness (Finite Support) -/

private lemma qfs_u {Γ : Set (QFormula L)} {A B : QFormula L}
    (ih : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ A) (rule : ∀ {Δ}, NDQF Δ A → NDQF Δ B) :
    ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ B := let ⟨Δ, hs, hf, h⟩ := ih; ⟨Δ, hs, hf, rule h⟩

private lemma qfs_b {Γ : Set (QFormula L)} {A B C : QFormula L}
    (ih1 : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ A) (ih2 : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ B)
    (rule : ∀ {Δ}, NDQF Δ A → NDQF Δ B → NDQF Δ C) : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ C := by
  rcases ih1 with ⟨Δ₁, hs1, hf1, h1⟩; rcases ih2 with ⟨Δ₂, hs2, hf2, h2⟩
  exact ⟨Δ₁ ∪ Δ₂, Set.union_subset hs1 hs2, hf1.union hf2,
    rule (h1.mono Set.subset_union_left) (h2.mono Set.subset_union_right)⟩

private lemma qfs_e {Γ : Set (QFormula L)} {M X Y C : QFormula L}
    (ih1 : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ M) (ih2 : ∃ Δ ⊆ insert X Γ, Δ.Finite ∧ NDQF Δ C)
    (ih3 : ∃ Δ ⊆ insert Y Γ, Δ.Finite ∧ NDQF Δ C)
    (rule : ∀ {Δ}, NDQF Δ M → NDQF (insert X Δ) C → NDQF (insert Y Δ) C → NDQF Δ C) :
    ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ C := by
  classical
  rcases ih1 with ⟨Δ₁, hs1, hf1, h1⟩; rcases ih2 with ⟨Δ₂, hs2, hf2, h2⟩
  rcases ih3 with ⟨Δ₃, hs3, hf3, h3⟩
  refine ⟨Δ₁ ∪ (Δ₂ \ {X}) ∪ (Δ₃ \ {Y}),
    Set.union_subset (Set.union_subset hs1 (Set.sdiff_singleton_subset_iff.mpr hs2))
      (Set.sdiff_singleton_subset_iff.mpr hs3), (hf1.union hf2.sdiff).union hf3.sdiff,
    rule (h1.mono (Set.subset_union_left.trans Set.subset_union_left))
      (h2.mono fun z hz ↦ ?_) (h3.mono fun z hz ↦ ?_)⟩
  · rcases eq_or_ne z X with rfl | hzx
    · exact Set.mem_insert z _
    · exact Set.mem_insert_of_mem X (Set.mem_union_left _ (Set.mem_union_right _ ⟨hz, hzx⟩))
  · rcases eq_or_ne z Y with rfl | hzy
    · exact Set.mem_insert z _
    · exact Set.mem_insert_of_mem Y (Set.mem_union_right _ ⟨hz, hzy⟩)

private lemma qfs_qe {Γ : Set (QFormula L)} {M X C : QFormula L}
    (ih1 : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ M) (ih2 : ∃ Δ ⊆ insert X Γ, Δ.Finite ∧ NDQF Δ C)
    (rule : ∀ {Δ}, Δ ⊆ Γ → NDQF Δ M → NDQF (insert X Δ) C → NDQF Δ C) :
    ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ C := by
  classical
  rcases ih1 with ⟨Δ₁, hs1, hf1, h1⟩; rcases ih2 with ⟨Δ₂, hs2, hf2, h2⟩
  have hsub : Δ₁ ∪ (Δ₂ \ {X}) ⊆ Γ :=
    Set.union_subset hs1 (Set.sdiff_singleton_subset_iff.mpr hs2)
  refine ⟨Δ₁ ∪ (Δ₂ \ {X}), hsub, hf1.union hf2.sdiff,
    rule hsub (h1.mono Set.subset_union_left) (h2.mono fun z hz ↦ ?_)⟩
  rcases eq_or_ne z X with rfl | hzx
  · exact Set.mem_insert z _
  · exact Set.mem_insert_of_mem X (Set.mem_union_right _ ⟨hz, hzx⟩)

/-- Syntactic compactness (finite support) of `NDQF`: `Γ ⊢_{QF} A` iff `Δ ⊢_{QF} A` for some
finite `Δ ⊆ Γ`. -/
theorem NDQF.iff_exists_finite_subset {Γ : Set (QFormula L)} {A : QFormula L} :
    NDQF Γ A ↔ ∃ Δ ⊆ Γ, Δ.Finite ∧ NDQF Δ A := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hs, _, hΔ⟩ ↦ hΔ.mono hs⟩
  induction h with
  | ax hm hs => exact ⟨_, Set.singleton_subset_iff.mpr hm, Set.finite_singleton _,
      .ax (Set.mem_singleton _) hs⟩
  | weak hsub _ ih => rcases ih with ⟨Δ, hs, hf, hΔ⟩; exact ⟨Δ, hs.trans hsub, hf, hΔ⟩
  | andIntro _ _ i1 i2 => exact qfs_b i1 i2 .andIntro
  | andElimLeft _ i => exact qfs_u i .andElimLeft
  | andElimRight _ i => exact qfs_u i .andElimRight
  | orIntroLeft hsB _ i => exact qfs_u i (.orIntroLeft hsB)
  | orIntroRight hsA _ i => exact qfs_u i (.orIntroRight hsA)
  | orElim _ _ _ i1 i2 i3 => exact qfs_e i1 i2 i3 .orElim
  | negAndIntroLeft hsB _ i => exact qfs_u i (.negAndIntroLeft hsB)
  | negAndIntroRight hsA _ i => exact qfs_u i (.negAndIntroRight hsA)
  | negAndElim _ _ _ i1 i2 i3 => exact qfs_e i1 i2 i3 .negAndElim
  | negOrIntro _ _ i1 i2 => exact qfs_b i1 i2 .negOrIntro
  | negOrElimLeft _ i => exact qfs_u i .negOrElimLeft
  | negOrElimRight _ i => exact qfs_u i .negOrElimRight
  | dnIntro _ i => exact qfs_u i .dnIntro
  | dnElim _ i => exact qfs_u i .dnElim
  | expCon hsB _ _ _ i1 i2 i3 =>
    rcases i1 with ⟨Δ₁, s1, f1, h1⟩; rcases i2 with ⟨Δ₂, s2, f2, h2⟩
    rcases i3 with ⟨Δ₃, s3, f3, h3⟩
    exact ⟨Δ₁ ∪ Δ₂ ∪ Δ₃, Set.union_subset (Set.union_subset s1 s2) s3, (f1.union f2).union f3,
      .expCon hsB (h1.mono (Set.subset_union_left.trans Set.subset_union_left))
        (h2.mono (Set.subset_union_right.trans Set.subset_union_left))
        (h3.mono Set.subset_union_right)⟩
  | pemCon _ i => exact qfs_u i .pemCon
  | conConIntro hsA => exact ⟨∅, Set.empty_subset _, Set.finite_empty, .conConIntro hsA⟩
  | conNegIntro _ i => exact qfs_u i .conNegIntro
  | conNegElim _ i => exact qfs_u i .conNegElim
  | andPosIntro _ _ i1 i2 => exact qfs_b i1 i2 .andPosIntro
  | andNegIntroLeft hsB _ i => exact qfs_u i (.andNegIntroLeft hsB)
  | andNegIntroRight hsA _ i => exact qfs_u i (.andNegIntroRight hsA)
  | orPosIntroLeft hsB _ i => exact qfs_u i (.orPosIntroLeft hsB)
  | orPosIntroRight hsA _ i => exact qfs_u i (.orPosIntroRight hsA)
  | orNegIntro _ _ i1 i2 => exact qfs_b i1 i2 .orNegIntro
  | andPosElimLeft _ i => exact qfs_u i .andPosElimLeft
  | andPosElimRight _ i => exact qfs_u i .andPosElimRight
  | andNegElim _ _ _ i1 i2 i3 => exact qfs_e i1 i2 i3 .andNegElim
  | orPosElim _ _ _ i1 i2 i3 => exact qfs_e i1 i2 i3 .orPosElim
  | orNegElimLeft _ i => exact qfs_u i .orNegElimLeft
  | orNegElimRight _ i => exact qfs_u i .orNegElimRight
  | allIntro hs hcA hcΓ _ i =>
    rcases i with ⟨Δ, s, f, hΔ⟩
    exact ⟨Δ, s, f, .allIntro hs hcA (fun G hG ↦ hcΓ G (s hG)) hΔ⟩
  | allElim c _ i => exact qfs_u i (.allElim c)
  | exIntro c hs _ i => exact qfs_u i (.exIntro c hs)
  | exElim hcA hcC hcΓ _ _ i1 i2 =>
    exact qfs_qe i1 i2 fun s ↦ .exElim hcA hcC fun G hG ↦ hcΓ G (s hG)
  | negAllIntro c hs _ i => exact qfs_u i (.negAllIntro c hs)
  | negAllElim hcA hcC hcΓ _ _ i1 i2 =>
    exact qfs_qe i1 i2 fun s ↦ .negAllElim hcA hcC fun G hG ↦ hcΓ G (s hG)
  | negExIntro hs hcA hcΓ _ i =>
    rcases i with ⟨Δ, s, f, hΔ⟩
    exact ⟨Δ, s, f, .negExIntro hs hcA (fun G hG ↦ hcΓ G (s hG)) hΔ⟩
  | negExElim c _ i => exact qfs_u i (.negExElim c)
  | cd hsB _ i => exact qfs_u i (.cd hsB)
  | allPosRelIntro hs hcA hcΓ _ i =>
    rcases i with ⟨Δ, s, f, hΔ⟩
    exact ⟨Δ, s, f, .allPosRelIntro hs hcA (fun G hG ↦ hcΓ G (s hG)) hΔ⟩
  | allPosRelElim c _ i => exact qfs_u i (.allPosRelElim c)
  | exPosRelIntro c hs _ i => exact qfs_u i (.exPosRelIntro c hs)
  | exPosRelElim hcA hcC hcΓ _ _ i1 i2 =>
    exact qfs_qe i1 i2 fun s ↦ .exPosRelElim hcA hcC fun G hG ↦ hcΓ G (s hG)
  | allNegRelIntro c hs _ i => exact qfs_u i (.allNegRelIntro c hs)
  | allNegRelElim hcA hcC hcΓ _ _ i1 i2 =>
    exact qfs_qe i1 i2 fun s ↦ .allNegRelElim hcA hcC fun G hG ↦ hcΓ G (s hG)
  | exNegRelIntro hs hcA hcΓ _ i =>
    rcases i with ⟨Δ, s, f, hΔ⟩
    exact ⟨Δ, s, f, .exNegRelIntro hs hcA (fun G hG ↦ hcΓ G (s hG)) hΔ⟩
  | exNegRelElim c _ i => exact qfs_u i (.exNegRelElim c)
  | cdPosRel hsB _ i => exact qfs_u i (.cdPosRel hsB)

/-! ### 2. Cut Elimination and Mutual Derivability -/

private lemma mapConst_swap_eq_of_notMem {L : Language.{u, v}} [DecidableEq L.Constants]
    (π : Equiv.Perm L.Constants) {c d : L.Constants} {X : QFormula L}
    (hcX : c ∉ X.consts) (hdX : d ∉ (X.mapConst π).consts) :
    X.mapConst (π.trans (Equiv.swap d (π c))) = X.mapConst π := by
  refine QFormula.mapConst_eq_of_eqOn fun b hb ↦ ?_
  have hbc : π b ≠ π c := π.injective.ne fun h ↦ hcX (h ▸ hb)
  have hbd : π b ≠ d := fun h ↦ hdX (h ▸ QFormula.consts_mapConst π X ▸ Set.mem_image_of_mem _ hb)
  exact Equiv.swap_apply_of_ne_of_ne hbd hbc

private lemma exists_fresh_perm [DecidableEq L.Constants] [Infinite L.Constants]
    {Γ Δ : Set (QFormula L)} (hΓ : Γ.Finite) (hΔ : Δ.Finite) (π : Equiv.Perm L.Constants)
    (c : L.Constants) (A C : QFormula L) (hcA : c ∉ A.consts) (hcC : c ∉ C.consts)
    (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
    ∃ d : L.Constants, d ∉ (A.mapConst π).consts ∧ d ∉ (C.mapConst π).consts ∧
      (∀ D ∈ Δ, d ∉ D.consts) ∧
      (π.trans (Equiv.swap d (π c))) c = d ∧
      A.mapConst (π.trans (Equiv.swap d (π c))) = A.mapConst π ∧
      C.mapConst (π.trans (Equiv.swap d (π c))) = C.mapConst π ∧
      ∀ G ∈ Γ, G.mapConst (π.trans (Equiv.swap d (π c))) = G.mapConst π := by
  let S := (A.mapConst π).consts ∪ (C.mapConst π).consts ∪
    (⋃ G ∈ Γ, (G.mapConst π).consts) ∪ (⋃ D ∈ Δ, D.consts)
  have hS : S.Finite := (((A.mapConst π).consts_finite.union
    (C.mapConst π).consts_finite).union (hΓ.biUnion fun G _ ↦ (G.mapConst π).consts_finite)).union
    (hΔ.biUnion fun D _ ↦ D.consts_finite)
  obtain ⟨d, hd⟩ := hS.infinite_compl.nonempty
  have hdA : d ∉ (A.mapConst π).consts := fun hm ↦ hd (.inl (.inl (.inl hm)))
  have hdC : d ∉ (C.mapConst π).consts := fun hm ↦ hd (.inl (.inl (.inr hm)))
  have hdΓ : ∀ G ∈ Γ, d ∉ (G.mapConst π).consts :=
    fun G hG hm ↦ hd (.inl (.inr (Set.mem_biUnion hG hm)))
  have hdΔ : ∀ D ∈ Δ, d ∉ D.consts := fun D hD hm ↦ hd (.inr (Set.mem_biUnion hD hm))
  exact ⟨d, hdA, hdC, hdΔ, Equiv.swap_apply_right d (π c),
    mapConst_swap_eq_of_notMem π hcA hdA, mapConst_swap_eq_of_notMem π hcC hdC,
    fun G hG ↦ mapConst_swap_eq_of_notMem π (hcΓ G hG) (hdΓ G hG)⟩

private lemma step_perm_cut {L : Language.{u, v}} {Γ Δ : Set (QFormula L)}
    (π : Equiv.Perm L.Constants) {X : QFormula L} (hXs : (X.mapConst π).IsSent)
    (hΔ : ∀ B ∈ Γ, B.IsSent → NDQF Δ (B.mapConst π)) :
    ∀ B ∈ insert X Γ, B.IsSent → NDQF (insert (X.mapConst π) Δ) (B.mapConst π) := by
  intro B hB hBs
  rcases Set.mem_insert_iff.mp hB with rfl | hBG
  · exact .ax (Set.mem_insert _ _) hXs
  · exact (hΔ B hBG hBs).weak (Set.subset_insert _ _)

private lemma ndqf_perm_cut_aux [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (h : NDQF Γ A) : Γ.Finite → ∀ π : Equiv.Perm L.Constants, ∀ {Δ : Set (QFormula L)},
      Δ.Finite → (∀ B ∈ Γ, B.IsSent → NDQF Δ (B.mapConst π)) → NDQF Δ (A.mapConst π) := by
  classical
  induction h with
  | ax hm hs => intro _ _ _ _ hΔ; exact hΔ _ hm hs
  | weak hsub _ ih =>
    intro hΓfin π Δ hΔfin hΔ; exact ih (hΓfin.subset hsub) π hΔfin fun B hB ↦ hΔ B (hsub hB)
  | andIntro _ _ i1 i2 =>
    intro hΓfin π Δ hΔfin hΔ; exact .andIntro (i1 hΓfin π hΔfin hΔ) (i2 hΓfin π hΔfin hΔ)
  | andElimLeft _ i => intro hΓ π Δ hΔ h; exact .andElimLeft (i hΓ π hΔ h)
  | andElimRight _ i => intro hΓ π Δ hΔ h; exact .andElimRight (i hΓ π hΔ h)
  | orIntroLeft hsB _ i =>
    intro hΓ π Δ hΔ h
    exact .orIntroLeft ((QFormula.isSent_mapConst _ _).mpr hsB) (i hΓ π hΔ h)
  | orIntroRight hsA _ i =>
    intro hΓ π Δ hΔ h
    exact .orIntroRight ((QFormula.isSent_mapConst _ _).mpr hsA) (i hΓ π hΔ h)
  | @orElim Γ A B _ _ _ _ i1 i2 i3 =>
    intro hΓ π Δ hΔ h
    have ih1 := i1 hΓ π hΔ h
    have hAB := (QFormula.isSent_or _ _).mp ih1.isSent
    exact .orElim ih1 (i2 (hΓ.insert A) π (hΔ.insert _) (step_perm_cut π hAB.1 h))
      (i3 (hΓ.insert B) π (hΔ.insert _) (step_perm_cut π hAB.2 h))
  | negAndIntroLeft hsB _ i =>
    intro hΓ π Δ hΔ h
    exact .negAndIntroLeft ((QFormula.isSent_mapConst _ _).mpr hsB) (i hΓ π hΔ h)
  | negAndIntroRight hsA _ i =>
    intro hΓ π Δ hΔ h
    exact .negAndIntroRight ((QFormula.isSent_mapConst _ _).mpr hsA) (i hΓ π hΔ h)
  | @negAndElim Γ A B _ _ _ _ i1 i2 i3 =>
    intro hΓ π Δ hΔ h
    have ih1 := i1 hΓ π hΔ h
    have hAB := (QFormula.isSent_and _ _).mp ((QFormula.isSent_neg _).mp ih1.isSent)
    exact .negAndElim ih1
      (i2 (hΓ.insert A.neg) π (hΔ.insert _) (step_perm_cut π hAB.1 h))
      (i3 (hΓ.insert B.neg) π (hΔ.insert _) (step_perm_cut π hAB.2 h))
  | negOrIntro _ _ i1 i2 =>
    intro hΓ π Δ hΔ h; exact .negOrIntro (i1 hΓ π hΔ h) (i2 hΓ π hΔ h)
  | negOrElimLeft _ i => intro hΓ π Δ hΔ h; exact .negOrElimLeft (i hΓ π hΔ h)
  | negOrElimRight _ i => intro hΓ π Δ hΔ h; exact .negOrElimRight (i hΓ π hΔ h)
  | dnIntro _ i => intro hΓ π Δ hΔ h; exact .dnIntro (i hΓ π hΔ h)
  | dnElim _ i => intro hΓ π Δ hΔ h; exact .dnElim (i hΓ π hΔ h)
  | expCon hsB _ _ _ i1 i2 i3 =>
    intro hΓ π Δ hΔ h
    exact .expCon ((QFormula.isSent_mapConst _ _).mpr hsB)
      (i1 hΓ π hΔ h) (i2 hΓ π hΔ h) (i3 hΓ π hΔ h)
  | pemCon _ i => intro hΓ π Δ hΔ h; exact .pemCon (i hΓ π hΔ h)
  | conConIntro hsA =>
    intro _ π _ _ _; exact .conConIntro ((QFormula.isSent_mapConst _ _).mpr hsA)
  | conNegIntro _ i => intro hΓ π Δ hΔ h; exact .conNegIntro (i hΓ π hΔ h)
  | conNegElim _ i => intro hΓ π Δ hΔ h; exact .conNegElim (i hΓ π hΔ h)
  | andPosIntro _ _ i1 i2 =>
    intro hΓ π Δ hΔ h; exact .andPosIntro (i1 hΓ π hΔ h) (i2 hΓ π hΔ h)
  | andNegIntroLeft hsB _ i =>
    intro hΓ π Δ hΔ h
    exact .andNegIntroLeft ((QFormula.isSent_mapConst _ _).mpr hsB) (i hΓ π hΔ h)
  | andNegIntroRight hsA _ i =>
    intro hΓ π Δ hΔ h
    exact .andNegIntroRight ((QFormula.isSent_mapConst _ _).mpr hsA) (i hΓ π hΔ h)
  | orPosIntroLeft hsB _ i =>
    intro hΓ π Δ hΔ h
    exact .orPosIntroLeft ((QFormula.isSent_mapConst _ _).mpr hsB) (i hΓ π hΔ h)
  | orPosIntroRight hsA _ i =>
    intro hΓ π Δ hΔ h
    exact .orPosIntroRight ((QFormula.isSent_mapConst _ _).mpr hsA) (i hΓ π hΔ h)
  | orNegIntro _ _ i1 i2 =>
    intro hΓ π Δ hΔ h; exact .orNegIntro (i1 hΓ π hΔ h) (i2 hΓ π hΔ h)
  | andPosElimLeft _ i => intro hΓ π Δ hΔ h; exact .andPosElimLeft (i hΓ π hΔ h)
  | andPosElimRight _ i => intro hΓ π Δ hΔ h; exact .andPosElimRight (i hΓ π hΔ h)
  | @andNegElim Γ A B _ _ _ _ i1 i2 i3 =>
    intro hΓ π Δ hΔ h
    have ih1 := i1 hΓ π hΔ h
    have hAB := (QFormula.isSent_and _ _).mp ((QFormula.isSent_negRel _).mp ih1.isSent)
    exact .andNegElim ih1
      (i2 (hΓ.insert A.negRel) π (hΔ.insert _)
        (step_perm_cut π ((QFormula.isSent_negRel _).mpr hAB.1) h))
      (i3 (hΓ.insert B.negRel) π (hΔ.insert _)
        (step_perm_cut π ((QFormula.isSent_negRel _).mpr hAB.2) h))
  | @orPosElim Γ A B _ _ _ _ i1 i2 i3 =>
    intro hΓ π Δ hΔ h
    have ih1 := i1 hΓ π hΔ h
    have hAB := (QFormula.isSent_or _ _).mp ((QFormula.isSent_posRel _).mp ih1.isSent)
    exact .orPosElim ih1
      (i2 (hΓ.insert A.posRel) π (hΔ.insert _)
        (step_perm_cut π ((QFormula.isSent_posRel _).mpr hAB.1) h))
      (i3 (hΓ.insert B.posRel) π (hΔ.insert _)
        (step_perm_cut π ((QFormula.isSent_posRel _).mpr hAB.2) h))
  | orNegElimLeft _ i => intro hΓ π Δ hΔ h; exact .orNegElimLeft (i hΓ π hΔ h)
  | orNegElimRight _ i => intro hΓ π Δ hΔ h; exact .orNegElimRight (i hΓ π hΔ h)
  | @allIntro Γ x A c hs hcA hcΓ _ i =>
    intro hΓ π Δ hΔ h
    obtain ⟨d, hdA, _, hdΔ, hπc, hA, _, hG⟩ := exists_fresh_perm hΓ hΔ π c A A hcA hcA hcΓ
    have hi := i hΓ (π.trans (Equiv.swap d (π c))) hΔ
      fun B hB hBs ↦ by rw [hG B hB]; exact h B hB hBs
    rw [QFormula.substConst_mapConst, hπc, hA] at hi
    exact .allIntro ((QFormula.isSent_mapConst _ _).mpr hs) hdA hdΔ hi
  | allElim c _ i =>
    intro hΓ π Δ hΔ h
    simpa only [QFormula.substConst_mapConst] using .allElim (π c) (i hΓ π hΔ h)
  | exIntro c hs _ i =>
    intro hΓ π Δ hΔ h
    have hi := i hΓ π hΔ h; rw [QFormula.substConst_mapConst] at hi
    exact .exIntro (π c) ((QFormula.isSent_mapConst _ _).mpr hs) hi
  | @exElim Γ x A C c hcA hcC hcΓ _ _ i1 i2 =>
    intro hΓ π Δ hΔ h
    have ih1 := i1 hΓ π hΔ h
    obtain ⟨d, hdA, hdC, hdΔ, hπc, hA, hC, hG⟩ := exists_fresh_perm hΓ hΔ π c A C hcA hcC hcΓ
    have hsSub : ((A.mapConst π).substConst x d).IsSent := ih1.isSent.substConst_of_ex d
    have ih2 := i2 (hΓ.insert _) (π.trans (Equiv.swap d (π c)))
      (hΔ.insert ((A.mapConst π).substConst x d)) fun B hB hBs ↦ by
        rcases Set.mem_insert_iff.mp hB with rfl | hBG
        · rw [QFormula.substConst_mapConst, hπc, hA]; exact .ax (Set.mem_insert _ _) hsSub
        · rw [hG B hBG]; exact (h B hBG hBs).weak (Set.subset_insert _ _)
    rw [hC] at ih2
    exact .exElim hdA hdC hdΔ ih1 ih2
  | negAllIntro c hs _ i =>
    intro hΓ π Δ hΔ h
    have hi := i hΓ π hΔ h; rw [QFormula.mapConst_neg, QFormula.substConst_mapConst] at hi
    exact .negAllIntro (π c) ((QFormula.isSent_mapConst _ _).mpr hs) hi
  | @negAllElim Γ x A C c hcA hcC hcΓ _ _ i1 i2 =>
    intro hΓ π Δ hΔ h
    have ih1 := i1 hΓ π hΔ h
    obtain ⟨d, hdA, hdC, hdΔ, hπc, hA, hC, hG⟩ := exists_fresh_perm hΓ hΔ π c A C hcA hcC hcΓ
    have hsSub : ((A.mapConst π).substConst x d).neg.IsSent :=
      ((QFormula.isSent_neg _).mp ih1.isSent).substConst_of_all d
    have ih2 := i2 (hΓ.insert _) (π.trans (Equiv.swap d (π c)))
      (hΔ.insert ((A.mapConst π).substConst x d).neg) fun B hB hBs ↦ by
        rcases Set.mem_insert_iff.mp hB with rfl | hBG
        · rw [QFormula.mapConst_neg, QFormula.substConst_mapConst, hπc, hA]
          exact .ax (Set.mem_insert _ _) hsSub
        · rw [hG B hBG]; exact (h B hBG hBs).weak (Set.subset_insert _ _)
    rw [hC] at ih2
    exact .negAllElim hdA hdC hdΔ ih1 ih2
  | @negExIntro Γ x A c hs hcA hcΓ _ i =>
    intro hΓ π Δ hΔ h
    obtain ⟨d, hdA, _, hdΔ, hπc, hA, _, hG⟩ := exists_fresh_perm hΓ hΔ π c A A hcA hcA hcΓ
    have hi := i hΓ (π.trans (Equiv.swap d (π c))) hΔ
      fun B hB hBs ↦ by rw [hG B hB]; exact h B hB hBs
    rw [QFormula.mapConst_neg, QFormula.substConst_mapConst, hπc, hA] at hi
    exact .negExIntro ((QFormula.isSent_mapConst _ _).mpr hs) hdA hdΔ hi
  | negExElim c _ i =>
    intro hΓ π Δ hΔ h
    simpa only [QFormula.mapConst_neg, QFormula.substConst_mapConst] using
      .negExElim (π c) (i hΓ π hΔ h)
  | cd hsB _ i =>
    intro hΓ π Δ hΔ h; exact .cd ((QFormula.isSent_mapConst _ _).mpr hsB) (i hΓ π hΔ h)
  | @allPosRelIntro Γ x A c hs hcA hcΓ _ i =>
    intro hΓ π Δ hΔ h
    obtain ⟨d, hdA, _, hdΔ, hπc, hA, _, hG⟩ := exists_fresh_perm hΓ hΔ π c A A hcA hcA hcΓ
    have hi := i hΓ (π.trans (Equiv.swap d (π c))) hΔ
      fun B hB hBs ↦ by rw [hG B hB]; exact h B hB hBs
    rw [QFormula.mapConst_posRel, QFormula.substConst_mapConst, hπc, hA] at hi
    exact .allPosRelIntro ((QFormula.isSent_mapConst _ _).mpr hs) hdA hdΔ hi
  | allPosRelElim c _ i =>
    intro hΓ π Δ hΔ h
    simpa only [QFormula.mapConst_posRel, QFormula.substConst_mapConst] using
      .allPosRelElim (π c) (i hΓ π hΔ h)
  | exPosRelIntro c hs _ i =>
    intro hΓ π Δ hΔ h
    have hi := i hΓ π hΔ h; rw [QFormula.mapConst_posRel, QFormula.substConst_mapConst] at hi
    exact .exPosRelIntro (π c) ((QFormula.isSent_mapConst _ _).mpr hs) hi
  | @exPosRelElim Γ x A C c hcA hcC hcΓ _ _ i1 i2 =>
    intro hΓ π Δ hΔ h
    have ih1 := i1 hΓ π hΔ h
    obtain ⟨d, hdA, hdC, hdΔ, hπc, hA, hC, hG⟩ := exists_fresh_perm hΓ hΔ π c A C hcA hcC hcΓ
    have hsSub : ((A.mapConst π).substConst x d).posRel.IsSent :=
      (QFormula.isSent_posRel _).mpr (((QFormula.isSent_posRel _).mp ih1.isSent).substConst_of_ex d)
    have ih2 := i2 (hΓ.insert _) (π.trans (Equiv.swap d (π c)))
      (hΔ.insert ((A.mapConst π).substConst x d).posRel) fun B hB hBs ↦ by
        rcases Set.mem_insert_iff.mp hB with rfl | hBG
        · rw [QFormula.mapConst_posRel, QFormula.substConst_mapConst, hπc, hA]
          exact .ax (Set.mem_insert _ _) hsSub
        · rw [hG B hBG]; exact (h B hBG hBs).weak (Set.subset_insert _ _)
    rw [hC] at ih2
    exact .exPosRelElim hdA hdC hdΔ ih1 ih2
  | allNegRelIntro c hs _ i =>
    intro hΓ π Δ hΔ h
    have hi := i hΓ π hΔ h; rw [QFormula.mapConst_negRel, QFormula.substConst_mapConst] at hi
    exact .allNegRelIntro (π c) ((QFormula.isSent_mapConst _ _).mpr hs) hi
  | @allNegRelElim Γ x A C c hcA hcC hcΓ _ _ i1 i2 =>
    intro hΓ π Δ hΔ h
    have ih1 := i1 hΓ π hΔ h
    obtain ⟨d, hdA, hdC, hdΔ, hπc, hA, hC, hG⟩ := exists_fresh_perm hΓ hΔ π c A C hcA hcC hcΓ
    have hsSub : ((A.mapConst π).substConst x d).negRel.IsSent :=
      (QFormula.isSent_negRel _).mpr
        (((QFormula.isSent_negRel _).mp ih1.isSent).substConst_of_all d)
    have ih2 := i2 (hΓ.insert _) (π.trans (Equiv.swap d (π c)))
      (hΔ.insert ((A.mapConst π).substConst x d).negRel) fun B hB hBs ↦ by
        rcases Set.mem_insert_iff.mp hB with rfl | hBG
        · rw [QFormula.mapConst_negRel, QFormula.substConst_mapConst, hπc, hA]
          exact .ax (Set.mem_insert _ _) hsSub
        · rw [hG B hBG]; exact (h B hBG hBs).weak (Set.subset_insert _ _)
    rw [hC] at ih2
    exact .allNegRelElim hdA hdC hdΔ ih1 ih2
  | @exNegRelIntro Γ x A c hs hcA hcΓ _ i =>
    intro hΓ π Δ hΔ h
    obtain ⟨d, hdA, _, hdΔ, hπc, hA, _, hG⟩ := exists_fresh_perm hΓ hΔ π c A A hcA hcA hcΓ
    have hi := i hΓ (π.trans (Equiv.swap d (π c))) hΔ
      fun B hB hBs ↦ by rw [hG B hB]; exact h B hB hBs
    rw [QFormula.mapConst_negRel, QFormula.substConst_mapConst, hπc, hA] at hi
    exact .exNegRelIntro ((QFormula.isSent_mapConst _ _).mpr hs) hdA hdΔ hi
  | exNegRelElim c _ i =>
    intro hΓ π Δ hΔ h
    simpa only [QFormula.mapConst_negRel, QFormula.substConst_mapConst] using
      .exNegRelElim (π c) (i hΓ π hΔ h)
  | cdPosRel hsB _ i =>
    intro hΓ π Δ hΔ h; exact .cdPosRel ((QFormula.isSent_mapConst _ _).mpr hsB) (i hΓ π hΔ h)

/-- Simultaneous cut for `NDQF` when `L.Constants` is infinite: from `Γ ⊢_{QF} A` and
`∀ B ∈ Γ, B.IsSent → Δ ⊢_{QF} B` infer `Δ ⊢_{QF} A`. -/
theorem NDQF.cut [Infinite L.Constants] {Γ Δ : Set (QFormula L)} {A : QFormula L}
    (h : NDQF Γ A) (hΔ : ∀ B ∈ Γ, B.IsSent → NDQF Δ B) : NDQF Δ A := by
  classical
  rcases NDQF.iff_exists_finite_subset.mp h with ⟨Γ₀, hΓ₀sub, hΓ₀fin, hΓ₀⟩
  have hcol : ∀ F : Set (QFormula L), F.Finite → F ⊆ Γ₀ →
      ∃ Δ₀ ⊆ Δ, Δ₀.Finite ∧ ∀ B ∈ F, B.IsSent → NDQF Δ₀ B := by
    intro F hF
    refine Set.Finite.induction_on (motive := fun F _ ↦ F ⊆ Γ₀ →
      ∃ Δ₀ ⊆ Δ, Δ₀.Finite ∧ ∀ B ∈ F, B.IsSent → NDQF Δ₀ B) F hF
      (fun _ ↦ ⟨∅, Set.empty_subset _, Set.finite_empty, by simp⟩) (fun {x s} _ _ ih hsub ↦ ?_)
    rcases ih ((Set.subset_insert x s).trans hsub) with ⟨Δ₁, hs₁, hf₁, h₁⟩
    by_cases hxs : x.IsSent
    · rcases NDQF.iff_exists_finite_subset.mp (hΔ x (hΓ₀sub (hsub (Set.mem_insert _ _))) hxs)
        with ⟨Δ₂, hs₂, hf₂, h₂⟩
      refine ⟨Δ₁ ∪ Δ₂, Set.union_subset hs₁ hs₂, hf₁.union hf₂, fun B hB hBs ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hB with rfl | hBs'
      · exact h₂.mono Set.subset_union_right
      · exact (h₁ B hBs' hBs).mono Set.subset_union_left
    · refine ⟨Δ₁, hs₁, hf₁, fun B hB hBs ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hB with rfl | hBs'
      · exact absurd hBs hxs
      · exact h₁ B hBs' hBs
  rcases hcol Γ₀ hΓ₀fin Set.Subset.rfl with ⟨Δ₀, hΔ₀sub, hΔ₀fin, hΔ₀⟩
  have hres := ndqf_perm_cut_aux hΓ₀ hΓ₀fin (Equiv.refl L.Constants) hΔ₀fin fun B hB hBs ↦ by
    simpa only [Equiv.coe_refl, QFormula.mapConst_id] using hΔ₀ B hB hBs
  simp only [Equiv.coe_refl, QFormula.mapConst_id] at hres
  exact hres.mono hΔ₀sub

/-- Single-premise cut for `NDQF` when `L.Constants` is infinite. -/
theorem NDQF.cut_insert [Infinite L.Constants] {Γ : Set (QFormula L)} {A B : QFormula L}
    (hA : NDQF Γ A) (hB : NDQF (insert A Γ) B) : NDQF Γ B :=
  hB.cut fun _ hC hCs ↦ (Set.mem_insert_iff.mp hC).elim (fun e ↦ e.symm ▸ hA) (fun hm ↦ .ax hm hCs)

/-- Mutual derivability `A ⊣⊢_{QF} B` in `NDQF` (for sentences `A, B`). -/
@[expose] def QFormula.MutuallyDerivable (A B : QFormula L) : Prop := NDQF {A} B ∧ NDQF {B} A

theorem QFormula.mutuallyDerivable_def (A B : QFormula L) :
    A.MutuallyDerivable B = (NDQF {A} B ∧ NDQF {B} A) := rfl

theorem QFormula.mutuallyDerivable_iff (A B : QFormula L) :
    A.MutuallyDerivable B ↔ NDQF {A} B ∧ NDQF {B} A := Iff.rfl

/-- Reflexivity of `QFormula.MutuallyDerivable` on sentences (`IsSent`). -/
theorem QFormula.MutuallyDerivable.refl {A : QFormula L} (hs : A.IsSent) : A.MutuallyDerivable A :=
  ⟨.ax (Set.mem_singleton A) hs, .ax (Set.mem_singleton A) hs⟩

/-- Symmetry of `QFormula.MutuallyDerivable`. -/
@[symm] theorem QFormula.MutuallyDerivable.symm {A B : QFormula L} (h : A.MutuallyDerivable B) :
    B.MutuallyDerivable A := ⟨h.2, h.1⟩

/-- Transitivity of `QFormula.MutuallyDerivable` when `L.Constants` is infinite. -/
@[trans] theorem QFormula.MutuallyDerivable.trans [Infinite L.Constants] {A B C : QFormula L}
    (hAB : A.MutuallyDerivable B) (hBC : B.MutuallyDerivable C) : A.MutuallyDerivable C :=
  ⟨hBC.1.cut fun _ hm _ ↦ (Set.mem_singleton_iff.mp hm) ▸ hAB.1,
    hAB.2.cut fun _ hm _ ↦ (Set.mem_singleton_iff.mp hm) ▸ hBC.2⟩

/-- Mutual derivability is an equivalence relation on the sentence subtype `QSent L`. -/
theorem QFormula.equivalence_mutuallyDerivable_qsent [Infinite L.Constants] :
    Equivalence (fun A B : QSent L ↦ A.1.MutuallyDerivable B.1) :=
  ⟨fun A ↦ QFormula.MutuallyDerivable.refl A.2, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

end CompactnessCut
end
end Papers.arxiv_2604_18526
