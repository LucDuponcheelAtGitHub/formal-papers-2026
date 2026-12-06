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

public import Papers.arxiv_2604_18526.FirstOrderPrimeSystem

/-!
# Regular Henkin Sets for $QLET_F^+$

This module defines Henkin sets, regular sets, and regular Henkin sets of sentences
(**Definition 4.14**), and proves the eighteen syntactic saturation equivalences of
**Lemma 4.15** for regular Henkin sets over first-order languages with infinitely many constants.

## Main declarations

- `IsHenkinSet`, `IsRegularSet`, `IsRegularHenkinSet`: regular Henkin sets of sentences.
- `IsRegularHenkinSet.mem_and_iff` through `IsRegularHenkinSet.mem_con_ex_iff`: items `(1)–(18)`
  of **Lemma 4.15**.

## Source correspondence

`QLETF+.tex`:
- **Section 4.4** (lines 2666–2793):
  - **Definition 4.14**: `IsHenkinSet`, `IsRegularSet`, `IsRegularHenkinSet`.
  - **Lemma 4.15**: `IsRegularHenkinSet.mem_*` items `(1)–(18)`.
-/

universe u v

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

section RegularHenkin
variable {L : Language.{u, v}}

/-- A set of sentences `Δ ⊆ Sent(L)` is a *Henkin set* (**Definition 4.14**) when existential
derivability coincides with derivability of some constant witness and universal derivability
coincides with derivability of every constant instance. -/
@[expose] def IsHenkinSet (Δ : Set (QFormula L)) : Prop :=
  (∀ B ∈ Δ, B.IsSent) ∧
  (∀ {x : ℕ} {B : QFormula L}, (B.ex x).IsSent →
    (NDQF Δ (B.ex x) ↔ ∃ c : L.Constants, NDQF Δ (B.substConst x c))) ∧
  (∀ {x : ℕ} {B : QFormula L}, (B.all x).IsSent →
    (NDQF Δ (B.all x) ↔ ∀ c : L.Constants, NDQF Δ (B.substConst x c)))

theorem isHenkinSet_def (Δ : Set (QFormula L)) :
    IsHenkinSet Δ = ((∀ B ∈ Δ, B.IsSent) ∧
      (∀ {x : ℕ} {B : QFormula L}, (B.ex x).IsSent →
        (NDQF Δ (B.ex x) ↔ ∃ c : L.Constants, NDQF Δ (B.substConst x c))) ∧
      (∀ {x : ℕ} {B : QFormula L}, (B.all x).IsSent →
        (NDQF Δ (B.all x) ↔ ∀ c : L.Constants, NDQF Δ (B.substConst x c)))) := rfl

theorem isHenkinSet_iff (Δ : Set (QFormula L)) :
    IsHenkinSet Δ ↔ (∀ B ∈ Δ, B.IsSent) ∧
      (∀ {x : ℕ} {B : QFormula L}, (B.ex x).IsSent →
        (NDQF Δ (B.ex x) ↔ ∃ c : L.Constants, NDQF Δ (B.substConst x c))) ∧
      (∀ {x : ℕ} {B : QFormula L}, (B.all x).IsSent →
        (NDQF Δ (B.all x) ↔ ∀ c : L.Constants, NDQF Δ (B.substConst x c))) := Iff.rfl

/-- A set of sentences `Δ ⊆ Sent(L)` is a *regular set* (**Definition 4.14**) when it is
non-trivial, closed under `NDQF`, and disjunctive. -/
@[expose] def IsRegularSet (Δ : Set (QFormula L)) : Prop :=
  (∀ B ∈ Δ, B.IsSent) ∧ (∃ A : QFormula L, A.IsSent ∧ ¬NDQF Δ A) ∧
  (∀ {A : QFormula L}, NDQF Δ A → A ∈ Δ) ∧
  (∀ {A B : QFormula L}, NDQF Δ (A.or B) → NDQF Δ A ∨ NDQF Δ B)

theorem isRegularSet_def (Δ : Set (QFormula L)) :
    IsRegularSet Δ = ((∀ B ∈ Δ, B.IsSent) ∧ (∃ A : QFormula L, A.IsSent ∧ ¬NDQF Δ A) ∧
      (∀ {A : QFormula L}, NDQF Δ A → A ∈ Δ) ∧
      (∀ {A B : QFormula L}, NDQF Δ (A.or B) → NDQF Δ A ∨ NDQF Δ B)) := rfl

theorem isRegularSet_iff (Δ : Set (QFormula L)) :
    IsRegularSet Δ ↔ (∀ B ∈ Δ, B.IsSent) ∧ (∃ A : QFormula L, A.IsSent ∧ ¬NDQF Δ A) ∧
      (∀ {A : QFormula L}, NDQF Δ A → A ∈ Δ) ∧
      (∀ {A B : QFormula L}, NDQF Δ (A.or B) → NDQF Δ A ∨ NDQF Δ B) := Iff.rfl

/-- A set `Δ` of sentences is a *regular Henkin set* when it is both regular and a Henkin set. -/
@[expose] def IsRegularHenkinSet (Δ : Set (QFormula L)) : Prop :=
  IsRegularSet Δ ∧ IsHenkinSet Δ

theorem isRegularHenkinSet_def (Δ : Set (QFormula L)) :
    IsRegularHenkinSet Δ = (IsRegularSet Δ ∧ IsHenkinSet Δ) := rfl

theorem isRegularHenkinSet_iff (Δ : Set (QFormula L)) :
    IsRegularHenkinSet Δ ↔ IsRegularSet Δ ∧ IsHenkinSet Δ := Iff.rfl

theorem IsRegularSet.isSent_of_mem {Δ : Set (QFormula L)} (hΔ : IsRegularSet Δ)
    {B : QFormula L} (hB : B ∈ Δ) : B.IsSent := hΔ.1 B hB
theorem IsRegularSet.nontrivial {Δ : Set (QFormula L)} (hΔ : IsRegularSet Δ) :
    ∃ A : QFormula L, A.IsSent ∧ ¬NDQF Δ A := hΔ.2.1
theorem IsRegularSet.closed {Δ : Set (QFormula L)} (hΔ : IsRegularSet Δ)
    {A : QFormula L} (h : NDQF Δ A) : A ∈ Δ := hΔ.2.2.1 h
theorem IsRegularSet.disjunctive {Δ : Set (QFormula L)} (hΔ : IsRegularSet Δ)
    {A B : QFormula L} (h : NDQF Δ (A.or B)) : NDQF Δ A ∨ NDQF Δ B := hΔ.2.2.2 h
theorem IsRegularSet.mem_iff_ndqf {Δ : Set (QFormula L)} (hΔ : IsRegularSet Δ)
    {A : QFormula L} : A ∈ Δ ↔ NDQF Δ A := ⟨fun hA ↦ .ax hA (hΔ.isSent_of_mem hA), hΔ.closed⟩
theorem IsRegularHenkinSet.isRegularSet {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ) :
    IsRegularSet Δ := hΔ.1
theorem IsRegularHenkinSet.isHenkinSet {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ) :
    IsHenkinSet Δ := hΔ.2
theorem IsRegularHenkinSet.isSent_of_mem {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B : QFormula L} (hB : B ∈ Δ) : B.IsSent := hΔ.1.isSent_of_mem hB
theorem IsRegularHenkinSet.mem_iff_ndqf {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {A : QFormula L} : A ∈ Δ ↔ NDQF Δ A := hΔ.1.mem_iff_ndqf
theorem IsHenkinSet.ex_iff {Δ : Set (QFormula L)} (hΔ : IsHenkinSet Δ)
    {x : ℕ} {B : QFormula L} (hs : (B.ex x).IsSent) :
    NDQF Δ (B.ex x) ↔ ∃ c : L.Constants, NDQF Δ (B.substConst x c) := hΔ.2.1 hs
theorem IsHenkinSet.all_iff {Δ : Set (QFormula L)} (hΔ : IsHenkinSet Δ)
    {x : ℕ} {B : QFormula L} (hs : (B.all x).IsSent) :
    NDQF Δ (B.all x) ↔ ∀ c : L.Constants, NDQF Δ (B.substConst x c) := hΔ.2.2 hs

private lemma isSent_neg_ex_iff {x : ℕ} {B : QFormula L} :
    (B.neg.ex x).IsSent ↔ (B.all x).IsSent := by simp [QFormula.isSent_iff]
private lemma isSent_neg_all_iff {x : ℕ} {B : QFormula L} :
    (B.neg.all x).IsSent ↔ (B.ex x).IsSent := by simp [QFormula.isSent_iff]
private lemma isSent_all_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.and B.con).all x).IsSent ↔ (B.all x).IsSent := by simp [QFormula.isSent_iff]
private lemma isSent_ex_neg_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.neg.and B.con).ex x).IsSent ↔ (B.all x).IsSent := by simp [QFormula.isSent_iff]
private lemma isSent_ex_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.and B.con).ex x).IsSent ↔ (B.ex x).IsSent := by simp [QFormula.isSent_iff]
private lemma isSent_all_neg_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.neg.and B.con).all x).IsSent ↔ (B.ex x).IsSent := by simp [QFormula.isSent_iff]

private lemma ndqf_neg_all_to_ex_neg [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : (B.all x).IsSent) : NDQF {(B.all x).neg} (B.neg.ex x) := by
  obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
  exact .negAllElim hc (by simpa using hc)
    (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
    (.ax (Set.mem_singleton _) ((QFormula.isSent_neg _).mpr hs))
    (.exIntro c (isSent_neg_ex_iff.mpr hs)
      (.ax (Set.mem_insert _ _) ((QFormula.isSent_neg _).mpr (hs.substConst_of_all c))))

private lemma ndqf_all_neg_to_neg_ex [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : (B.ex x).IsSent) : NDQF {B.neg.all x} (B.ex x).neg := by
  obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
  refine .negExIntro hs (by simpa using hc)
    (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)) ?_
  simpa only [QFormula.substConst_neg] using
    .allElim c (.ax (Set.mem_singleton _) (isSent_neg_all_iff.mpr hs))

/-- **Lemma 4.15 (1)**: `B ∧ C ∈ Δ ↔ B ∈ Δ ∧ C ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_and_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B C : QFormula L} : B.and C ∈ Δ ↔ B ∈ Δ ∧ C ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]
  exact ⟨fun h ↦ ⟨.andElimLeft h, .andElimRight h⟩, fun ⟨hB, hC⟩ ↦ .andIntro hB hC⟩

/-- **Lemma 4.15 (2)**: `B ∨ C ∈ Δ ↔ B ∈ Δ ∨ C ∈ Δ` for sentences `B, C`. -/
theorem IsRegularHenkinSet.mem_or_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B C : QFormula L} (hB : B.IsSent) (hC : C.IsSent) : B.or C ∈ Δ ↔ B ∈ Δ ∨ C ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]
  exact ⟨hΔ.1.disjunctive, fun h ↦ h.elim (.orIntroLeft hC) (.orIntroRight hB)⟩

/-- **Lemma 4.15 (3)**: `¬(B ∧ C) ∈ Δ ↔ ¬B ∈ Δ ∨ ¬C ∈ Δ` for sentences `B, C`. -/
theorem IsRegularHenkinSet.mem_neg_and_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B C : QFormula L} (hB : B.IsSent) (hC : C.IsSent) :
    (B.and C).neg ∈ Δ ↔ B.neg ∈ Δ ∨ C.neg ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]
  exact ⟨fun h ↦ hΔ.1.disjunctive (.negAndElim h
    (.orIntroLeft ((QFormula.isSent_neg _).mpr hC)
      (.ax (Set.mem_insert _ _) ((QFormula.isSent_neg _).mpr hB)))
    (.orIntroRight ((QFormula.isSent_neg _).mpr hB)
      (.ax (Set.mem_insert _ _) ((QFormula.isSent_neg _).mpr hC)))),
    fun h ↦ h.elim (.negAndIntroLeft hC) (.negAndIntroRight hB)⟩

/-- **Lemma 4.15 (4)**: `¬(B ∨ C) ∈ Δ ↔ ¬B ∈ Δ ∧ ¬C ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_neg_or_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B C : QFormula L} : (B.or C).neg ∈ Δ ↔ B.neg ∈ Δ ∧ C.neg ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]
  exact ⟨fun h ↦ ⟨.negOrElimLeft h, .negOrElimRight h⟩, fun ⟨hB, hC⟩ ↦ .negOrIntro hB hC⟩

/-- **Lemma 4.15 (5)**: `¬¬B ∈ Δ ↔ B ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_neg_neg_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B : QFormula L} : B.neg.neg ∈ Δ ↔ B ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]; exact ⟨.dnElim, .dnIntro⟩

/-- **Lemma 4.15 (6)**: if `∘A ∈ Δ`, then `A ∈ Δ ↔ ¬A ∉ Δ`. -/
theorem IsRegularHenkinSet.mem_iff_neg_notMem_of_mem_con {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {A : QFormula L} (hc : A.con ∈ Δ) : A ∈ Δ ↔ A.neg ∉ Δ := by
  simp only [hΔ.mem_iff_ndqf] at hc ⊢
  refine ⟨fun hA hnA ↦ ?_, fun hnA ↦ (hΔ.1.disjunctive (.pemCon hc)).resolve_right hnA⟩
  rcases hΔ.1.nontrivial with ⟨D, hDs, hD⟩; exact hD (.expCon hDs hc hA hnA)

/-- **Lemma 4.15 (7)**: `∘∘A ∈ Δ` for every sentence `A`. -/
theorem IsRegularHenkinSet.mem_con_con {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {A : QFormula L} (hA : A.IsSent) : A.con.con ∈ Δ := hΔ.1.closed (.conConIntro hA)

/-- **Lemma 4.15 (8)**: `∘A ∈ Δ ↔ ∘¬A ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_con_iff_mem_con_neg {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {A : QFormula L} : A.con ∈ Δ ↔ A.neg.con ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]; exact ⟨.conNegIntro, .conNegElim⟩

/-- **Lemma 4.15 (9)**: `(B ∧ C)^T ∈ Δ ↔ B^T ∈ Δ ∧ C^T ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_posRel_and_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B C : QFormula L} : (B.and C).posRel ∈ Δ ↔ B.posRel ∈ Δ ∧ C.posRel ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]
  exact ⟨fun h ↦ ⟨.andPosElimLeft h, .andPosElimRight h⟩, fun ⟨hB, hC⟩ ↦ .andPosIntro hB hC⟩

/-- **Lemma 4.15 (10)**: `(B ∨ C)^T ∈ Δ ↔ B^T ∈ Δ ∨ C^T ∈ Δ` for sentences `B, C`. -/
theorem IsRegularHenkinSet.mem_posRel_or_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B C : QFormula L} (hB : B.IsSent) (hC : C.IsSent) :
    (B.or C).posRel ∈ Δ ↔ B.posRel ∈ Δ ∨ C.posRel ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]
  exact ⟨fun h ↦ hΔ.1.disjunctive (.orPosElim h
    (.orIntroLeft ((QFormula.isSent_posRel _).mpr hC)
      (.ax (Set.mem_insert _ _) ((QFormula.isSent_posRel _).mpr hB)))
    (.orIntroRight ((QFormula.isSent_posRel _).mpr hB)
      (.ax (Set.mem_insert _ _) ((QFormula.isSent_posRel _).mpr hC)))),
    fun h ↦ h.elim (.orPosIntroLeft hC) (.orPosIntroRight hB)⟩

/-- **Lemma 4.15 (11)**: `(B ∧ C)^F ∈ Δ ↔ B^F ∈ Δ ∨ C^F ∈ Δ` for sentences `B, C`. -/
theorem IsRegularHenkinSet.mem_negRel_and_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B C : QFormula L} (hB : B.IsSent) (hC : C.IsSent) :
    (B.and C).negRel ∈ Δ ↔ B.negRel ∈ Δ ∨ C.negRel ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]
  exact ⟨fun h ↦ hΔ.1.disjunctive (.andNegElim h
    (.orIntroLeft ((QFormula.isSent_negRel _).mpr hC)
      (.ax (Set.mem_insert _ _) ((QFormula.isSent_negRel _).mpr hB)))
    (.orIntroRight ((QFormula.isSent_negRel _).mpr hB)
      (.ax (Set.mem_insert _ _) ((QFormula.isSent_negRel _).mpr hC)))),
    fun h ↦ h.elim (.andNegIntroLeft hC) (.andNegIntroRight hB)⟩

/-- **Lemma 4.15 (12)**: `(B ∨ C)^F ∈ Δ ↔ B^F ∈ Δ ∧ C^F ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_negRel_or_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {B C : QFormula L} : (B.or C).negRel ∈ Δ ↔ B.negRel ∈ Δ ∧ C.negRel ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]
  exact ⟨fun h ↦ ⟨.orNegElimLeft h, .orNegElimRight h⟩, fun ⟨hB, hC⟩ ↦ .orNegIntro hB hC⟩

/-- **Lemma 4.15 (13)**: `∀x B ∈ Δ ↔ ∀ c : L.Constants, B(c/x) ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_all_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {x : ℕ} {B : QFormula L} (hs : (B.all x).IsSent) :
    B.all x ∈ Δ ↔ ∀ c : L.Constants, B.substConst x c ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]; exact hΔ.2.all_iff hs

/-- **Lemma 4.15 (14)**: `∃x B ∈ Δ ↔ ∃ c : L.Constants, B(c/x) ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_ex_iff {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ)
    {x : ℕ} {B : QFormula L} (hs : (B.ex x).IsSent) :
    B.ex x ∈ Δ ↔ ∃ c : L.Constants, B.substConst x c ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]; exact hΔ.2.ex_iff hs

/-- **Lemma 4.15 (15)**: `¬∀x B ∈ Δ ↔ ∃ c : L.Constants, ¬B(c/x) ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_neg_all_iff [Infinite L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {x : ℕ} {B : QFormula L} (hs : (B.all x).IsSent) :
    (B.all x).neg ∈ Δ ↔ ∃ c : L.Constants, (B.substConst x c).neg ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]; refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ .negAllIntro c hs hc⟩
  have hex := (ndqf_neg_all_to_ex_neg hs).weak (Set.singleton_subset_iff.mpr (hΔ.1.closed h))
  rcases (hΔ.2.ex_iff (isSent_neg_ex_iff.mpr hs)).mp hex with ⟨c, hc⟩
  exact ⟨c, by simpa only [QFormula.substConst_neg] using hc⟩

/-- **Lemma 4.15 (16)**: `¬∃x B ∈ Δ ↔ ∀ c : L.Constants, ¬B(c/x) ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_neg_ex_iff [Infinite L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {x : ℕ} {B : QFormula L} (hs : (B.ex x).IsSent) :
    (B.ex x).neg ∈ Δ ↔ ∀ c : L.Constants, (B.substConst x c).neg ∈ Δ := by
  simp only [hΔ.mem_iff_ndqf]; refine ⟨fun h c ↦ .negExElim c h, fun h ↦ ?_⟩
  have hall := (hΔ.2.all_iff (isSent_neg_all_iff.mpr hs)).mpr fun c ↦ by
    simpa only [QFormula.substConst_neg] using h c
  exact (ndqf_all_neg_to_neg_ex hs).weak (Set.singleton_subset_iff.mpr (hΔ.1.closed hall))

/-- **Lemma 4.15 (17)**: characterization of `∘∀x B ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_con_all_iff [Infinite L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {x : ℕ} {B : QFormula L} (hs : (B.all x).IsSent) :
    (B.all x).con ∈ Δ ↔
      (∀ c : L.Constants, B.substConst x c ∈ Δ ∧ (B.substConst x c).con ∈ Δ) ∨
      (∃ c : L.Constants, (B.substConst x c).neg ∈ Δ ∧ (B.substConst x c).con ∈ Δ) := by
  simp only [hΔ.mem_iff_ndqf]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases hΔ.1.disjunctive (NDQFPrime.to_ndf (.conAllElim (ndqfPrime_iff_ndqf.mpr h))) with
        hall | hex
    · refine .inl fun c ↦ ?_
      have hel := NDQF.allElim c hall
      simp only [QFormula.substConst_and, QFormula.substConst_con] at hel
      exact ⟨.andElimLeft hel, .andElimRight hel⟩
    · rcases (hΔ.2.ex_iff (isSent_ex_neg_and_con_iff.mpr hs)).mp hex with ⟨c, hc⟩
      simp only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] at hc
      exact .inr ⟨c, .andElimLeft hc, .andElimRight hc⟩
  · rcases h with hall | ⟨c, hnc, hcc⟩
    · have ha : NDQF Δ ((B.and B.con).all x) :=
        (hΔ.2.all_iff (isSent_all_and_con_iff.mpr hs)).mpr fun c ↦ by
          simpa only [QFormula.substConst_and, QFormula.substConst_con] using
            NDQF.andIntro (hall c).1 (hall c).2
      exact (NDQFPrime.conAllIntro1 (ndqfPrime_iff_ndqf.mpr ha)).to_ndf
    · have hex : NDQF Δ ((B.neg.and B.con).ex x) :=
        .exIntro c (isSent_ex_neg_and_con_iff.mpr hs) (by
          simpa only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con]
            using NDQF.andIntro hnc hcc)
      exact (NDQFPrime.conAllIntro2 (ndqfPrime_iff_ndqf.mpr hex)).to_ndf

/-- **Lemma 4.15 (18)**: characterization of `∘∃x B ∈ Δ`. -/
theorem IsRegularHenkinSet.mem_con_ex_iff [Infinite L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {x : ℕ} {B : QFormula L} (hs : (B.ex x).IsSent) :
    (B.ex x).con ∈ Δ ↔
      (∃ c : L.Constants, B.substConst x c ∈ Δ ∧ (B.substConst x c).con ∈ Δ) ∨
      (∀ c : L.Constants, (B.substConst x c).neg ∈ Δ ∧ (B.substConst x c).con ∈ Δ) := by
  simp only [hΔ.mem_iff_ndqf]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases hΔ.1.disjunctive (NDQFPrime.to_ndf (.conExElim (ndqfPrime_iff_ndqf.mpr h))) with
        hex | hall
    · rcases (hΔ.2.ex_iff (isSent_ex_and_con_iff.mpr hs)).mp hex with ⟨c, hc⟩
      simp only [QFormula.substConst_and, QFormula.substConst_con] at hc
      exact .inl ⟨c, .andElimLeft hc, .andElimRight hc⟩
    · refine .inr fun c ↦ ?_
      have hel := NDQF.allElim c hall
      simp only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] at hel
      exact ⟨.andElimLeft hel, .andElimRight hel⟩
  · rcases h with ⟨c, hc, hcc⟩ | hall
    · have hex : NDQF Δ ((B.and B.con).ex x) :=
        .exIntro c (isSent_ex_and_con_iff.mpr hs) (by
          simpa only [QFormula.substConst_and, QFormula.substConst_con] using NDQF.andIntro hc hcc)
      exact (NDQFPrime.conExIntro1 (ndqfPrime_iff_ndqf.mpr hex)).to_ndf
    · have ha : NDQF Δ ((B.neg.and B.con).all x) :=
        (hΔ.2.all_iff (isSent_all_neg_and_con_iff.mpr hs)).mpr fun c ↦ by
          simpa only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con]
            using NDQF.andIntro (hall c).1 (hall c).2
      exact (NDQFPrime.conExIntro2 (ndqfPrime_iff_ndqf.mpr ha)).to_ndf

end RegularHenkin
end
end Papers.arxiv_2604_18526
