module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingwei Zhang and Chee Yap,
   "Taylor Tube Method for Validated IVP", arXiv:2604.19068v1 (2026-04-21, pap3-arxiv.tex),
   https://arxiv.org/abs/2604.19068v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_19068.Setting

/-!
# Admissible Scaffolds and Stage Refinement

Formalization of the scaffold data structure and stage operations from Section 3 of
*Taylor Tube Method for Validated IVP*:

* `IsAdmissibleTriple`, `IsAdmissibleQuad` (Section 3 admissible triples/quads): admissible
  triples `(E₀, h, F₁)` and admissible quads `(E₀, h, F₁, E₁)` with monotonicity and two-stage
  composition (`admissibleQuad_comp`).
* `ScaffoldStage`, `AdmissibleScaffold`, `AdmissibleScaffold.isEndEnclosure_terminal`,
  `AdmissibleScaffold.isFullEnclosure_iUnion`: multi-stage enclosure scaffolds and soundness of the
  terminal end-enclosure and union full-enclosure.
* `AdmissibleScaffold.extend`, `AdmissibleScaffold.refineStage`,
  `AdmissibleScaffold.refineStage_terminalBox_subset`, `AdmissibleScaffold.restrictInit`
  (Section 3 stage refinement): scaffold extension, stage refinement preserving admissibility and
  shrinking the terminal box, and initial-box subdivision inheritance.

## Main declarations

* `Papers.«arxiv-2604.19068».IsAdmissibleTriple`, `Papers.«arxiv-2604.19068».IsAdmissibleQuad`,
  `Papers.«arxiv-2604.19068».ScaffoldStage`, `Papers.«arxiv-2604.19068».AdmissibleScaffold`.
* `Papers.«arxiv-2604.19068».AdmissibleScaffold.isEndEnclosure_terminal`,
  `Papers.«arxiv-2604.19068».AdmissibleScaffold.isFullEnclosure_iUnion`.
* `Papers.«arxiv-2604.19068».AdmissibleScaffold.extend`,
  `Papers.«arxiv-2604.19068».AdmissibleScaffold.refineStage`,
  `Papers.«arxiv-2604.19068».AdmissibleScaffold.restrictInit`.

## Source correspondence

* `inc/3-overview.tex` (`Section 3: Overview of the End-Cover Algorithm`,
  admissible triples/quads and stage refinement) -> `IsAdmissibleTriple`, `IsAdmissibleQuad`,
  `ScaffoldStage`, `AdmissibleScaffold`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2604_19068

noncomputable section

section Scaffold

/-- An admissible triple `(E₀, h, F₁)` (Section 3): well-posedness and full enclosure
on `[0, h]`. -/
@[expose] def IsAdmissibleTriple {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E₀ : IntervalBox n) (h : ℝ) (F₁ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsIVPWellPosed f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h ∧
    IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁

/-- An admissible quad `(E₀, h, F₁, E₁)` (Section 3): an admissible triple together
with an end-enclosure `E₁`. -/
@[expose] def IsAdmissibleQuad {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E₀ : IntervalBox n) (h : ℝ) (F₁ E₁ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsAdmissibleTriple f E₀ h F₁ ∧
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h E₁

/-- Monotonicity of `IsAdmissibleTriple` when shrinking the initial box `E₀` or enlarging `F₁`. -/
theorem IsAdmissibleTriple.mono {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E'₀ E₀ : IntervalBox n} {h : ℝ} {F₁ F'₁ : Set (EuclideanSpace ℝ (Fin n))}
    (htr : IsAdmissibleTriple f E₀ h F₁)
    (hE : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (E₀ : Set (EuclideanSpace ℝ (Fin n))))
    (hF : F₁ ⊆ F'₁) :
    IsAdmissibleTriple f E'₀ h F'₁ :=
  ⟨htr.1.mono_init hE, (htr.2.mono hF).mono_init hE⟩

/-- Monotonicity of `IsAdmissibleQuad` when shrinking `E₀` or enlarging `F₁` and `E₁`. -/
theorem IsAdmissibleQuad.mono {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E'₀ E₀ : IntervalBox n} {h : ℝ} {F₁ F'₁ E₁ E'₁ : Set (EuclideanSpace ℝ (Fin n))}
    (hq : IsAdmissibleQuad f E₀ h F₁ E₁)
    (hE : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (E₀ : Set (EuclideanSpace ℝ (Fin n))))
    (hF : F₁ ⊆ F'₁) (hE₁ : E₁ ⊆ E'₁) :
    IsAdmissibleQuad f E'₀ h F'₁ E'₁ :=
  ⟨hq.1.mono hE hF, (hq.2.mono hE₁).mono_init hE⟩

/-- Two-stage composition of admissible quads (Section 3): if `F₁` and `E₁` are full- and
end-enclosures for `(E₀, h₁)` and `(E₁, h₂, F₂, E₂)` is an admissible quad with `0 ≤ h₁` and
`0 ≤ h₂`, then `E₂` is an end-enclosure and `F₁ ∪ F₂` is a full-enclosure for `(E₀, h₁ + h₂)`. -/
theorem admissibleQuad_comp {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ E₁ E₂ : IntervalBox n} {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hfull₁ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h₁ F₁)
    (hend₁ : IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h₁
      (E₁ : Set (EuclideanSpace ℝ (Fin n))))
    (hq₂ : IsAdmissibleQuad f E₁ h₂ F₂ (E₂ : Set (EuclideanSpace ℝ (Fin n)))) :
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) (h₁ + h₂)
      (E₂ : Set (EuclideanSpace ℝ (Fin n))) ∧
    IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) (h₁ + h₂) (F₁ ∪ F₂) := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    have hx₁ : IsIVPSolution f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h₁ x :=
      hx.restrict_Icc (by linarith)
    have hx₁_end : x h₁ ∈ (E₁ : Set (EuclideanSpace ℝ (Fin n))) :=
      hend₁ ⟨x, hx₁, rfl⟩
    have hx₂ : IsIVPSolution f (E₁ : Set (EuclideanSpace ℝ (Fin n))) h₂ (fun s ↦ x (h₁ + s)) :=
      (hx.shift (dt := h₂) hh₁ le_rfl).mono_init (Set.singleton_subset_iff.mpr hx₁_end)
    exact hq₂.2 ⟨fun s ↦ x (h₁ + s), hx₂, rfl⟩
  · rintro z ⟨x, hx, t, ht, rfl⟩
    by_cases hth₁ : t ≤ h₁
    · left
      exact hfull₁.mem_of_isIVPSolution (hx.restrict_Icc (by linarith)) ⟨ht.1, hth₁⟩
    · right
      push Not at hth₁
      have hx₁ : IsIVPSolution f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h₁ x :=
        hx.restrict_Icc (by linarith)
      have hx₁_end : x h₁ ∈ (E₁ : Set (EuclideanSpace ℝ (Fin n))) :=
        hend₁ ⟨x, hx₁, rfl⟩
      have hx₂ : IsIVPSolution f (E₁ : Set (EuclideanSpace ℝ (Fin n))) h₂ (fun s ↦ x (h₁ + s)) :=
        (hx.shift (dt := h₂) hh₁ le_rfl).mono_init (Set.singleton_subset_iff.mpr hx₁_end)
      have hmem := hq₂.1.2.mem_of_isIVPSolution hx₂
        ⟨sub_nonneg.mpr hth₁.le, sub_le_iff_le_add'.mpr ht.2⟩
      have harg : h₁ + (t - h₁) = t := add_sub_cancel h₁ t
      rwa [harg] at hmem

/-- A single stage `(hᵢ, Fᵢ, Eᵢ)` of a scaffold structure (`inc/3-overview.tex`). -/
structure ScaffoldStage (n : ℕ) where
  /-- Time step `hᵢ > 0` of the stage. -/
  h : ℝ
  /-- Full-enclosure box `Fᵢ` over the stage. -/
  F : IntervalBox n
  /-- End-enclosure box `Eᵢ` at the end of the stage. -/
  E : IntervalBox n
  /-- Positivity of the stage step size. -/
  hh : 0 < h

/-- The scaffold data structure `S` storing an initial box `S.E₀` and `S.m` admissible stages
`(E_{i-1}, hᵢ, Fᵢ, Eᵢ)` (`inc/3-overview.tex`, Section 3). -/
structure AdmissibleScaffold {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) where
  /-- Initial box `S.E₀`. -/
  E₀ : IntervalBox n
  /-- Ordered list of `m` stages `(hᵢ, Fᵢ, Eᵢ)`. -/
  stages : List (ScaffoldStage n)
  /-- Admissibility of each stage `(E_{i-1}, hᵢ, Fᵢ, Eᵢ)`. -/
  admissible : ∀ k : Fin stages.length,
    IsAdmissibleQuad f
      (if _ : k.1 = 0 then E₀ else (stages[k.1 - 1]).E)
      (stages[k]).h
      ((stages[k]).F : Set (EuclideanSpace ℝ (Fin n)))
      ((stages[k]).E : Set (EuclideanSpace ℝ (Fin n)))

namespace AdmissibleScaffold

/-- Number of stages `S.m` of a scaffold. -/
@[expose] def numStages {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : ℕ :=
  S.stages.length

/-- Defining formula for `AdmissibleScaffold.numStages`. -/
theorem numStages_def {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : S.numStages = S.stages.length := rfl

/-- Total elapsed time `S.t = ∑_{i=1}^m hᵢ` of a scaffold (`inc/3-overview.tex`). -/
@[expose] def totalTime {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : ℝ :=
  (S.stages.map ScaffoldStage.h).sum

/-- Defining formula for `AdmissibleScaffold.totalTime`. -/
theorem totalTime_def {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) :
    S.totalTime = (S.stages.map ScaffoldStage.h).sum := rfl

/-- Nonnegativity of `S.totalTime`. -/
theorem totalTime_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : 0 ≤ S.totalTime := by
  unfold totalTime
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨st, _, rfl⟩ := List.mem_map.mp hx
    exact st.hh.le

/-- Terminal end-enclosure box `S.E_m` of a scaffold (`inc/3-overview.tex`). -/
@[expose] def terminalBox {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : IntervalBox n :=
  if h : S.stages.length = 0 then S.E₀ else (S.stages[S.stages.length - 1]).E

/-- Defining formula for `AdmissibleScaffold.terminalBox`. -/
theorem terminalBox_def {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) :
    S.terminalBox =
      if h : S.stages.length = 0 then S.E₀ else (S.stages[S.stages.length - 1]).E := rfl

private def prefixTotalTime {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (m : ℕ) : ℝ :=
  ((S.stages.take m).map ScaffoldStage.h).sum

private lemma prefixTotalTime_succ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) {m : ℕ} (hm : m < S.stages.length) :
    S.prefixTotalTime (m + 1) = S.prefixTotalTime m + (S.stages[m]).h := by
  simp only [prefixTotalTime, List.take_add_one, List.getElem?_eq_getElem hm,
    Option.toList_some, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

private lemma prefixTotalTime_nonneg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (m : ℕ) : 0 ≤ S.prefixTotalTime m := by
  unfold prefixTotalTime
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨st, _, rfl⟩ := List.mem_map.mp hx
    exact st.hh.le

private lemma prefix_enclosure_succ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) :
    ∀ m (hm : m < S.stages.length),
      IsEndEnclosure f (S.E₀ : Set (EuclideanSpace ℝ (Fin n))) (S.prefixTotalTime (m + 1))
        ((S.stages[m]).E : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsFullEnclosure f (S.E₀ : Set (EuclideanSpace ℝ (Fin n))) (S.prefixTotalTime (m + 1))
        (⋃ (k : Fin S.stages.length) (_ : k.1 ≤ m),
          ((S.stages[k]).F : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 := S.admissible ⟨0, hm⟩
    simp only [↓reduceDIte] at h0
    have ht1 : S.prefixTotalTime 1 = (S.stages[0]).h := by
      simp [prefixTotalTime, List.take_one, List.head?_eq_getElem?, hm]
    rw [ht1]
    refine ⟨h0.2, ?_⟩
    rintro z hz
    have hmem : z ∈ ((S.stages[0]).F : Set (EuclideanSpace ℝ (Fin n))) := h0.1.2 hz
    exact Set.mem_iUnion₂.mpr ⟨⟨0, hm⟩, le_rfl, hmem⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < S.stages.length := Nat.lt_of_succ_lt hm
    obtain ⟨hend_m, hfull_m⟩ := ih hm_lt
    have hadm_s := S.admissible ⟨m + 1, hm⟩
    have hne : ¬ ((m + 1 : ℕ) = 0) := Nat.succ_ne_zero m
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel] at hadm_s
    have hcomp := admissibleQuad_comp (S.prefixTotalTime_nonneg (m + 1)) (S.stages[m + 1]).hh.le
      hfull_m hend_m hadm_s
    rw [S.prefixTotalTime_succ hm]
    refine ⟨hcomp.1, ?_⟩
    rintro z hz
    rcases hcomp.2 hz with hz1 | hz2
    · obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp hz1
      exact Set.mem_iUnion₂.mpr ⟨k, Nat.le_succ_of_le hk, hzk⟩
    · exact Set.mem_iUnion₂.mpr ⟨⟨m + 1, hm⟩, le_rfl, hz2⟩

/-- Terminal end-enclosure theorem (Section 3): `S.E_m` is an end-enclosure for
`(S.E₀, S.t)`. -/
theorem isEndEnclosure_terminal {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) :
    IsEndEnclosure f (S.E₀ : Set (EuclideanSpace ℝ (Fin n))) S.totalTime
      (S.terminalBox : Set (EuclideanSpace ℝ (Fin n))) := by
  unfold terminalBox totalTime
  split_ifs with hlen
  · rintro z ⟨x, hx, rfl⟩
    have hsum0 : (S.stages.map ScaffoldStage.h).sum = 0 := by
      have hnil : S.stages = [] := List.eq_nil_of_length_eq_zero hlen
      simp [hnil]
    rw [hsum0]
    exact hx.1
  · have hpos : 0 < S.stages.length := Nat.pos_of_ne_zero hlen
    have hm : S.stages.length - 1 < S.stages.length := Nat.sub_lt hpos Nat.zero_lt_one
    have hsucc : S.stages.length - 1 + 1 = S.stages.length := Nat.sub_add_cancel hpos
    have htime : S.prefixTotalTime (S.stages.length - 1 + 1) =
        (S.stages.map ScaffoldStage.h).sum := by
      rw [hsucc]
      simp [prefixTotalTime]
    rw [← htime]
    exact (S.prefix_enclosure_succ (S.stages.length - 1) hm).1

/-- Full-enclosure theorem (Section 3): when `S.m ≥ 1`, `⋃_{i=1}^m Fᵢ` is a
full-enclosure for `(S.E₀, S.t)`. -/
theorem isFullEnclosure_iUnion {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (hne : S.stages ≠ []) :
    IsFullEnclosure f (S.E₀ : Set (EuclideanSpace ℝ (Fin n))) S.totalTime
      (⋃ k : Fin S.stages.length, ((S.stages[k]).F : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hpos : 0 < S.stages.length := List.length_pos_of_ne_nil hne
  have hm : S.stages.length - 1 < S.stages.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hsucc : S.stages.length - 1 + 1 = S.stages.length := Nat.sub_add_cancel hpos
  have htime : S.prefixTotalTime (S.stages.length - 1 + 1) = S.totalTime := by
    rw [hsucc]
    simp [prefixTotalTime, totalTime]
  rw [← htime]
  refine (S.prefix_enclosure_succ (S.stages.length - 1) hm).2.mono ?_
  rintro z hz
  obtain ⟨k, _, hzk⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion.mpr ⟨k, hzk⟩

/-- Extending a scaffold `S` by appending a new admissible stage `(S.E_m, h_{m+1}, F_{m+1},
E_{m+1})` (`S.Extend`, `inc/3-overview.tex`). -/
@[expose] def extend {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (st : ScaffoldStage n)
    (hadm : IsAdmissibleQuad f S.terminalBox st.h
      (st.F : Set (EuclideanSpace ℝ (Fin n))) (st.E : Set (EuclideanSpace ℝ (Fin n)))) :
    AdmissibleScaffold f where
  E₀ := S.E₀
  stages := S.stages ++ [st]
  admissible k := by
    simp only [Fin.getElem_fin]
    by_cases hk : k.1 < S.stages.length
    · by_cases hk0 : k.1 = 0
      · have hget : (S.stages ++ [st])[k.1] = S.stages[k.1] := List.getElem_append_left hk
        simp only [hk0, ↓reduceDIte] at hget ⊢
        rw [hget]
        have h0 := S.admissible ⟨k.1, hk⟩
        simpa [hk0] using h0
      · simp only [hk0, ↓reduceDIte]
        have hget : (S.stages ++ [st])[k.1] = S.stages[k.1] := List.getElem_append_left hk
        have hk1 : k.1 - 1 < S.stages.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
        have hget1 : (S.stages ++ [st])[k.1 - 1] = S.stages[k.1 - 1] :=
          List.getElem_append_left hk1
        rw [hget, hget1]
        have h0 := S.admissible ⟨k.1, hk⟩
        simpa [hk0] using h0
    · have hk_lt : k.1 < S.stages.length + 1 := by simpa using k.2
      have hkeq : k.1 = S.stages.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk_lt) (not_lt.mp hk)
      by_cases hlen : S.stages.length = 0
      · have hk0 : k.1 = 0 := hkeq.trans hlen
        have hget : (S.stages ++ [st])[k.1] = st := by simp [hkeq]
        simp only [hk0, ↓reduceDIte] at hget ⊢
        rw [hget]
        have hterm : S.terminalBox = S.E₀ := by
          unfold terminalBox
          simp [hlen]
        rwa [← hterm]
      · have hk0 : ¬ (k.1 = 0) := by omega
        simp only [hk0, ↓reduceDIte]
        have hget : (S.stages ++ [st])[k.1] = st := by simp [hkeq]
        have hk1 : k.1 - 1 < S.stages.length := by omega
        have hget1 : (S.stages ++ [st])[k.1 - 1] = S.stages[S.stages.length - 1] := by
          rw [List.getElem_append_left hk1]
          simp [hkeq]
        rw [hget, hget1]
        have hterm : S.terminalBox = (S.stages[S.stages.length - 1]).E := by
          unfold terminalBox
          simp [hlen]
        rwa [← hterm]

/-- Initial box of `S.extend st hadm`. -/
theorem extend_E₀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (st : ScaffoldStage n)
    (hadm : IsAdmissibleQuad f S.terminalBox st.h
      (st.F : Set (EuclideanSpace ℝ (Fin n))) (st.E : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.extend st hadm).E₀ = S.E₀ := rfl

/-- Stage list of `S.extend st hadm`. -/
theorem extend_stages {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (st : ScaffoldStage n)
    (hadm : IsAdmissibleQuad f S.terminalBox st.h
      (st.F : Set (EuclideanSpace ℝ (Fin n))) (st.E : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.extend st hadm).stages = S.stages ++ [st] := rfl

/-- Number of stages of `S.extend st hadm`. -/
theorem extend_numStages {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (st : ScaffoldStage n)
    (hadm : IsAdmissibleQuad f S.terminalBox st.h
      (st.F : Set (EuclideanSpace ℝ (Fin n))) (st.E : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.extend st hadm).numStages = S.numStages + 1 := by
  simp [numStages_def, extend_stages S st hadm]

/-- Total elapsed time of `S.extend st hadm`. -/
theorem extend_totalTime {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (st : ScaffoldStage n)
    (hadm : IsAdmissibleQuad f S.terminalBox st.h
      (st.F : Set (EuclideanSpace ℝ (Fin n))) (st.E : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.extend st hadm).totalTime = S.totalTime + st.h := by
  simp [totalTime_def, extend_stages S st hadm]

/-- Terminal box of `S.extend st hadm`. -/
theorem extend_terminalBox {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (st : ScaffoldStage n)
    (hadm : IsAdmissibleQuad f S.terminalBox st.h
      (st.F : Set (EuclideanSpace ℝ (Fin n))) (st.E : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.extend st hadm).terminalBox = st.E := by
  simp [terminalBox_def, extend_stages S st hadm]

/-- Refining stage `idx` (Section 3, stage refinement): replacing `(E_{idx-1}, h_{idx}, F_{idx},
E_{idx})` with `(E_{idx-1}, h_{idx}, F', E')` where `E' ⊆ E_{idx}` preserves admissibility
of every stage in the scaffold. -/
@[expose] def refineStage {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (idx : Fin S.stages.length)
    (F' E' : IntervalBox n)
    (hE' : (E' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((S.stages[idx]).E : Set (EuclideanSpace ℝ (Fin n))))
    (hadm : IsAdmissibleQuad f
      (if _ : idx.1 = 0 then S.E₀ else (S.stages[idx.1 - 1]).E)
      (S.stages[idx]).h
      (F' : Set (EuclideanSpace ℝ (Fin n)))
      (E' : Set (EuclideanSpace ℝ (Fin n)))) :
    AdmissibleScaffold f where
  E₀ := S.E₀
  stages := S.stages.set idx.1
    { h := (S.stages[idx]).h, F := F', E := E', hh := (S.stages[idx]).hh }
  admissible k := by
    let st' : ScaffoldStage n :=
      { h := (S.stages[idx]).h, F := F', E := E', hh := (S.stages[idx]).hh }
    change IsAdmissibleQuad f
      (if _ : (k : ℕ) = 0 then S.E₀ else (S.stages.set idx.1 st')[(k : ℕ) - 1].E)
      (S.stages.set idx.1 st')[(k : ℕ)].h
      ((S.stages.set idx.1 st')[(k : ℕ)].F : Set (EuclideanSpace ℝ (Fin n)))
      ((S.stages.set idx.1 st')[(k : ℕ)].E : Set (EuclideanSpace ℝ (Fin n)))
    have hk_lt : (k : ℕ) < S.stages.length := by simpa using k.2
    by_cases hk_eq : (k : ℕ) = idx.1
    · by_cases hk0 : (k : ℕ) = 0
      · have hidx0 : idx.1 = 0 := hk_eq.symm.trans hk0
        have hget : (S.stages.set idx.1 st')[(k : ℕ)] = st' := by simp [hk_eq]
        simp only [hk0, ↓reduceDIte] at hget ⊢
        rw [hget]
        simpa [st', hidx0] using hadm
      · have hidx0 : ¬ (idx.1 = 0) := fun h ↦ hk0 (hk_eq.trans h)
        simp only [hk0, ↓reduceDIte]
        have hget : (S.stages.set idx.1 st')[(k : ℕ)] = st' := by simp [hk_eq]
        have hget1 : (S.stages.set idx.1 st')[(k : ℕ) - 1] = S.stages[idx.1 - 1] := by
          have hb : (k : ℕ) - 1 < (S.stages.set idx.1 st').length := by simp; omega
          rw [List.getElem_set_ne (by omega) hb]
          simp [hk_eq]
        rw [hget, hget1]
        simpa [st', hidx0] using hadm
    · have hb_k : (k : ℕ) < (S.stages.set idx.1 st').length := by simp [hk_lt]
      have hget : (S.stages.set idx.1 st')[(k : ℕ)] = S.stages[(k : ℕ)] :=
        List.getElem_set_ne (by omega) hb_k
      by_cases hk0 : (k : ℕ) = 0
      · simp only [hk0, ↓reduceDIte] at hget ⊢
        rw [hget]
        have h0 := S.admissible ⟨(k : ℕ), hk_lt⟩
        simpa [hk0] using h0
      · simp only [hk0, ↓reduceDIte]
        rw [hget]
        by_cases hprev : (k : ℕ) - 1 = idx.1
        · have hget1 : (S.stages.set idx.1 st')[(k : ℕ) - 1] = st' := by simp [hprev]
          rw [hget1]
          have h0 := S.admissible ⟨(k : ℕ), hk_lt⟩
          simp only [hk0, ↓reduceDIte, hprev] at h0
          exact h0.mono hE' Set.Subset.rfl Set.Subset.rfl
        · have hb1 : (k : ℕ) - 1 < (S.stages.set idx.1 st').length := by simp; omega
          have hget1 : (S.stages.set idx.1 st')[(k : ℕ) - 1] = S.stages[(k : ℕ) - 1] :=
            List.getElem_set_ne (by omega) hb1
          rw [hget1]
          have h0 := S.admissible ⟨(k : ℕ), hk_lt⟩
          simpa [hk0] using h0

/-- Initial box of `S.refineStage idx F' E' hE' hadm`. -/
theorem refineStage_E₀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (idx : Fin S.stages.length)
    (F' E' : IntervalBox n)
    (hE' : (E' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((S.stages[idx]).E : Set (EuclideanSpace ℝ (Fin n))))
    (hadm : IsAdmissibleQuad f
      (if _ : idx.1 = 0 then S.E₀ else (S.stages[idx.1 - 1]).E)
      (S.stages[idx]).h
      (F' : Set (EuclideanSpace ℝ (Fin n)))
      (E' : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.refineStage idx F' E' hE' hadm).E₀ = S.E₀ := rfl

/-- Stage list of `S.refineStage idx F' E' hE' hadm`. -/
theorem refineStage_stages {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (idx : Fin S.stages.length)
    (F' E' : IntervalBox n)
    (hE' : (E' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((S.stages[idx]).E : Set (EuclideanSpace ℝ (Fin n))))
    (hadm : IsAdmissibleQuad f
      (if _ : idx.1 = 0 then S.E₀ else (S.stages[idx.1 - 1]).E)
      (S.stages[idx]).h
      (F' : Set (EuclideanSpace ℝ (Fin n)))
      (E' : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.refineStage idx F' E' hE' hadm).stages =
      S.stages.set idx.1
        { h := (S.stages[idx]).h, F := F', E := E', hh := (S.stages[idx]).hh } := rfl

/-- Number of stages of `S.refineStage idx F' E' hE' hadm`. -/
theorem refineStage_numStages {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (idx : Fin S.stages.length)
    (F' E' : IntervalBox n)
    (hE' : (E' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((S.stages[idx]).E : Set (EuclideanSpace ℝ (Fin n))))
    (hadm : IsAdmissibleQuad f
      (if _ : idx.1 = 0 then S.E₀ else (S.stages[idx.1 - 1]).E)
      (S.stages[idx]).h
      (F' : Set (EuclideanSpace ℝ (Fin n)))
      (E' : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.refineStage idx F' E' hE' hadm).numStages = S.numStages := by
  simp [numStages_def, refineStage_stages]

/-- Total elapsed time of `S.refineStage idx F' E' hE' hadm`. -/
theorem refineStage_totalTime {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (idx : Fin S.stages.length)
    (F' E' : IntervalBox n)
    (hE' : (E' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((S.stages[idx]).E : Set (EuclideanSpace ℝ (Fin n))))
    (hadm : IsAdmissibleQuad f
      (if _ : idx.1 = 0 then S.E₀ else (S.stages[idx.1 - 1]).E)
      (S.stages[idx]).h
      (F' : Set (EuclideanSpace ℝ (Fin n)))
      (E' : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.refineStage idx F' E' hE' hadm).totalTime = S.totalTime := by
  simp only [totalTime_def, refineStage_stages, List.map_set]
  congr 1
  have hget : (S.stages.map ScaffoldStage.h)[idx.1]'(by simp) = (S.stages[idx]).h := by
    simp
  rw [← hget]
  exact List.set_getElem_self (by simp)

/-- Stage refinement shrinks (or preserves) the terminal box (Section 3, stage refinement). -/
theorem refineStage_terminalBox_subset {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (idx : Fin S.stages.length)
    (F' E' : IntervalBox n)
    (hE' : (E' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((S.stages[idx]).E : Set (EuclideanSpace ℝ (Fin n))))
    (hadm : IsAdmissibleQuad f
      (if _ : idx.1 = 0 then S.E₀ else (S.stages[idx.1 - 1]).E)
      (S.stages[idx]).h
      (F' : Set (EuclideanSpace ℝ (Fin n)))
      (E' : Set (EuclideanSpace ℝ (Fin n)))) :
    ((S.refineStage idx F' E' hE' hadm).terminalBox : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (S.terminalBox : Set (EuclideanSpace ℝ (Fin n))) := by
  have hpos : 0 < S.stages.length := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.2
  have hlen : ¬ (S.stages.length = 0) := Nat.ne_of_gt hpos
  unfold refineStage terminalBox
  simp only [List.length_set, hlen, ↓reduceDIte]
  by_cases hlast : idx.1 = S.stages.length - 1
  · have hb_last : S.stages.length - 1 <
        (S.stages.set idx.1 { S.stages[idx] with F := F', E := E' }).length := by
      simp; omega
    have hget : (S.stages.set idx.1 { S.stages[idx] with F := F', E := E' })[S.stages.length - 1] =
        { S.stages[idx] with F := F', E := E' } := by
      simp [hlast]
    rw [hget]
    simpa [hlast] using hE'
  · have hb : S.stages.length - 1 <
        (S.stages.set idx.1 { S.stages[idx] with F := F', E := E' }).length := by
      simp; omega
    have hget : (S.stages.set idx.1 { S.stages[idx] with F := F', E := E' })[S.stages.length - 1] =
        S.stages[S.stages.length - 1] :=
      List.getElem_set_ne (by omega) hb
    rw [hget]

/-- Subbox inheritance (`Split(E₀)`, `inc/3-overview.tex`): any subbox `E'₀ ⊆ S.E₀` inherits all
stages of `S` as a valid `AdmissibleScaffold`. -/
@[expose] def restrictInit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (E'₀ : IntervalBox n)
    (hsub : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S.E₀ : Set (EuclideanSpace ℝ (Fin n)))) :
    AdmissibleScaffold f where
  E₀ := E'₀
  stages := S.stages
  admissible k := by
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceDIte]
      have h0 := S.admissible k
      simp only [hk, ↓reduceDIte] at h0
      exact h0.mono hsub Set.Subset.rfl Set.Subset.rfl
    · simp only [hk, ↓reduceDIte]
      have h0 := S.admissible k
      simpa [hk] using h0

/-- Initial box of `S.restrictInit E'₀ hsub`. -/
theorem restrictInit_E₀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (E'₀ : IntervalBox n)
    (hsub : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S.E₀ : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.restrictInit E'₀ hsub).E₀ = E'₀ := rfl

/-- Stage list of `S.restrictInit E'₀ hsub`. -/
theorem restrictInit_stages {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (E'₀ : IntervalBox n)
    (hsub : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S.E₀ : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.restrictInit E'₀ hsub).stages = S.stages := rfl

/-- Number of stages of `S.restrictInit E'₀ hsub`. -/
theorem restrictInit_numStages {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (E'₀ : IntervalBox n)
    (hsub : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S.E₀ : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.restrictInit E'₀ hsub).numStages = S.numStages := rfl

/-- Total elapsed time of `S.restrictInit E'₀ hsub`. -/
theorem restrictInit_totalTime {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (E'₀ : IntervalBox n)
    (hsub : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S.E₀ : Set (EuclideanSpace ℝ (Fin n)))) :
    (S.restrictInit E'₀ hsub).totalTime = S.totalTime := rfl

end AdmissibleScaffold

end Scaffold

end

end Papers.arxiv_2604_19068
