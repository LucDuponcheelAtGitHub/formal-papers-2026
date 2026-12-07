module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_05813.Defs
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fraïssé Construction of Doucha's Countable Rational Retraction Space and Its Completion

This module constructs Doucha's countable rational retraction triple `(DouchaRat, douchaR0,
douchaP0)` by inductively amalgamating all valid one-point rational retraction tasks
(`FinRatTriple`, `RetTask`, `extendFinRatTriple`, `douchaStage`), passes to the metric completion
`DouchaSpace`, proves the fundamental identity `douchaP x = retractDist douchaR x`, and establishes
approximate rational one-point extension for fixed points (`douchaSpace_exists_rat_approx_fixed`),
under standard Lean axioms.

## Main declarations

- `DouchaRat`, `douchaR0`, `douchaP0`: countable rational metric space and rational retraction
  triple built as the inductive limit of finite rational retraction triples.
- `douchaRat_exists_fixed`, `douchaRat_exists_nonfixed`: exact one-point rational retraction
  extension properties in `DouchaRat` for fixed and non-fixed points.
- `DouchaSpace`, `coeDoucha`, `douchaR`, `douchaP`: metric completion of `DouchaRat` together with
  the completed $1$-Lipschitz retraction and distance-to-retract function.
- `douchaP_eq_retractDist`: identification `douchaP x = retractDist douchaR x` on `DouchaSpace`.
- `douchaSpace_exists_rat_approx_fixed`: approximate rational one-point extension for fixed points
  over finite `douchaR`-invariant subsets of `DouchaSpace`.

## Source correspondence

Background construction for Section 1 & Section 2 of `main.tex`
(`arXiv:2604.05813v1`, lines 464–469, 521–529), formalizing M. Doucha, *Universal and homogeneous
structures on the Urysohn and Gurarii spaces*, Israel J. Math. **218** (2017), no. 1, 299–330,
Section 2.
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

/-! ### Finite Rational Retraction Triples and One-Point Extension Tasks -/

private structure FinRatTriple (n : ℕ) where
  d : Fin n → Fin n → ℚ
  r : Fin n → Fin n
  p : Fin n → ℚ
  nonneg : ∀ i j, 0 ≤ d i j
  eq_zero : ∀ i j, d i j = 0 ↔ i = j
  symm : ∀ i j, d i j = d j i
  triangle : ∀ i j k, d i k ≤ d i j + d j k
  r_lip : ∀ i j, d (r i) (r j) ≤ d i j
  r_idem : ∀ i, r (r i) = r i
  p_nonneg : ∀ i, 0 ≤ p i
  p_lip : ∀ i j, |p i - p j| ≤ d i j
  p_zero_iff : ∀ i, p i = 0 ↔ r i = i
  dist_r_le_two_p : ∀ i, d i (r i) ≤ 2 * p i

private abbrev RetTask := List (ℕ × ℚ) × ℚ × Option ℕ

private noncomputable def retTaskAt (m : ℕ) : RetTask :=
  match Encodable.decode (α := RetTask) (Nat.unpair m).1 with
  | some t => t
  | none => ([], 0, none)

private lemma exists_retTaskAt_gt (t : RetTask) (N : ℕ) :
    ∃ m > N, retTaskAt m = t := by
  let a := Encodable.encode t
  let m := Nat.pair a (N + 1)
  refine ⟨m, ?_, ?_⟩
  · have h2 : N + 1 ≤ m := Nat.right_le_pair a (N + 1)
    omega
  · simp [retTaskAt, m, a, Nat.unpair_pair]

private structure IsValidRetTask {n : ℕ} (M : FinRatTriple n) (t : RetTask) : Prop where
  ne_nil : t.1 ≠ []
  bounds : ∀ x ∈ t.1, ∃ _ : x.1 < n, 0 < x.2
  katetov : ∀ x₁ ∈ t.1, ∀ x₂ ∈ t.1, ∀ (h₁ : x₁.1 < n) (h₂ : x₂.1 < n),
    |x₁.2 - x₂.2| ≤ M.d ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ∧
    M.d ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ≤ x₁.2 + x₂.2
  p_compat : ∀ x ∈ t.1, ∀ (hx : x.1 < n), |t.2.1 - M.p ⟨x.1, hx⟩| ≤ x.2
  p_nonneg : 0 ≤ t.2.1
  target_compat : match t.2.2 with
    | none =>
      t.2.1 = 0 ∧
      ∀ x ∈ t.1, ∀ (hx : x.1 < n),
        ∃ y ∈ t.1, y.1 = (M.r ⟨x.1, hx⟩).1 ∧ y.2 ≤ x.2
    | some j =>
      0 < t.2.1 ∧
      ∃ (hj : j < n), M.r ⟨j, hj⟩ = ⟨j, hj⟩ ∧
        (∃ qj, (j, qj) ∈ t.1 ∧ qj ≤ 2 * t.2.1) ∧
        ∀ x ∈ t.1, ∀ (hx : x.1 < n), M.d ⟨j, hj⟩ (M.r ⟨x.1, hx⟩) ≤ x.2

private lemma foldr_min_le_of_mem' {α : Type*} [LinearOrder α] {l : List α} {a₀ x : α}
    (hx : x ∈ l) : l.foldr min a₀ ≤ x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hmem)

private lemma foldr_min_mem_of_ne_nil' {α : Type*} [LinearOrder α] {l : List α} (hl : l ≠ []) :
    l.foldr min (l.head hl) ∈ l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons y ys =>
    have hmem : ∀ (zs : List α) (a : α), a ∈ y :: ys → (∀ z ∈ zs, z ∈ y :: ys) →
        zs.foldr min a ∈ y :: ys := by
      intro zs
      induction zs with
      | nil => intro a ha _; exact ha
      | cons z zs ih =>
        intro a ha hzs
        simp only [List.foldr_cons]
        rcases min_choice z (zs.foldr min a) with h | h <;> rw [h]
        · exact hzs z (List.mem_cons_self ..)
        · exact ih a ha (fun w hw ↦ hzs w (List.mem_cons_of_mem z hw))
    exact hmem (y :: ys) y (List.mem_cons_self ..) (fun _ h ↦ h)

/-- Fallback distance used when `t` is not a valid task at stage `n`. -/
private def extFallback {n : ℕ} (M : FinRatTriple n) : ℚ :=
  1 + (∑ a : Fin n, ∑ b : Fin n, M.d a b) + ∑ a : Fin n, M.p a

private lemma extFallback_pos {n : ℕ} (M : FinRatTriple n) : 0 < extFallback M := by
  have hd : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, M.d a b :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ M.nonneg a b
  have hp : 0 ≤ ∑ a : Fin n, M.p a := Finset.sum_nonneg fun a _ ↦ M.p_nonneg a
  dsimp only [extFallback]
  linarith

private lemma extFallback_ge_d {n : ℕ} (M : FinRatTriple n) (i j : Fin n) :
    M.d i j ≤ extFallback M := by
  have h1 : M.d i j ≤ ∑ b : Fin n, M.d i b :=
    Finset.single_le_sum (fun b _ ↦ M.nonneg i b) (Finset.mem_univ j)
  have h2 : ∑ b : Fin n, M.d i b ≤ ∑ a : Fin n, ∑ b : Fin n, M.d a b :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ M.nonneg a b) (Finset.mem_univ i)
  have hp : 0 ≤ ∑ a : Fin n, M.p a := Finset.sum_nonneg fun a _ ↦ M.p_nonneg a
  dsimp only [extFallback]
  linarith

private lemma extFallback_ge_p {n : ℕ} (M : FinRatTriple n) (i : Fin n) :
    M.p i ≤ extFallback M := by
  have hd : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, M.d a b :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ M.nonneg a b
  have hp : M.p i ≤ ∑ a : Fin n, M.p a :=
    Finset.single_le_sum (fun a _ ↦ M.p_nonneg a) (Finset.mem_univ i)
  dsimp only [extFallback]
  linarith

/-- Helper computing the Katětov distance vector `f : Fin n → ℚ` for `extendFinRatTriple`. -/
private noncomputable def extDist {n : ℕ} (M : FinRatTriple n) (t : RetTask) (i : Fin n) : ℚ :=
  @dite _ (IsValidRetTask M t) (Classical.propDecidable _)
    (fun hvalid ↦
      let vals : List ℚ := t.1.attach.map fun x ↦
        x.1.2 + M.d ⟨x.1.1, (hvalid.bounds x.1 x.2).1⟩ i
      vals.foldr min (vals.head (by simp [vals, hvalid.ne_nil])))
    (fun _ ↦ extFallback M)

private lemma extDist_of_not_valid {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : ¬ IsValidRetTask M t) (i : Fin n) :
    extDist M t i = extFallback M := by
  dsimp only [extDist]
  exact dite_eq_right_of_eq_false (eq_false hvalid)

private lemma extDist_of_valid {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : IsValidRetTask M t) (i : Fin n) :
    ∃ (x : ℕ × ℚ) (hx : x ∈ t.1), extDist M t i = x.2 + M.d ⟨x.1, (hvalid.bounds x hx).1⟩ i := by
  dsimp only [extDist]
  rw [dite_eq_left_of_eq_true (eq_true hvalid)]
  set vals : List ℚ := t.1.attach.map fun x ↦
    x.1.2 + M.d ⟨x.1.1, (hvalid.bounds x.1 x.2).1⟩ i
  have hne : vals ≠ [] := by simp [vals, hvalid.ne_nil]
  rcases List.mem_map.mp (foldr_min_mem_of_ne_nil' hne) with ⟨⟨x, hx⟩, _, heq⟩
  exact ⟨x, hx, heq.symm⟩

private lemma extDist_le_of_valid {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : IsValidRetTask M t) (i : Fin n) (x : ℕ × ℚ) (hx : x ∈ t.1) :
    extDist M t i ≤ x.2 + M.d ⟨x.1, (hvalid.bounds x hx).1⟩ i := by
  dsimp only [extDist]
  rw [dite_eq_left_of_eq_true (eq_true hvalid)]
  set vals : List ℚ := t.1.attach.map fun y ↦
    y.1.2 + M.d ⟨y.1.1, (hvalid.bounds y.1 y.2).1⟩ i
  have hne : vals ≠ [] := by simp [vals, hvalid.ne_nil]
  exact foldr_min_le_of_mem' (a₀ := vals.head hne)
    (List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩)

private lemma extDist_eq_of_mem_valid {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : IsValidRetTask M t) (x : ℕ × ℚ) (hx : x ∈ t.1) :
    extDist M t ⟨x.1, (hvalid.bounds x hx).1⟩ = x.2 := by
  apply le_antisymm
  · have hle := extDist_le_of_valid M t hvalid ⟨x.1, (hvalid.bounds x hx).1⟩ x hx
    have hz : M.d ⟨x.1, (hvalid.bounds x hx).1⟩ ⟨x.1, (hvalid.bounds x hx).1⟩ = 0 :=
      (M.eq_zero _ _).mpr rfl
    linarith
  · obtain ⟨y, hy, heq⟩ := extDist_of_valid M t hvalid ⟨x.1, (hvalid.bounds x hx).1⟩
    rw [heq]
    have habs := (hvalid.katetov x hx y hy (hvalid.bounds x hx).1 (hvalid.bounds y hy).1).1
    rw [abs_le, M.symm] at habs
    linarith

private lemma extDist_pos {n : ℕ} (M : FinRatTriple n) (t : RetTask) (i : Fin n) :
    0 < extDist M t i := by
  by_cases hvalid : IsValidRetTask M t
  · obtain ⟨x, hx, heq⟩ := extDist_of_valid M t hvalid i
    rw [heq]
    linarith [(hvalid.bounds x hx).2, M.nonneg ⟨x.1, (hvalid.bounds x hx).1⟩ i]
  · rw [extDist_of_not_valid M t hvalid]
    exact extFallback_pos M

private lemma extDist_tri1 {n : ℕ} (M : FinRatTriple n) (t : RetTask) (i j : Fin n) :
    extDist M t i ≤ extDist M t j + M.d j i := by
  by_cases hvalid : IsValidRetTask M t
  · obtain ⟨x, hx, heq⟩ := extDist_of_valid M t hvalid j
    have hle := extDist_le_of_valid M t hvalid i x hx
    have htr := M.triangle ⟨x.1, (hvalid.bounds x hx).1⟩ j i
    linarith
  · rw [extDist_of_not_valid M t hvalid, extDist_of_not_valid M t hvalid]
    linarith [M.nonneg j i]

private lemma extDist_tri2 {n : ℕ} (M : FinRatTriple n) (t : RetTask) (i j : Fin n) :
    M.d i j ≤ extDist M t i + extDist M t j := by
  by_cases hvalid : IsValidRetTask M t
  · obtain ⟨x₁, hx₁, heq₁⟩ := extDist_of_valid M t hvalid i
    obtain ⟨x₂, hx₂, heq₂⟩ := extDist_of_valid M t hvalid j
    have h12 := (hvalid.katetov x₁ hx₁ x₂ hx₂ (hvalid.bounds x₁ hx₁).1 (hvalid.bounds x₂ hx₂).1).2
    have ht1 := M.triangle i ⟨x₁.1, (hvalid.bounds x₁ hx₁).1⟩ j
    have ht2 := M.triangle ⟨x₁.1, (hvalid.bounds x₁ hx₁).1⟩ ⟨x₂.1, (hvalid.bounds x₂ hx₂).1⟩ j
    have hsym := M.symm i ⟨x₁.1, (hvalid.bounds x₁ hx₁).1⟩
    linarith
  · rw [extDist_of_not_valid M t hvalid, extDist_of_not_valid M t hvalid]
    linarith [extFallback_ge_d M i j, extFallback_pos M]

private noncomputable def extNewR {n : ℕ} (M : FinRatTriple n) (t : RetTask) : Fin (n + 1) :=
  @dite _ (IsValidRetTask M t) (Classical.propDecidable _)
    (fun hvalid ↦
      match h : t.2.2 with
      | none => Fin.last n
      | some j =>
        have hj : j < n := by
          have h2 := hvalid.target_compat
          rw [h] at h2
          exact h2.2.choose
        ⟨j, Nat.lt_succ_of_lt hj⟩)
    (fun _ ↦ Fin.last n)

private lemma extNewR_of_not_valid {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : ¬ IsValidRetTask M t) : extNewR M t = Fin.last n := by
  dsimp only [extNewR]
  exact dite_eq_right_of_eq_false (eq_false hvalid)

private lemma extNewR_of_valid_none {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : IsValidRetTask M t) (htgt : t.2.2 = none) :
    extNewR M t = Fin.last n := by
  dsimp only [extNewR]
  rw [dite_eq_left_of_eq_true (eq_true hvalid)]
  split
  · rfl
  · rename_i j heq
    rw [htgt] at heq
    cases heq

private lemma extNewR_of_valid_some {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : IsValidRetTask M t) {j : ℕ} (htgt : t.2.2 = some j) (hj : j < n) :
    extNewR M t = ⟨j, Nat.lt_succ_of_lt hj⟩ := by
  dsimp only [extNewR]
  rw [dite_eq_left_of_eq_true (eq_true hvalid)]
  split
  · rename_i heq
    rw [htgt] at heq
    cases heq
  · rename_i k heq
    rw [htgt] at heq
    cases heq
    rfl

private noncomputable def extNewP {n : ℕ} (M : FinRatTriple n) (t : RetTask) : ℚ :=
  @ite _ (IsValidRetTask M t) (Classical.propDecidable _) t.2.1 0

private lemma extNewP_of_valid {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : IsValidRetTask M t) : extNewP M t = t.2.1 :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hvalid).elim

private lemma extNewP_of_not_valid {n : ℕ} (M : FinRatTriple n) (t : RetTask)
    (hvalid : ¬ IsValidRetTask M t) : extNewP M t = 0 :=
  (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hvalid h).elim

private lemma extNewP_lip {n : ℕ} (M : FinRatTriple n) (t : RetTask) (i : Fin n) :
    |M.p i - extNewP M t| ≤ extDist M t i := by
  by_cases hvalid : IsValidRetTask M t
  · rw [extNewP_of_valid M t hvalid]
    obtain ⟨x, hx, heq⟩ := extDist_of_valid M t hvalid i
    rw [heq]
    have hp1 := hvalid.p_compat x hx (hvalid.bounds x hx).1
    have hp2 := M.p_lip ⟨x.1, (hvalid.bounds x hx).1⟩ i
    rw [abs_le] at hp1 hp2 ⊢
    constructor <;> linarith
  · rw [extNewP_of_not_valid M t hvalid, extDist_of_not_valid M t hvalid,
      sub_zero, abs_of_nonneg (M.p_nonneg i)]
    exact extFallback_ge_p M i

private noncomputable def extendFinRatTriple {n : ℕ} (M : FinRatTriple n) (t : RetTask) :
    FinRatTriple (n + 1) where
  d i j :=
    if hi : i.1 < n then
      if hj : j.1 < n then M.d ⟨i.1, hi⟩ ⟨j.1, hj⟩ else extDist M t ⟨i.1, hi⟩
    else
      if hj : j.1 < n then extDist M t ⟨j.1, hj⟩ else 0
  r i := if hi : i.1 < n then (M.r ⟨i.1, hi⟩).castSucc else extNewR M t
  p i := if hi : i.1 < n then M.p ⟨i.1, hi⟩ else extNewP M t
  nonneg i j := by
    split_ifs with hi hj hj
    · exact M.nonneg _ _
    · exact (extDist_pos M t _).le
    · exact (extDist_pos M t _).le
    · exact le_rfl
  eq_zero i j := by
    split_ifs with hi hj hj
    · rw [M.eq_zero]
      exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
        fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    · exact ⟨fun h ↦ by linarith [extDist_pos M t ⟨i.1, hi⟩], fun h ↦ (hj (h ▸ hi)).elim⟩
    · exact ⟨fun h ↦ by linarith [extDist_pos M t ⟨j.1, hj⟩], fun h ↦ (hi (h.symm ▸ hj)).elim⟩
    · simp only [true_iff]; exact Fin.ext (by omega)
  symm i j := by
    split_ifs with hi hj hj <;> try rfl
    exact M.symm _ _
  triangle i j k := by
    split_ifs with hi hk hj hj hk hj hj
    · exact M.triangle _ _ _
    · exact extDist_tri2 M t _ _
    · have h1 := extDist_tri1 M t ⟨i.1, hi⟩ ⟨j.1, hj⟩; rw [M.symm] at h1; linarith
    · linarith
    · exact extDist_tri1 M t _ _
    · linarith
    · linarith [extDist_pos M t ⟨j.1, hj⟩]
    · linarith
  r_lip i j := by
    have hstep_new : ∀ a : Fin n,
        (if hi : (M.r a).1 < n then
          if hj : (extNewR M t).1 < n then M.d ⟨(M.r a).1, hi⟩ ⟨(extNewR M t).1, hj⟩
          else extDist M t ⟨(M.r a).1, hi⟩
        else if hj : (extNewR M t).1 < n then extDist M t ⟨(extNewR M t).1, hj⟩ else 0) ≤
        extDist M t a := by
      intro a
      rw [dite_eq_left_of_eq_true (eq_true (M.r a).2)]
      by_cases hvalid : IsValidRetTask M t
      · cases htgt : t.2.2 with
        | none =>
          rw [extNewR_of_valid_none M t hvalid htgt]
          have hnot : ¬ (Fin.last n : Fin (n + 1)).1 < n := by simp
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          obtain ⟨x, hx, heq⟩ := extDist_of_valid M t hvalid a
          have htc := hvalid.target_compat
          rw [htgt] at htc
          obtain ⟨y, hy, hy1, hy2⟩ := htc.2 x hx (hvalid.bounds x hx).1
          have hle := extDist_le_of_valid M t hvalid (M.r a) y hy
          have hy_fin :
              (⟨y.1, (hvalid.bounds y hy).1⟩ : Fin n) = M.r ⟨x.1, (hvalid.bounds x hx).1⟩ :=
            Fin.ext hy1
          have hrlip := M.r_lip ⟨x.1, (hvalid.bounds x hx).1⟩ a
          rw [← hy_fin] at hrlip
          linarith
        | some j =>
          have htc := hvalid.target_compat
          rw [htgt] at htc
          have hj : j < n := htc.2.choose
          rw [extNewR_of_valid_some M t hvalid htgt hj]
          simp only [hj, ↓reduceDIte]
          obtain ⟨x, hx, heq⟩ := extDist_of_valid M t hvalid a
          have hdx := htc.2.choose_spec.2.2 x hx (hvalid.bounds x hx).1
          have hrlip := M.r_lip ⟨x.1, (hvalid.bounds x hx).1⟩ a
          have htri := M.triangle (M.r a) (M.r ⟨x.1, (hvalid.bounds x hx).1⟩) ⟨j, hj⟩
          have hsym1 := M.symm (M.r a) (M.r ⟨x.1, (hvalid.bounds x hx).1⟩)
          have hsym2 := M.symm ⟨j, hj⟩ (M.r ⟨x.1, (hvalid.bounds x hx).1⟩)
          linarith
      · rw [extNewR_of_not_valid M t hvalid]
        have hnot : ¬ (Fin.last n : Fin (n + 1)).1 < n := by simp
        rw [dite_eq_right_of_eq_false (eq_false hnot),
          extDist_of_not_valid M t hvalid, extDist_of_not_valid M t hvalid]
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · simp only [hi, hj, ↓reduceDIte, Fin.val_castSucc, (M.r _).2]
      exact M.r_lip _ _
    · simp only [hi, hj, ↓reduceDIte, Fin.val_castSucc]
      exact hstep_new ⟨i.1, hi⟩
    · simp only [hi, hj, ↓reduceDIte, Fin.val_castSucc]
      have hsym : (if h1 : (extNewR M t).1 < n then
            if h2 : (M.r ⟨j.1, hj⟩).1 < n then M.d ⟨(extNewR M t).1, h1⟩ ⟨(M.r ⟨j.1, hj⟩).1, h2⟩
            else extDist M t ⟨(extNewR M t).1, h1⟩
          else if h2 : (M.r ⟨j.1, hj⟩).1 < n then extDist M t ⟨(M.r ⟨j.1, hj⟩).1, h2⟩ else 0) =
          (if h2 : (M.r ⟨j.1, hj⟩).1 < n then
            if h1 : (extNewR M t).1 < n then M.d ⟨(M.r ⟨j.1, hj⟩).1, h2⟩ ⟨(extNewR M t).1, h1⟩
            else extDist M t ⟨(M.r ⟨j.1, hj⟩).1, h2⟩
          else if h1 : (extNewR M t).1 < n then extDist M t ⟨(extNewR M t).1, h1⟩ else 0) := by
        split_ifs <;> try rfl
        exact M.symm _ _
      rw [hsym]
      exact hstep_new ⟨j.1, hj⟩
    · simp only [hi, hj, ↓reduceDIte]
      split_ifs with h1
      · exact ((M.eq_zero _ _).mpr rfl).le
      · exact le_rfl
  r_idem i := by
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte, Fin.val_castSucc, (M.r _).2]
      apply Fin.ext
      simp only [Fin.val_castSucc]
      exact congrArg Fin.val (M.r_idem ⟨i.1, hi⟩)
    · simp only [hi, ↓reduceDIte]
      by_cases hvalid : IsValidRetTask M t
      · cases htgt : t.2.2 with
        | none =>
          rw [extNewR_of_valid_none M t hvalid htgt]
          simp
        | some j =>
          have htc := hvalid.target_compat
          rw [htgt] at htc
          have hj : j < n := htc.2.choose
          have hfix : M.r ⟨j, hj⟩ = ⟨j, hj⟩ := htc.2.choose_spec.1
          rw [extNewR_of_valid_some M t hvalid htgt hj]
          simp only [hj, ↓reduceDIte]
          apply Fin.ext
          simpa using congrArg Fin.val hfix
      · rw [extNewR_of_not_valid M t hvalid]
        simp
  p_nonneg i := by
    split_ifs with hi
    · exact M.p_nonneg _
    · by_cases hvalid : IsValidRetTask M t
      · rw [extNewP_of_valid M t hvalid]; exact hvalid.p_nonneg
      · rw [extNewP_of_not_valid M t hvalid]
  p_lip i j := by
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · simp only [hi, hj, ↓reduceDIte]; exact M.p_lip _ _
    · simp only [hi, hj, ↓reduceDIte]; exact extNewP_lip M t ⟨i.1, hi⟩
    · simp only [hi, hj, ↓reduceDIte]; rw [abs_sub_comm]; exact extNewP_lip M t ⟨j.1, hj⟩
    · simp only [hi, hj, ↓reduceDIte, sub_self, abs_zero, le_rfl]
  p_zero_iff i := by
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte]
      rw [M.p_zero_iff]
      exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
        fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    · have hi_last : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hi_last]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      by_cases hvalid : IsValidRetTask M t
      · rw [extNewP_of_valid M t hvalid]
        cases htgt : t.2.2 with
        | none =>
          rw [extNewR_of_valid_none M t hvalid htgt]
          have htc := hvalid.target_compat
          rw [htgt] at htc
          simp [htc.1]
        | some j =>
          have htc := hvalid.target_compat
          rw [htgt] at htc
          have hpos : 0 < t.2.1 := htc.1
          have hj : j < n := htc.2.choose
          rw [extNewR_of_valid_some M t hvalid htgt hj]
          constructor
          · intro hp0; linarith
          · intro hEq; have := congrArg Fin.val hEq; simp only [Fin.val_last] at this; omega
      · rw [extNewP_of_not_valid M t hvalid, extNewR_of_not_valid M t hvalid]
        simp
  dist_r_le_two_p i := by
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte, Fin.val_castSucc, (M.r _).2]
      exact M.dist_r_le_two_p ⟨i.1, hi⟩
    · have hi_last : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hi_last]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      by_cases hvalid : IsValidRetTask M t
      · rw [extNewP_of_valid M t hvalid]
        cases htgt : t.2.2 with
        | none =>
          rw [extNewR_of_valid_none M t hvalid htgt]
          have htc := hvalid.target_compat
          rw [htgt] at htc
          simp [htc.1]
        | some j =>
          have htc := hvalid.target_compat
          rw [htgt] at htc
          have hj : j < n := htc.2.choose
          obtain ⟨qj, hqj_mem, hqj_le⟩ := htc.2.choose_spec.2.1
          rw [extNewR_of_valid_some M t hvalid htgt hj]
          simp only [hj, ↓reduceDIte]
          have hEq := extDist_eq_of_mem_valid M t hvalid (j, qj) hqj_mem
          have hfin : (⟨j, hj⟩ : Fin n) = ⟨(j, qj).1, (hvalid.bounds (j, qj) hqj_mem).1⟩ := rfl
          rw [hfin, hEq]
          exact hqj_le
      · rw [extNewP_of_not_valid M t hvalid, extNewR_of_not_valid M t hvalid]
        simp

/-! ### Inductive Limit `DouchaRat` and Rational One-Point Extension Properties -/

private noncomputable def douchaStage : (n : ℕ) → FinRatTriple n
  | 0 =>
    { d := fun i _ ↦ Fin.elim0 i
      r := fun i ↦ Fin.elim0 i
      p := fun i ↦ Fin.elim0 i
      nonneg := fun i _ ↦ Fin.elim0 i
      eq_zero := fun i _ ↦ Fin.elim0 i
      symm := fun i _ ↦ Fin.elim0 i
      triangle := fun i _ _ ↦ Fin.elim0 i
      r_lip := fun i _ ↦ Fin.elim0 i
      r_idem := fun i ↦ Fin.elim0 i
      p_nonneg := fun i ↦ Fin.elim0 i
      p_lip := fun i _ ↦ Fin.elim0 i
      p_zero_iff := fun i ↦ Fin.elim0 i
      dist_r_le_two_p := fun i ↦ Fin.elim0 i }
  | n + 1 => extendFinRatTriple (douchaStage n) (retTaskAt n)

private lemma douchaStage_d_eq_of_le {m n : ℕ} (hmn : m ≤ n) (i j : Fin m) :
    (douchaStage n).d ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩ =
      (douchaStage m).d i j := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hstep : (extendFinRatTriple (douchaStage k) (retTaskAt k)).d
        ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 hmk)⟩
        ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.2 hmk)⟩ =
        (douchaStage k).d ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hmk⟩ := by
      simp [extendFinRatTriple, Nat.lt_of_lt_of_le i.2 hmk, Nat.lt_of_lt_of_le j.2 hmk]
    exact hstep.trans ih

private lemma douchaStage_r_eq_of_le {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    ((douchaStage n).r ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩).1 = ((douchaStage m).r i).1 := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hstep : ((extendFinRatTriple (douchaStage k) (retTaskAt k)).r
        ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 hmk)⟩).1 =
        ((douchaStage k).r ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩).1 := by
      simp [extendFinRatTriple, Nat.lt_of_lt_of_le i.2 hmk]
    exact hstep.trans ih

private lemma douchaStage_p_eq_of_le {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (douchaStage n).p ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ = (douchaStage m).p i := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hstep : (extendFinRatTriple (douchaStage k) (retTaskAt k)).p
        ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 hmk)⟩ =
        (douchaStage k).p ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩ := by
      simp [extendFinRatTriple, Nat.lt_of_lt_of_le i.2 hmk]
    exact hstep.trans ih

private noncomputable def douchaRatDist (i j : ℕ) : ℚ :=
  (douchaStage (max i j + 1)).d ⟨i, by omega⟩ ⟨j, by omega⟩

private noncomputable def douchaRatR (i : ℕ) : ℕ :=
  ((douchaStage (i + 1)).r ⟨i, by omega⟩).1

private noncomputable def douchaRatP (i : ℕ) : ℚ :=
  (douchaStage (i + 1)).p ⟨i, by omega⟩

private lemma douchaRatDist_eq_stage {N i j : ℕ} (hi : i < N) (hj : j < N) :
    douchaRatDist i j = (douchaStage N).d ⟨i, hi⟩ ⟨j, hj⟩ :=
  (douchaStage_d_eq_of_le (by omega : max i j + 1 ≤ N) ⟨i, by omega⟩ ⟨j, by omega⟩).symm

private lemma douchaRatR_eq_stage {N i : ℕ} (hi : i < N) :
    douchaRatR i = ((douchaStage N).r ⟨i, hi⟩).1 :=
  (douchaStage_r_eq_of_le (by omega : i + 1 ≤ N) ⟨i, by omega⟩).symm

private lemma douchaRatR_lt_stage {N i : ℕ} (hi : i < N) : douchaRatR i < N := by
  rw [douchaRatR_eq_stage hi]
  exact ((douchaStage N).r ⟨i, hi⟩).2

private lemma douchaRatP_eq_stage {N i : ℕ} (hi : i < N) :
    douchaRatP i = (douchaStage N).p ⟨i, hi⟩ :=
  (douchaStage_p_eq_of_le (by omega : i + 1 ≤ N) ⟨i, by omega⟩).symm

/-- Countable rational carrier for Doucha's Fraïssé retraction triple. -/
structure DouchaRat : Type where
  /-- Underlying natural-number stage index. -/
  idx : ℕ
  deriving DecidableEq

lemma DouchaRat.ext {x y : DouchaRat} (h : x.idx = y.idx) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

instance instCountableDouchaRat : Countable DouchaRat :=
  Function.Injective.countable (f := fun x : DouchaRat ↦ x.idx) fun _ _ h ↦ DouchaRat.ext h

instance instNonemptyDouchaRat : Nonempty DouchaRat := ⟨⟨0⟩⟩

end Papers.arxiv_2604_05813

end

public section

namespace Papers.arxiv_2604_05813

/-- Rational distance between points of `DouchaRat`. -/
noncomputable def DouchaRat.ratDist (x y : DouchaRat) : ℚ :=
  douchaRatDist x.idx y.idx

private lemma DouchaRat.ratDist_eq (x y : DouchaRat) :
    DouchaRat.ratDist x y = douchaRatDist x.idx y.idx := rfl

/-- Rational $1$-Lipschitz retraction on `DouchaRat`. -/
noncomputable def douchaR0 (x : DouchaRat) : DouchaRat := ⟨douchaRatR x.idx⟩

private lemma douchaR0_idx (x : DouchaRat) : (douchaR0 x).idx = douchaRatR x.idx := rfl

/-- Rational-valued distance-to-retract function on `DouchaRat`. -/
noncomputable def DouchaRat.ratP (x : DouchaRat) : ℚ := douchaRatP x.idx

private lemma DouchaRat.ratP_eq (x : DouchaRat) : DouchaRat.ratP x = douchaRatP x.idx := rfl

/-- Real-valued distance-to-retract function on `DouchaRat`. -/
noncomputable def douchaP0 (x : DouchaRat) : ℝ := (DouchaRat.ratP x : ℝ)

private lemma douchaP0_eq (x : DouchaRat) : douchaP0 x = (douchaRatP x.idx : ℝ) := rfl

end Papers.arxiv_2604_05813

end

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

noncomputable instance instMetricSpaceDouchaRat : MetricSpace DouchaRat where
  dist x y := (DouchaRat.ratDist x y : ℝ)
  dist_self x := by
    rw [DouchaRat.ratDist_eq, douchaRatDist_eq_stage (N := x.idx + 1) (by omega) (by omega),
      ((douchaStage (x.idx + 1)).eq_zero _ _).mpr rfl]
    simp
  dist_comm x y := by
    congr 1
    rw [DouchaRat.ratDist_eq, DouchaRat.ratDist_eq,
      douchaRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega),
      douchaRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega)]
    exact (douchaStage _).symm _ _
  dist_triangle x y z := by
    rw [DouchaRat.ratDist_eq, DouchaRat.ratDist_eq, DouchaRat.ratDist_eq]
    exact_mod_cast (by
      let N := max (max x.idx y.idx) z.idx + 1
      rw [douchaRatDist_eq_stage (N := N) (by omega) (by omega),
        douchaRatDist_eq_stage (N := N) (by omega) (by omega),
        douchaRatDist_eq_stage (N := N) (by omega) (by omega)]
      exact (douchaStage N).triangle _ _ _)
  eq_of_dist_eq_zero {x y} h := by
    rw [DouchaRat.ratDist_eq] at h
    have hq : douchaRatDist x.idx y.idx = 0 := by exact_mod_cast h
    rw [douchaRatDist_eq_stage (N := max x.idx y.idx + 1) (by omega) (by omega),
      (douchaStage _).eq_zero] at hq
    exact DouchaRat.ext (congrArg Fin.val hq)

private lemma DouchaRat.dist_eq (x y : DouchaRat) :
    dist x y = (douchaRatDist x.idx y.idx : ℝ) :=
  congrArg Rat.cast (DouchaRat.ratDist_eq x y)

lemma douchaR0_lipschitz : LipschitzWith 1 douchaR0 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  rw [DouchaRat.dist_eq, DouchaRat.dist_eq, douchaR0_idx, douchaR0_idx]
  let N := max x.idx y.idx + 1
  have hx : x.idx < N := by omega
  have hy : y.idx < N := by omega
  have hrx : douchaRatR x.idx < N := douchaRatR_lt_stage hx
  have hry : douchaRatR y.idx < N := douchaRatR_lt_stage hy
  exact_mod_cast (by
    rw [douchaRatDist_eq_stage hrx hry, douchaRatDist_eq_stage hx hy]
    have h1 : (⟨douchaRatR x.idx, hrx⟩ : Fin N) = (douchaStage N).r ⟨x.idx, hx⟩ :=
      Fin.ext (douchaRatR_eq_stage hx)
    have h2 : (⟨douchaRatR y.idx, hry⟩ : Fin N) = (douchaStage N).r ⟨y.idx, hy⟩ :=
      Fin.ext (douchaRatR_eq_stage hy)
    rw [h1, h2]
    exact (douchaStage N).r_lip _ _)

lemma douchaR0_idem (x : DouchaRat) : douchaR0 (douchaR0 x) = douchaR0 x := by
  apply DouchaRat.ext
  let N := x.idx + 1
  have hx : x.idx < N := by omega
  have hrx : douchaRatR x.idx < N := douchaRatR_lt_stage hx
  rw [douchaR0_idx, douchaR0_idx, douchaRatR_eq_stage hrx]
  have h1 : (⟨douchaRatR x.idx, hrx⟩ : Fin N) = (douchaStage N).r ⟨x.idx, hx⟩ :=
    Fin.ext (douchaRatR_eq_stage hx)
  rw [h1, douchaRatR_eq_stage hx]
  exact congrArg Fin.val ((douchaStage N).r_idem ⟨x.idx, hx⟩)

lemma douchaP0_lipschitz : LipschitzWith 1 douchaP0 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [douchaP0_eq, douchaP0_eq, DouchaRat.dist_eq]
  let N := max x.idx y.idx + 1
  have hx : x.idx < N := by omega
  have hy : y.idx < N := by omega
  exact_mod_cast (by
    rw [douchaRatP_eq_stage hx, douchaRatP_eq_stage hy, douchaRatDist_eq_stage hx hy]
    exact (douchaStage N).p_lip ⟨x.idx, hx⟩ ⟨y.idx, hy⟩)

lemma douchaP0_nonneg (x : DouchaRat) : 0 ≤ douchaP0 x := by
  rw [douchaP0_eq]
  exact_mod_cast (by
    rw [douchaRatP_eq_stage (N := x.idx + 1) (by omega)]
    exact (douchaStage (x.idx + 1)).p_nonneg ⟨x.idx, by omega⟩)

lemma douchaP0_zero_iff (x : DouchaRat) : douchaP0 x = 0 ↔ douchaR0 x = x := by
  have hx : x.idx < x.idx + 1 := by omega
  rw [douchaP0_eq, Rat.cast_eq_zero, douchaRatP_eq_stage hx, (douchaStage (x.idx + 1)).p_zero_iff]
  constructor
  · intro h
    apply DouchaRat.ext
    rw [douchaR0_idx, douchaRatR_eq_stage hx]
    exact congrArg Fin.val h
  · intro h
    apply Fin.ext
    have hidx := congrArg DouchaRat.idx h
    rw [douchaR0_idx] at hidx
    rwa [← douchaRatR_eq_stage hx]

/-- Exact one-point rational retraction extension property in `DouchaRat` (fixed-point case):
given a nonempty finite `douchaR0`-invariant set `A ⊆ DouchaRat` and positive rationals
`f : A → ℚ` satisfying Katětov inequalities, `douchaP0 a ≤ f a`, and `f (douchaR0 a) ≤ f a`, there
exists a fixed point `z` with `douchaR0 z = z`, `douchaP0 z = 0`, and `dist z a = f a`. -/
lemma douchaRat_exists_fixed (A : Finset DouchaRat) (hA : ∀ a ∈ A, douchaR0 a ∈ A)
    (f : A → ℚ) (hAne : A.Nonempty)
    (hf : IsOnePointMetricExt (fun a : A ↦ (f a : ℝ)))
    (hp : ∀ a : A, douchaP0 a.1 ≤ (f a : ℝ))
    (hr : ∀ a : A, f ⟨douchaR0 a.1, hA a.1 a.2⟩ ≤ f a) :
    ∃ z : DouchaRat, douchaR0 z = z ∧ douchaP0 z = 0 ∧ ∀ a : A, dist z a.1 = (f a : ℝ) := by
  classical
  let dists : List (ℕ × ℚ) := A.attach.toList.map fun a ↦ (a.1.idx, f a)
  let t : RetTask := (dists, 0, none)
  let N : ℕ := A.sup (fun x : DouchaRat ↦ x.idx) + 1
  obtain ⟨m, hmN, hmt⟩ := exists_retTaskAt_gt t N
  have hvalid : IsValidRetTask (douchaStage m) t := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_⟩
    · intro hnil
      obtain ⟨a₀, ha₀⟩ := hAne
      have hmem : (a₀.idx, f ⟨a₀, ha₀⟩) ∈ dists :=
        List.mem_map.mpr ⟨⟨a₀, ha₀⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      change dists = [] at hnil
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    · intro x hx
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      have haN : a.1.idx < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun x : DouchaRat ↦ x.idx) a.2)
      have hpos : (0 : ℝ) < (f a : ℝ) := hf.1 a
      exact ⟨lt_trans haN hmN, by exact_mod_cast hpos⟩
    · intro x₁ hx₁ x₂ hx₂ h₁ h₂
      rcases List.mem_map.mp hx₁ with ⟨a₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨a₂, _, rfl⟩
      have hd : ((douchaStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) = dist a₁ a₂ := by
        change _ = dist a₁.1 a₂.1
        rw [DouchaRat.dist_eq, douchaRatDist_eq_stage h₁ h₂]
      have h12 := hf.2 a₁ a₂
      constructor
      · exact_mod_cast (show |(f a₁ : ℝ) - (f a₂ : ℝ)| ≤
            ((douchaStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) by rw [hd]; exact h12.1)
      · exact_mod_cast (show ((douchaStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) ≤
            (f a₁ : ℝ) + (f a₂ : ℝ) by rw [hd]; exact h12.2)
    · intro x hx hxm
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      have hpa : ((douchaStage m).p ⟨a.1.idx, hxm⟩ : ℝ) = douchaP0 a.1 := by
        rw [douchaP0_eq, douchaRatP_eq_stage hxm]
      have hnn := douchaP0_nonneg a.1
      have hle := hp a
      exact_mod_cast (show |(0 : ℝ) - ((douchaStage m).p ⟨a.1.idx, hxm⟩ : ℝ)| ≤ (f a : ℝ) by
        rw [hpa, zero_sub, abs_neg, abs_of_nonneg hnn]; exact hle)
    · refine ⟨rfl, fun x hx hxm ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      let ra : A := ⟨douchaR0 a.1, hA a.1 a.2⟩
      refine ⟨(ra.1.idx, f ra),
        List.mem_map.mpr ⟨ra, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩,
        ?_, hr a⟩
      change (douchaR0 a.1).idx = _
      rw [douchaR0_idx]
      exact douchaRatR_eq_stage hxm
  refine ⟨⟨m⟩, ?_, ?_, ?_⟩
  · apply DouchaRat.ext
    rw [douchaR0_idx]
    change douchaRatR m = m
    rw [douchaRatR_eq_stage (N := m + 1) (Nat.lt_succ_self m)]
    change ((extendFinRatTriple (douchaStage m) (retTaskAt m)).r (Fin.last m)).1 = m
    rw [hmt]
    simp [extendFinRatTriple, extNewR_of_valid_none (douchaStage m) t hvalid rfl]
  · rw [douchaP0_eq]
    change (douchaRatP m : ℝ) = 0
    rw [douchaRatP_eq_stage (N := m + 1) (Nat.lt_succ_self m)]
    change ((extendFinRatTriple (douchaStage m) (retTaskAt m)).p (Fin.last m) : ℝ) = 0
    rw [hmt]
    simp [extendFinRatTriple, extNewP_of_valid (douchaStage m) t hvalid, t]
  · intro a
    have haN : a.1.idx < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun x : DouchaRat ↦ x.idx) a.2)
    have ham : a.1.idx < m := lt_trans haN hmN
    rw [DouchaRat.dist_eq]
    change (douchaRatDist m a.1.idx : ℝ) = (f a : ℝ)
    rw [douchaRatDist_eq_stage (N := m + 1) (Nat.lt_succ_self m) (Nat.lt_succ_of_lt ham)]
    change ((extendFinRatTriple (douchaStage m) (retTaskAt m)).d (Fin.last m)
      ⟨a.1.idx, Nat.lt_succ_of_lt ham⟩ : ℝ) = (f a : ℝ)
    have hnot : ¬ (Fin.last m : Fin (m + 1)).1 < m := by simp
    dsimp only [extendFinRatTriple]
    rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true ham), hmt]
    have hmem : (a.1.idx, f a) ∈ t.1 :=
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    exact_mod_cast extDist_eq_of_mem_valid (douchaStage m) t hvalid (a.1.idx, f a) hmem

lemma douchaRat_dist_r_le_two_p (x : DouchaRat) :
    dist x (douchaR0 x) ≤ 2 * douchaP0 x := by
  let N := x.idx + 1
  have hx : x.idx < N := by omega
  have hrx : douchaRatR x.idx < N := douchaRatR_lt_stage hx
  rw [DouchaRat.dist_eq, douchaR0_idx, douchaP0_eq]
  exact_mod_cast (by
    rw [douchaRatDist_eq_stage hx hrx, douchaRatP_eq_stage hx]
    have h1 : (⟨douchaRatR x.idx, hrx⟩ : Fin N) = (douchaStage N).r ⟨x.idx, hx⟩ :=
      Fin.ext (douchaRatR_eq_stage hx)
    rw [h1]
    exact (douchaStage N).dist_r_le_two_p ⟨x.idx, hx⟩)

/-- Exact one-point rational retraction extension property in `DouchaRat` (non-fixed-point case):
given a finite set `A ⊆ DouchaRat`, a target `a₀ ∈ A` with `douchaR0 a₀ = a₀`, a positive rational
`pv > 0`, and positive rationals `f : A → ℚ` satisfying Katětov inequalities,
`|pv - douchaP0 a| ≤ f a`, `f a₀ ≤ 2 * pv`, and `dist a₀ (douchaR0 a) ≤ f a`, there exists `z` with
`douchaR0 z = a₀`, `douchaP0 z = pv`, and `dist z a = f a` for all `a ∈ A`. -/
lemma douchaRat_exists_nonfixed (A : Finset DouchaRat) (a₀ : A)
    (ha₀_fix : douchaR0 a₀.1 = a₀.1) (pv : ℚ) (hpv : 0 < pv) (f : A → ℚ)
    (hf : IsOnePointMetricExt (fun a : A ↦ (f a : ℝ)))
    (hp : ∀ a : A, |(pv : ℝ) - douchaP0 a.1| ≤ (f a : ℝ))
    (h2p : f a₀ ≤ 2 * pv)
    (hr : ∀ a : A, dist a₀.1 (douchaR0 a.1) ≤ (f a : ℝ)) :
    ∃ z : DouchaRat, douchaR0 z = a₀.1 ∧ douchaP0 z = (pv : ℝ) ∧
      ∀ a : A, dist z a.1 = (f a : ℝ) := by
  classical
  let dists : List (ℕ × ℚ) := A.attach.toList.map fun a ↦ (a.1.idx, f a)
  let t : RetTask := (dists, pv, some a₀.1.idx)
  let N : ℕ := A.sup (fun x : DouchaRat ↦ x.idx) + 1
  obtain ⟨m, hmN, hmt⟩ := exists_retTaskAt_gt t N
  have ha₀m : a₀.1.idx < m := lt_trans
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun x : DouchaRat ↦ x.idx) a₀.2)) hmN
  have hvalid : IsValidRetTask (douchaStage m) t := by
    refine ⟨?_, ?_, ?_, ?_, hpv.le, ?_⟩
    · intro hnil
      have hmem : (a₀.1.idx, f a₀) ∈ dists :=
        List.mem_map.mpr ⟨a₀, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      change dists = [] at hnil
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    · intro x hx
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      have haN : a.1.idx < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun x : DouchaRat ↦ x.idx) a.2)
      have hpos : (0 : ℝ) < (f a : ℝ) := hf.1 a
      exact ⟨lt_trans haN hmN, by exact_mod_cast hpos⟩
    · intro x₁ hx₁ x₂ hx₂ h₁ h₂
      rcases List.mem_map.mp hx₁ with ⟨a₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨a₂, _, rfl⟩
      have hd : ((douchaStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) = dist a₁ a₂ := by
        change _ = dist a₁.1 a₂.1
        rw [DouchaRat.dist_eq, douchaRatDist_eq_stage h₁ h₂]
      have h12 := hf.2 a₁ a₂
      constructor
      · exact_mod_cast (show |(f a₁ : ℝ) - (f a₂ : ℝ)| ≤
            ((douchaStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) by rw [hd]; exact h12.1)
      · exact_mod_cast (show ((douchaStage m).d ⟨a₁.1.idx, h₁⟩ ⟨a₂.1.idx, h₂⟩ : ℝ) ≤
            (f a₁ : ℝ) + (f a₂ : ℝ) by rw [hd]; exact h12.2)
    · intro x hx hxm
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      have hpa : ((douchaStage m).p ⟨a.1.idx, hxm⟩ : ℝ) = douchaP0 a.1 := by
        rw [douchaP0_eq, douchaRatP_eq_stage hxm]
      exact_mod_cast (show |(pv : ℝ) - ((douchaStage m).p ⟨a.1.idx, hxm⟩ : ℝ)| ≤ (f a : ℝ) by
        rw [hpa]; exact hp a)
    · refine ⟨hpv, ha₀m, ?_,
        ⟨f a₀, List.mem_map.mpr ⟨a₀, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, h2p⟩,
        fun x hx hxm ↦ ?_⟩
      · apply Fin.ext
        rw [← douchaRatR_eq_stage ha₀m, ← douchaR0_idx]
        exact congrArg DouchaRat.idx ha₀_fix
      · rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        have hra : douchaRatR a.1.idx < m := douchaRatR_lt_stage hxm
        have hfin : (douchaStage m).r ⟨a.1.idx, hxm⟩ = ⟨douchaRatR a.1.idx, hra⟩ :=
          Fin.ext (douchaRatR_eq_stage hxm).symm
        rw [hfin]
        have hdist_eq : ((douchaStage m).d ⟨a₀.1.idx, ha₀m⟩ ⟨douchaRatR a.1.idx, hra⟩ : ℝ) =
            dist a₀.1 (douchaR0 a.1) := by
          rw [DouchaRat.dist_eq, douchaR0_idx, douchaRatDist_eq_stage ha₀m hra]
        exact_mod_cast (show ((douchaStage m).d ⟨a₀.1.idx, ha₀m⟩ ⟨douchaRatR a.1.idx, hra⟩ : ℝ) ≤
            (f a : ℝ) by rw [hdist_eq]; exact hr a)
  refine ⟨⟨m⟩, ?_, ?_, ?_⟩
  · apply DouchaRat.ext
    rw [douchaR0_idx]
    change douchaRatR m = a₀.1.idx
    rw [douchaRatR_eq_stage (N := m + 1) (Nat.lt_succ_self m)]
    change ((extendFinRatTriple (douchaStage m) (retTaskAt m)).r (Fin.last m)).1 = a₀.1.idx
    rw [hmt]
    simp [extendFinRatTriple, extNewR_of_valid_some (douchaStage m) t hvalid rfl ha₀m]
  · rw [douchaP0_eq]
    change (douchaRatP m : ℝ) = (pv : ℝ)
    rw [douchaRatP_eq_stage (N := m + 1) (Nat.lt_succ_self m)]
    change ((extendFinRatTriple (douchaStage m) (retTaskAt m)).p (Fin.last m) : ℝ) = (pv : ℝ)
    rw [hmt]
    simp [extendFinRatTriple, extNewP_of_valid (douchaStage m) t hvalid, t]
  · intro a
    have haN : a.1.idx < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun x : DouchaRat ↦ x.idx) a.2)
    have ham : a.1.idx < m := lt_trans haN hmN
    rw [DouchaRat.dist_eq]
    change (douchaRatDist m a.1.idx : ℝ) = (f a : ℝ)
    rw [douchaRatDist_eq_stage (N := m + 1) (Nat.lt_succ_self m) (Nat.lt_succ_of_lt ham)]
    change ((extendFinRatTriple (douchaStage m) (retTaskAt m)).d (Fin.last m)
      ⟨a.1.idx, Nat.lt_succ_of_lt ham⟩ : ℝ) = (f a : ℝ)
    have hnot : ¬ (Fin.last m : Fin (m + 1)).1 < m := by simp
    dsimp only [extendFinRatTriple]
    rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true ham), hmt]
    have hmem : (a.1.idx, f a) ∈ t.1 :=
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    exact_mod_cast extDist_eq_of_mem_valid (douchaStage m) t hvalid (a.1.idx, f a) hmem

/-! ### Metric Completion `DouchaSpace` and Identification of `douchaP` -/

/-- Metric completion of `DouchaRat`, carrying the completed $1$-Lipschitz retraction `douchaR` and
distance-to-retract function `douchaP`. -/
abbrev DouchaSpace : Type := UniformSpace.Completion DouchaRat

/-- Canonical isometric embedding of `DouchaRat` into `DouchaSpace`. -/
noncomputable def coeDoucha : DouchaRat → DouchaSpace := UniformSpace.Completion.coe'

lemma isometry_coeDoucha : Isometry coeDoucha := by
  rw [isometry_iff_dist_eq]; intro x y; exact UniformSpace.Completion.dist_eq x y

lemma denseRange_coeDoucha : DenseRange coeDoucha :=
  UniformSpace.Completion.denseRange_coe

instance instNonemptyDouchaSpace : Nonempty DouchaSpace := ⟨coeDoucha ⟨0⟩⟩

instance instSeparableSpaceDouchaSpace : TopologicalSpace.SeparableSpace DouchaSpace :=
  ⟨⟨Set.range coeDoucha, Set.countable_range coeDoucha, denseRange_coeDoucha⟩⟩

/-- Completed $1$-Lipschitz retraction on `DouchaSpace`. -/
noncomputable def douchaR : DouchaSpace → DouchaSpace :=
  UniformSpace.Completion.map douchaR0

/-- Completed distance-to-retract function on `DouchaSpace`. -/
noncomputable def douchaP : DouchaSpace → ℝ :=
  UniformSpace.Completion.extension douchaP0

lemma douchaR_coe (x : DouchaRat) : douchaR (coeDoucha x) = coeDoucha (douchaR0 x) :=
  UniformSpace.Completion.map_coe douchaR0_lipschitz.uniformContinuous x

lemma douchaP_coe (x : DouchaRat) : douchaP (coeDoucha x) = douchaP0 x :=
  UniformSpace.Completion.extension_coe douchaP0_lipschitz.uniformContinuous x

lemma douchaR_lipschitz : LipschitzWith 1 douchaR := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_le
      (((UniformSpace.Completion.continuous_map).comp continuous_fst).dist
        ((UniformSpace.Completion.continuous_map).comp continuous_snd))
      continuous_dist
  · intro a b
    change dist (douchaR (coeDoucha a)) (douchaR (coeDoucha b)) ≤
      dist (coeDoucha a) (coeDoucha b)
    rw [douchaR_coe, douchaR_coe, isometry_coeDoucha.dist_eq, isometry_coeDoucha.dist_eq]
    simpa using douchaR0_lipschitz.dist_le_mul a b

lemma douchaR_idem (x : DouchaSpace) : douchaR (douchaR x) = douchaR x := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq (douchaR_lipschitz.continuous.comp douchaR_lipschitz.continuous)
      douchaR_lipschitz.continuous
  · intro a
    change douchaR (douchaR (coeDoucha a)) = douchaR (coeDoucha a)
    rw [douchaR_coe, douchaR_coe, douchaR0_idem]

lemma douchaP_lipschitz : LipschitzWith 1 douchaP := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_le
      (((UniformSpace.Completion.continuous_extension).comp continuous_fst).dist
        ((UniformSpace.Completion.continuous_extension).comp continuous_snd))
      continuous_dist
  · intro a b
    change dist (douchaP (coeDoucha a)) (douchaP (coeDoucha b)) ≤
      dist (coeDoucha a) (coeDoucha b)
    rw [douchaP_coe, douchaP_coe, isometry_coeDoucha.dist_eq]
    simpa using douchaP0_lipschitz.dist_le_mul a b

/-- Key geometric identity on `DouchaSpace`: `douchaP x = retractDist douchaR x` for all `x`. -/
lemma douchaP_eq_retractDist (x : DouchaSpace) : douchaP x = retractDist douchaR x := by
  have h1 : ∀ y : DouchaSpace, douchaP y ≤ retractDist douchaR y := by
    intro y
    have hne : (Set.range douchaR).Nonempty := ⟨douchaR y, Set.mem_range_self y⟩
    rw [retractDist_def, Metric.le_infDist hne]
    rintro _ ⟨w, rfl⟩
    have hp0 : douchaP (douchaR w) = 0 := by
      refine UniformSpace.Completion.induction_on w ?_ ?_
      · exact isClosed_eq (douchaP_lipschitz.continuous.comp douchaR_lipschitz.continuous)
          continuous_const
      · intro a
        change douchaP (douchaR (coeDoucha a)) = 0
        rw [douchaR_coe, douchaP_coe, douchaP0_zero_iff, douchaR0_idem]
    have hlip := douchaP_lipschitz.dist_le_mul y (douchaR w)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hp0, sub_zero] at hlip
    exact (le_abs_self _).trans hlip
  have h2_rat : ∀ a : DouchaRat, retractDist douchaR (coeDoucha a) ≤ douchaP (coeDoucha a) := by
    intro a
    rw [douchaP_coe]
    by_cases h0 : douchaP0 a = 0
    · rw [h0]
      have hfix : douchaR0 a = a := (douchaP0_zero_iff a).mp h0
      have hmem : coeDoucha a ∈ Set.range douchaR :=
        ⟨coeDoucha a, by rw [douchaR_coe, hfix]⟩
      rw [retractDist_eq_zero_of_mem_range hmem]
    · have hpos : 0 < douchaP0 a := lt_of_le_of_ne (douchaP0_nonneg a) (Ne.symm h0)
      let pq : ℚ := DouchaRat.ratP a
      have hpa_rat : douchaP0 a = (pq : ℝ) := by
        rw [douchaP0_eq]; exact congrArg Rat.cast (DouchaRat.ratP_eq a).symm
      have h2p : dist a (douchaR0 a) ≤ 2 * douchaP0 a := douchaRat_dist_r_le_two_p a
      classical
      let A : Finset DouchaRat := {a, douchaR0 a}
      have hA_inv : ∀ x ∈ A, douchaR0 x ∈ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp hx', douchaR0_idem]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hpq_pos : (0 : ℝ) < (pq : ℝ) := hpa_rat ▸ hpos
      have hf_ext : IsOnePointMetricExt (fun _ : A ↦ (pq : ℝ)) := by
        refine ⟨fun _ ↦ hpq_pos, fun x y ↦ ?_⟩
        refine ⟨by simp [dist_nonneg], ?_⟩
        rcases Finset.mem_insert.mp x.2 with hx1 | hx2 <;>
          rcases Finset.mem_insert.mp y.2 with hy1 | hy2
        · change dist x.1 y.1 ≤ _; rw [hx1, hy1, dist_self]; linarith
        · change dist x.1 y.1 ≤ _
          rw [hx1, Finset.mem_singleton.mp hy2]; linarith
        · change dist x.1 y.1 ≤ _
          rw [Finset.mem_singleton.mp hx2, hy1, dist_comm]; linarith
        · change dist x.1 y.1 ≤ _
          rw [Finset.mem_singleton.mp hx2, Finset.mem_singleton.mp hy2, dist_self]; linarith
      obtain ⟨z, hz_fix, _, hz_dist⟩ := douchaRat_exists_fixed A hA_inv (fun _ ↦ pq)
        ⟨a, Finset.mem_insert_self _ _⟩ hf_ext
        (fun x ↦ by
          rcases Finset.mem_insert.mp x.2 with hx1 | hx2
          · rw [hx1, hpa_rat]
          · rw [Finset.mem_singleton.mp hx2, (douchaP0_zero_iff _).mpr (douchaR0_idem a)]
            exact hpq_pos.le)
        (fun _ ↦ le_rfl)
      have hz_mem : coeDoucha z ∈ Set.range douchaR := ⟨coeDoucha z, by rw [douchaR_coe, hz_fix]⟩
      have hle := Metric.infDist_le_dist_of_mem (x := coeDoucha a) hz_mem
      rw [dist_comm, isometry_coeDoucha.dist_eq,
        hz_dist ⟨a, Finset.mem_insert_self _ _⟩, ← hpa_rat] at hle
      exact hle
  exact le_antisymm (h1 x) (by
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_le (lipschitzWith_one_retractDist douchaR).continuous
        douchaP_lipschitz.continuous
    · exact h2_rat)

/-! ### Approximate Rational One-Point Extension (Fixed-Point Case) -/

/-- Approximate one-point retraction extension in `DouchaRat` (fixed-point case): given a finite
`douchaR`-invariant set `A ⊆ DouchaSpace`, a Katětov function `f : A → ℝ` satisfying
`douchaP a ≤ f a` and `f (douchaR a) ≤ f a` for all `a ∈ A`, and `ε > 0`, there exists
`w ∈ DouchaRat` with `douchaR0 w = w` (`douchaP0 w = 0`) and `|dist (coeDoucha w) a - f a| < ε`. -/
lemma douchaSpace_exists_rat_approx_fixed (A : Finset DouchaSpace)
    (hA_inv : ∀ a ∈ A, douchaR a ∈ A) (f : A → ℝ) (hf : IsOnePointMetricExt f)
    (hp : ∀ a : A, douchaP a.1 ≤ f a)
    (hr : ∀ a : A, f ⟨douchaR a.1, hA_inv a.1 a.2⟩ ≤ f a) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : DouchaRat, douchaR0 w = w ∧ douchaP0 w = 0 ∧
      ∀ a : A, |dist (coeDoucha w) a.1 - f a| < ε := by
  classical
  by_cases hA : A = ∅
  · refine ⟨douchaR0 ⟨0⟩, douchaR0_idem _, (douchaP0_zero_iff _).mpr (douchaR0_idem _),
      fun a ↦ absurd (hA ▸ a.2) (Finset.notMem_empty a.1)⟩
  have hAne : A.attach.Nonempty := by
    rw [Finset.attach_nonempty_iff]; exact Finset.nonempty_iff_ne_empty.mpr hA
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have happrox : ∀ a : A, ∃ u : DouchaRat, dist (coeDoucha u) a.1 < δ := by
    intro a
    obtain ⟨w, hdist, hw_mem⟩ := Metric.dense_iff.mp denseRange_coeDoucha a.1 δ hδ
    rcases hw_mem with ⟨u, rfl⟩
    exact ⟨u, hdist⟩
  choose u hu using happrox
  let B0 : Finset DouchaRat := A.attach.image u
  let B : Finset DouchaRat := B0 ∪ B0.image douchaR0
  have hB_inv : ∀ b ∈ B, douchaR0 b ∈ B := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb0 | hbr
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb0)
    · rcases Finset.mem_image.mp hbr with ⟨x, hx, rfl⟩
      rw [douchaR0_idem]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have hBne : B.Nonempty := (hAne.image u).mono Finset.subset_union_left
  have hBane : B.attach.Nonempty := Finset.attach_nonempty_iff.mpr hBne
  let k : B → ℝ := fun b ↦ A.attach.inf' hAne fun a ↦ f a + dist a.1 (coeDoucha b.1)
  have hk_pos : ∀ b : B, 0 < k b := fun b ↦ by
    rw [Finset.lt_inf'_iff]; intro a _
    linarith [hf.1 a, dist_nonneg (x := a.1) (y := coeDoucha b.1)]
  have hk_lip : ∀ b₁ b₂ : B, |k b₁ - k b₂| ≤ dist b₁ b₂ := by
    have hle : ∀ x y : B, k x - k y ≤ dist x y := fun x y ↦ by
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hAne
        (fun a : A ↦ f a + dist a.1 (coeDoucha y.1))
      have hkx : k x ≤ f a + dist a.1 (coeDoucha x.1) := Finset.inf'_le _ (Finset.mem_attach _ a)
      have htri := dist_triangle a.1 (coeDoucha y.1) (coeDoucha x.1)
      rw [dist_comm (coeDoucha y.1), isometry_coeDoucha.dist_eq] at htri
      change k x - k y ≤ dist x.1 y.1; linarith
    intro b₁ b₂; rw [abs_le]
    exact ⟨by linarith [hle b₂ b₁, dist_comm b₁ b₂], hle b₁ b₂⟩
  have hk_sum : ∀ b₁ b₂ : B, dist b₁ b₂ ≤ k b₁ + k b₂ := fun b₁ b₂ ↦ by
    obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_inf' hAne
      (fun a : A ↦ f a + dist a.1 (coeDoucha b₁.1))
    obtain ⟨a₂, _, ha₂⟩ := Finset.exists_mem_eq_inf' hAne
      (fun a : A ↦ f a + dist a.1 (coeDoucha b₂.1))
    have h12 := (hf.2 a₁ a₂).2
    change dist a₁.1 a₂.1 ≤ f a₁ + f a₂ at h12
    have ht1 := dist_triangle (coeDoucha b₁.1) a₁.1 (coeDoucha b₂.1)
    have ht2 := dist_triangle a₁.1 a₂.1 (coeDoucha b₂.1)
    rw [isometry_coeDoucha.dist_eq, dist_comm (coeDoucha b₁.1) a₁.1] at ht1
    change dist b₁.1 b₂.1 ≤ _; linarith
  have hk_p : ∀ b : B, douchaP0 b.1 ≤ k b := fun b ↦ by
    rw [Finset.le_inf'_iff]; intro a _
    have hlip := douchaP_lipschitz.dist_le_mul (coeDoucha b.1) a.1
    rw [NNReal.coe_one, one_mul, Real.dist_eq, douchaP_coe, dist_comm (coeDoucha b.1) a.1] at hlip
    have hab := abs_le.mp hlip
    linarith [hp a]
  have hk_r : ∀ b : B, k ⟨douchaR0 b.1, hB_inv b.1 b.2⟩ ≤ k b := fun b ↦ by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hAne
      (fun a : A ↦ f a + dist a.1 (coeDoucha b.1))
    let ra : A := ⟨douchaR a.1, hA_inv a.1 a.2⟩
    have hle : k ⟨douchaR0 b.1, hB_inv b.1 b.2⟩ ≤ f ra + dist ra.1 (coeDoucha (douchaR0 b.1)) :=
      Finset.inf'_le (f := fun a' : A ↦ f a' + dist a'.1 (coeDoucha (douchaR0 b.1)))
        (Finset.mem_attach _ ra)
    have hrlip := douchaR_lipschitz.dist_le_mul a.1 (coeDoucha b.1)
    rw [NNReal.coe_one, one_mul, douchaR_coe] at hrlip
    linarith [hr a]
  have hk_approx : ∀ a : A,
      |k ⟨u a, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩ - f a| < δ := by
    intro a
    set b : B := ⟨u a, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩
    rw [abs_lt]; constructor
    · have hlt : f a - δ < k b := by
        rw [Finset.lt_inf'_iff]; intro a' _
        have hdiff := (abs_le.mp (hf.2 a a').1).2
        change f a - f a' ≤ dist a.1 a'.1 at hdiff
        have htri := dist_triangle a.1 (coeDoucha (u a)) a'.1
        rw [dist_comm a.1 (coeDoucha (u a)), dist_comm (coeDoucha (u a)) a'.1] at htri
        linarith [hu a]
      linarith
    · have hle : k b ≤ f a + dist a.1 (coeDoucha (u a)) :=
        Finset.inf'_le (f := fun a' : A ↦ f a' + dist a'.1 (coeDoucha b.1))
          (Finset.mem_attach _ a)
      rw [dist_comm a.1 (coeDoucha (u a))] at hle
      linarith [hu a]
  let M : ℝ := B.attach.sup' hBane k
  have hM_pos : 0 < M := lt_of_lt_of_le (hk_pos hBane.choose) (Finset.le_sup' k hBane.choose_spec)
  have hk_le_M : ∀ b : B, k b ≤ M := fun b ↦ Finset.le_sup' k (Finset.mem_attach _ b)
  let t : ℝ := min (1 / 2) (δ / (4 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have htM_le : t * M ≤ δ / 4 := by
    calc t * M ≤ (δ / (4 * M)) * M :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = δ / 4 := by field_simp
  let γ : ℝ := δ / 4
  have hγ_pos : 0 < γ := by positivity
  let k' : B → ℝ := fun b ↦ (1 - t) * k b + t * M + γ
  let dmin : ℝ :=
    if h2 : ∃ b₁ b₂ : B, b₁ ≠ b₂ then
      (Finset.univ.filter (fun p : B × B ↦ p.1 ≠ p.2)).inf' (by
        rcases h2 with ⟨b₁, b₂, hne⟩
        exact ⟨(b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
        (fun p ↦ dist p.1 p.2)
    else 1
  have hdmin_pos : 0 < dmin := by
    dsimp only [dmin]; split_ifs with h2
    · rw [Finset.lt_inf'_iff]; intro p hp; exact dist_pos.mpr (Finset.mem_filter.mp hp).2
    · norm_num
  have hdmin_le : ∀ b₁ b₂ : B, b₁ ≠ b₂ → dmin ≤ dist b₁ b₂ := fun b₁ b₂ hne ↦ by
    have h2 : ∃ x y : B, x ≠ y := ⟨b₁, b₂, hne⟩
    dsimp only [dmin]; rw [dite_eq_left_of_eq_true (eq_true h2)]
    exact Finset.inf'_le (f := fun p : B × B ↦ dist p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (b₁, b₂), hne⟩)
  let ρ : ℝ := min (t * dmin / 2) γ
  have hρ_pos : 0 < ρ := lt_min (by positivity) hγ_pos
  have hq_ex : ∀ b : B, ∃ q : ℚ,
      (if douchaR0 b.1 = b.1 then k' b < (q : ℝ) ∧ (q : ℝ) < k' b + ρ / 2
       else k' b + ρ / 2 < (q : ℝ) ∧ (q : ℝ) < k' b + ρ) := fun b ↦ by
    split_ifs <;> exact exists_rat_btwn (by linarith)
  choose q hq using hq_ex
  have hq_lo : ∀ b : B, k' b < (q b : ℝ) := fun b ↦ by
    have h := hq b; split_ifs at h <;> linarith
  have hq_hi : ∀ b : B, (q b : ℝ) < k' b + ρ := fun b ↦ by
    have h := hq b; split_ifs at h <;> linarith
  have hq_r : ∀ b : B, q ⟨douchaR0 b.1, hB_inv b.1 b.2⟩ ≤ q b := fun b ↦ by
    by_cases hfix : douchaR0 b.1 = b.1
    · have hsub : (⟨douchaR0 b.1, hB_inv b.1 b.2⟩ : B) = b := Subtype.ext hfix
      rw [hsub]
    · have h1 := hq ⟨douchaR0 b.1, hB_inv b.1 b.2⟩
      simp only [douchaR0_idem, ↓reduceIte] at h1
      have h2 := hq b
      simp only [hfix, ↓reduceIte] at h2
      have hk'_le : k' ⟨douchaR0 b.1, hB_inv b.1 b.2⟩ ≤ k' b := by
        dsimp only [k']
        have hkr := hk_r b
        nlinarith [ht_le_half]
      exact_mod_cast (show (q ⟨douchaR0 b.1, hB_inv b.1 b.2⟩ : ℝ) ≤ (q b : ℝ) by linarith)
  have hq_ext : IsOnePointMetricExt (fun b : B ↦ (q b : ℝ)) := by
    refine ⟨fun b ↦ ?_, fun b₁ b₂ ↦ ?_⟩
    · have hk'_pos : 0 < k' b := by
        dsimp only [k']; nlinarith [hk_pos b, ht_pos, ht_le_half, hM_pos, hγ_pos]
      linarith [hq_lo b]
    · constructor
      · by_cases hEq : b₁ = b₂
        · subst hEq; simp [dist_self]
        · have hlip : |k' b₁ - k' b₂| ≤ (1 - t) * dist b₁ b₂ := by
            have heq : k' b₁ - k' b₂ = (1 - t) * (k b₁ - k b₂) := by dsimp only [k']; ring
            rw [heq, abs_mul, abs_of_pos (by linarith)]
            exact mul_le_mul_of_nonneg_left (hk_lip b₁ b₂) (by linarith)
          have h1 : |(q b₁ : ℝ) - (q b₂ : ℝ)| ≤ |k' b₁ - k' b₂| + ρ := by
            rw [abs_le]
            have hkb := le_abs_self (k' b₁ - k' b₂)
            have hkb' := neg_le_abs (k' b₁ - k' b₂)
            constructor <;> linarith [hq_lo b₁, hq_hi b₁, hq_lo b₂, hq_hi b₂]
          have htd := mul_le_mul_of_nonneg_left (hdmin_le b₁ b₂ hEq) ht_pos.le
          have hρ_le : ρ ≤ t * dmin / 2 := min_le_left _ _
          have hmul : (1 - t) * dist b₁ b₂ = dist b₁ b₂ - t * dist b₁ b₂ := by ring
          linarith
      · have hdist_le_2M : dist b₁ b₂ ≤ 2 * M := by
          linarith [hk_sum b₁ b₂, hk_le_M b₁, hk_le_M b₂]
        have hsum_k' : dist b₁ b₂ ≤ k' b₁ + k' b₂ := by
          have h1 := mul_le_mul_of_nonneg_left (hk_sum b₁ b₂) (show 0 ≤ 1 - t by linarith)
          have h2 : t * dist b₁ b₂ ≤ 2 * (t * M) := by nlinarith [ht_pos]
          dsimp only [k']; linarith
        linarith [hq_lo b₁, hq_lo b₂]
  have hq_p : ∀ b : B, douchaP0 b.1 ≤ (q b : ℝ) := fun b ↦ by
    have hk_le_k' : k b ≤ k' b := by
      dsimp only [k']; nlinarith [hk_le_M b, ht_pos, hγ_pos]
    linarith [hk_p b, hq_lo b]
  obtain ⟨w, hw_fix, hw_p, hw_dist⟩ :=
    douchaRat_exists_fixed B hB_inv q hBne hq_ext hq_p hq_r
  refine ⟨w, hw_fix, hw_p, fun a ↦ ?_⟩
  set b : B := ⟨u a, Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩
  have hwb : dist (coeDoucha w) (coeDoucha (u a)) = (q b : ℝ) := by
    rw [isometry_coeDoucha.dist_eq]; exact hw_dist b
  have hk'_close : |k' b - k b| ≤ δ / 2 := by
    have hdiff : k' b - k b = t * (M - k b) + γ := by dsimp only [k']; ring
    rw [hdiff, abs_of_nonneg (by nlinarith [hk_le_M b, ht_pos, hγ_pos])]
    have hle : t * (M - k b) ≤ t * M := by nlinarith [hk_pos b, ht_pos]
    have hγ_eq : γ = δ / 4 := rfl
    linarith [htM_le]
  have hρ_le_γ : ρ ≤ γ := min_le_right _ _
  have htri1 := dist_triangle (coeDoucha w) (coeDoucha (u a)) a.1
  have htri2 := dist_triangle (coeDoucha w) a.1 (coeDoucha (u a))
  rw [dist_comm a.1 (coeDoucha (u a))] at htri2
  have hka := abs_lt.mp (hk_approx a)
  have hk'a := abs_le.mp hk'_close
  have hδ_eq : δ = ε / 4 := rfl
  have hγ_eq : γ = δ / 4 := rfl
  rw [abs_lt]
  constructor <;> linarith [hu a, hq_lo b, hq_hi b]

end Papers.arxiv_2604_05813
