module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\\mathsf{V}(S_7),\\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07116.WordIsoterms
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card

/-!
# The Six-Letter Isoterm Criterion for Test Words $\\mathbf{w}_n$

Formalizes Proposition 3.5 (`GRY.tex:571-617`) of Zidong Gao, Miaomiao Ren,
and Mengya Yue (`arXiv:2601.07116`): if $S$ is a unital ai-semiring with $M_2 \\in \\mathsf{V}(S)$
and $xyxztz$ is an isoterm for $S$, then every test word $\\mathbf{w}_n$ ($n : \\mathbb{N}+$) is an
isoterm for $S$.

## Main declarations

- `xyxztzWord`, `isIsoterm_wWord_of_xyxztz`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 3 (Proposition 3.5,
  `GRY.tex:571-617`).
-/

public section

namespace Papers.arxiv_2601_07116

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

private lemma xVar_eq (i : ℕ) : xVar i = 2 * i := rfl
private lemma yVar_eq (i : ℕ) : yVar i = 2 * i + 1 := rfl

/-! ### The Word `xyxztz` and Proposition 3.5 -/

section TestWordCriterion

/-- The six-letter word `xyxztz` (`[0, 1, 0, 2, 3, 2]` over `Fin 4`). -/
def xyxztzWord : FreeSemigroup (Fin 4) :=
  FreeSemigroup.ofList [0, 1, 0, 2, 3, 2] (by decide)

theorem xyxztzWord_def : xyxztzWord = FreeSemigroup.ofList [0, 1, 0, 2, 3, 2] (by decide) := by
  unfold xyxztzWord; rfl

@[simp] theorem toList_xyxztzWord : xyxztzWord.toList = [0, 1, 0, 2, 3, 2] := by
  unfold xyxztzWord; rfl

private lemma isIsoterm_pair_of_xyxztz {S α : Type*} [AddIdempSemiring S] [DecidableEq α]
    (hxyxztz : IsIsoterm S xyxztzWord) {a b : α} (hab : a ≠ b) :
    IsIsoterm S (FreeSemigroup.of a * FreeSemigroup.of b) := by
  let w01 : FreeSemigroup (Fin 4) := FreeSemigroup.of 0 * FreeSemigroup.of 1
  have hsub : w01.IsSubword xyxztzWord :=
    (FreeSemigroup.isSubword_iff _ _).mpr ⟨[], [0, 2, 3, 2], rfl⟩
  let f : Fin 4 → α := ![a, b, a, b]
  have hinj : Set.InjOn f (w01.vars : Set (Fin 4)) := by
    intro i hi j hj hij
    have hw : w01.vars = {0, 1} := by decide
    rw [hw] at hi hj
    fin_cases i <;> fin_cases j <;> simp_all [f, hab.symm]
  have hmap : w01.map f = FreeSemigroup.of a * FreeSemigroup.of b :=
    FreeSemigroup.toList_injective (by simp [w01, f])
  rw [← hmap]; exact (hxyxztz.of_isSubword hsub).map_of_injOn hinj

private lemma isIsoterm_aba_of_xyxztz {S α : Type*} [AddIdempSemiring S] [DecidableEq α]
    (hxyxztz : IsIsoterm S xyxztzWord) {a b : α} (hab : a ≠ b) :
    IsIsoterm S (FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of a) := by
  let w010 : FreeSemigroup (Fin 4) := FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 0
  have hsub : w010.IsSubword xyxztzWord :=
    (FreeSemigroup.isSubword_iff _ _).mpr ⟨[], [2, 3, 2], rfl⟩
  let f : Fin 4 → α := ![a, b, a, b]
  have hinj : Set.InjOn f (w010.vars : Set (Fin 4)) := by
    intro i hi j hj hij
    have hw : w010.vars = {0, 1} := by decide
    rw [hw] at hi hj
    fin_cases i <;> fin_cases j <;> simp_all [f, hab.symm]
  have hmap : w010.map f = FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of a :=
    FreeSemigroup.toList_injective (by simp [w010, f])
  rw [← hmap]; exact (hxyxztz.of_isSubword hsub).map_of_injOn hinj

private lemma isIsoterm_six_of_xyxztz {S α : Type*} [AddIdempSemiring S] [DecidableEq α]
    (hxyxztz : IsIsoterm S xyxztzWord) {x y z t : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t) :
    IsIsoterm S (FreeSemigroup.ofList [x, y, x, z, t, z] (List.cons_ne_nil _ _)) := by
  let f : Fin 4 → α := ![x, y, z, t]
  have hinj : Set.InjOn f (xyxztzWord.vars : Set (Fin 4)) := by
    intro i hi j hj hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hxy.symm, hxz.symm, hxt.symm, hyz.symm, hyt.symm, hzt.symm]
  have hmap : xyxztzWord.map f = FreeSemigroup.ofList [x, y, x, z, t, z] (List.cons_ne_nil _ _) :=
    FreeSemigroup.toList_injective (by simp [f, toList_map_eq])
  rw [← hmap]; exact hxyxztz.map_of_injOn hinj

private def wBlockList (n : ℕ+) (r : ℕ) : List ℕ :=
  if r = 0 then [yVar 0, xVar 1, xVar 2, yVar 0]
  else if r ≤ n.1 then [yVar r, xVar (r + 2), yVar r]
  else [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)]

private def wBlockIdx (n : ℕ+) (a : ℕ) : ℕ :=
  if a % 2 = 0 then
    if a ≤ xVar 2 then 0
    else if a ≤ xVar (n.1 + 2) then a / 2 - 2
    else n.1 + 1
  else a / 2

private lemma wBlockIdx_xVar (n : ℕ+) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n.1 + 4) :
    wBlockIdx n (xVar i) =
      if i ≤ 2 then 0 else if i ≤ n.1 + 2 then i - 2 else n.1 + 1 := by
  simp only [wBlockIdx, xVar_eq, Nat.mul_mod_right, ite_true]
  by_cases hi2 : i ≤ 2
  · have : 2 * i ≤ 2 * 2 := by omega
    simp [hi2, this]
  · have h1 : ¬ (2 * i ≤ 2 * 2) := by omega
    by_cases hin2 : i ≤ n.1 + 2
    · have h2 : 2 * i ≤ 2 * (n.1 + 2) := by omega
      have hdiv : 2 * i / 2 = i := Nat.mul_div_right i (by omega)
      simp [hi2, hin2, h1, h2, hdiv]
    · have h2 : ¬ (2 * i ≤ 2 * (n.1 + 2)) := by omega
      simp [hi2, hin2, h1, h2]

private lemma wBlockIdx_yVar (n : ℕ+) (k : ℕ) : wBlockIdx n (yVar k) = k := by
  simp only [wBlockIdx, yVar_eq]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp; omega

private lemma wWordList_eq_flatMap (n : ℕ+) :
    wWordList n = (List.range (n.1 + 2)).flatMap (wBlockList n) := by
  have hmid : ∀ m : ℕ, m ≤ n.1 →
      midBlocksList m = (List.range m).flatMap (fun i ↦ wBlockList n (i + 1)) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [midBlocksList_succ, ih (by omega), List.range_succ, List.flatMap_append,
        List.flatMap_singleton, midBlockList_def, wBlockList]
      simp [hm]
  have hr1 : List.range (n.1 + 2) = 0 :: (List.range n.1).map (· + 1) ++ [n.1 + 1] := by
    rw [List.range_succ, List.range_succ_eq_map]
  simp only [wWordList_def, hmid n.1 le_rfl, hr1, List.flatMap_cons, List.flatMap_append,
    List.flatMap_map]
  simp [wBlockList]

private lemma mem_wBlockList_iff {n : ℕ+} {r : ℕ} (_hr : r < n.1 + 2) (a : ℕ) :
    a ∈ wBlockList n r ↔
      (if r = 0 then a ∈ ({yVar 0, xVar 1, xVar 2} : Set ℕ)
       else if r ≤ n.1 then a ∈ ({yVar r, xVar (r + 2)} : Set ℕ)
       else a ∈ ({yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4)} : Set ℕ)) := by
  unfold wBlockList; split_ifs <;> simp [or_left_comm, or_comm, or_assoc]

private lemma wBlockIdx_eq_of_mem_wBlockList {n : ℕ+} {r : ℕ} (hr : r < n.1 + 2)
    {a : ℕ} (ha : a ∈ wBlockList n r) : wBlockIdx n a = r := by
  rw [mem_wBlockList_iff hr] at ha
  split_ifs at ha with hr0 hrn <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  · rcases ha with rfl | rfl | rfl
    · rw [wBlockIdx_yVar]; omega
    · simp [wBlockIdx_xVar]; omega
    · simp [wBlockIdx_xVar]; omega
  · rcases ha with rfl | rfl
    · exact wBlockIdx_yVar n r
    · rw [wBlockIdx_xVar n (by omega) (by omega)]; split_ifs <;> omega
  · have hreq : r = n.1 + 1 := by omega
    subst hreq
    rcases ha with rfl | rfl | rfl
    · exact wBlockIdx_yVar n (n.1 + 1)
    · rw [wBlockIdx_xVar n (by omega) (by omega)]; split_ifs <;> omega
    · rw [wBlockIdx_xVar n (by omega) le_rfl]; split_ifs <;> omega

private lemma mem_wWord_vars_iff (n : ℕ+) (a : ℕ) :
    a ∈ (wWord n).vars ↔
      (∃ i, 1 ≤ i ∧ i ≤ n.1 + 4 ∧ a = xVar i) ∨
      (∃ k, k ≤ n.1 + 1 ∧ a = yVar k) := by
  rw [FreeSemigroup.mem_vars, toList_wWord, wWordList_eq_flatMap, List.mem_flatMap]
  simp only [List.mem_range]
  constructor
  · rintro ⟨r, hr, ha⟩
    rw [mem_wBlockList_iff hr] at ha
    split_ifs at ha with hr0 hrn <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    · rcases ha with rfl | rfl | rfl
      · exact Or.inr ⟨0, by omega, rfl⟩
      · exact Or.inl ⟨1, by omega, by omega, rfl⟩
      · exact Or.inl ⟨2, by omega, by omega, rfl⟩
    · rcases ha with rfl | rfl
      · exact Or.inr ⟨r, by omega, rfl⟩
      · exact Or.inl ⟨r + 2, by omega, by omega, rfl⟩
    · rcases ha with rfl | rfl | rfl
      · exact Or.inr ⟨n.1 + 1, le_rfl, rfl⟩
      · exact Or.inl ⟨n.1 + 3, by omega, by omega, rfl⟩
      · exact Or.inl ⟨n.1 + 4, by omega, le_rfl, rfl⟩
  · rintro (⟨i, hi1, hin, rfl⟩ | ⟨k, hkn, rfl⟩)
    · by_cases hi2 : i ≤ 2
      · refine ⟨0, by omega, ?_⟩
        rw [mem_wBlockList_iff (by omega)]; simp; omega
      · by_cases hin2 : i ≤ n.1 + 2
        · refine ⟨i - 2, by omega, ?_⟩
          rw [mem_wBlockList_iff (by omega)]
          have h1 : i - 2 ≠ 0 := by omega
          have h2 : i - 2 ≤ n.1 := by omega
          have h3 : i - 2 + 2 = i := by omega
          simp [h1, h2, h3]
        · refine ⟨n.1 + 1, by omega, ?_⟩
          rw [mem_wBlockList_iff (by omega)]
          have h1 : n.1 + 1 ≠ 0 := by omega
          have h2 : ¬ (n.1 + 1 ≤ n.1) := by omega
          simp only [h1, h2, ite_false, Set.mem_insert_iff, Set.mem_singleton_iff, xVar_inj,
            xVar_ne_yVar]
          omega
    · refine ⟨k, by omega, ?_⟩
      rw [mem_wBlockList_iff (by omega)]
      split_ifs with hk0 hkn'
      · simp [hk0]
      · simp
      · simp [show k = n.1 + 1 by omega]

private lemma mem_wBlockList_of_wBlockIdx {n : ℕ+} {r : ℕ} (hr : r < n.1 + 2)
    {a : ℕ} (ha : a ∈ (wWord n).vars) (hba : wBlockIdx n a = r) :
    a ∈ wBlockList n r := by
  rw [mem_wBlockList_iff hr]
  rcases (mem_wWord_vars_iff n a).mp ha with ⟨i, hi1, hin, rfl⟩ | ⟨k, hkn, rfl⟩
  · rw [wBlockIdx_xVar n hi1 hin] at hba
    split_ifs at hba with hi2 hin2
    · subst hba; simp; omega
    · subst hba
      have h1 : i - 2 ≠ 0 := by omega
      have h2 : i - 2 ≤ n.1 := by omega
      have h3 : i - 2 + 2 = i := by omega
      simp [h1, h2, h3]
    · subst hba
      have h2 : ¬ (n.1 + 1 ≤ n.1) := by omega
      simp [h2]; omega
  · rw [wBlockIdx_yVar] at hba; subst hba
    split_ifs with hk0 hkn'
    · simp [hk0]
    · simp
    · simp [show k = n.1 + 1 by omega]

private lemma wBlockIdx_lt (n : ℕ+) {a : ℕ} (ha : a ∈ (wWord n).vars) :
    wBlockIdx n a < n.1 + 2 := by
  rw [FreeSemigroup.mem_vars, toList_wWord, wWordList_eq_flatMap, List.mem_flatMap] at ha
  rcases ha with ⟨r, hr, ha⟩
  rw [wBlockIdx_eq_of_mem_wBlockList (List.mem_range.mp hr) ha]
  exact List.mem_range.mp hr

private lemma flatMap_two_singletons {α : Type*} (x y : α) (M a b : ℕ)
    (ha : a < M) (hb : b < M) (hab : a ≤ b) :
    ((List.range M).map
      (fun r ↦ (if r = a then [x] else []) ++ (if r = b then [y] else []))).flatten =
      [x, y] := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    by_cases hbM : b = M
    · have hsingle : ∀ (K c : ℕ), c < K →
          ((List.range K).map (fun r ↦ if r = c then [x] else [])).flatten = [x] := by
        intro K; induction K with
        | zero => intro _ hc; omega
        | succ K ihK =>
          intro c hc
          rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton]
          by_cases hcK : c = K
          · subst hcK
            have hemp : ((List.range c).map (fun r ↦ if r = c then [x] else [])).flatten = [] := by
              rw [List.flatten_eq_nil_iff]; intro l hl
              rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
              rw [List.mem_range] at hr; simp [show r ≠ c by omega]
            rw [hemp]; simp
          · simp only [Ne.symm hcK, ite_false, List.append_nil]; exact ihK c (by omega)
      by_cases haM : a = M
      · subst haM
        have hemp : ((List.range a).map (fun r ↦
            (if r = a then [x] else []) ++ (if r = b then [y] else []))).flatten = [] := by
          rw [List.flatten_eq_nil_iff]; intro l hl
          rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
          rw [List.mem_range] at hr; simp [show r ≠ a by omega, show r ≠ b by omega]
        rw [hemp, ← hbM]; simp
      · have h1 : ((List.range M).map (fun r ↦
            (if r = a then [x] else []) ++ (if r = b then [y] else []))).flatten =
            ((List.range M).map (fun r ↦ if r = a then [x] else [])).flatten := by
          congr 1; refine List.map_congr_left fun r hr ↦ ?_
          rw [List.mem_range] at hr; simp [show r ≠ b by omega]
        rw [h1, hsingle M a (by omega)]
        simp [hbM, show M ≠ a by omega]
    · simp only [show M ≠ a by omega, show M ≠ b by omega, ite_false, List.append_nil]
      exact ih (by omega) (by omega)

private lemma wWordList_filter_pair_xVar (n : ℕ+) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n.1 + 4) :
    (wWordList n).filter (fun a ↦ decide (a ∈ ({xVar i, xVar j} : Set ℕ))) = [xVar i, xVar j] := by
  have hbi_eq : wBlockIdx n (xVar i) =
      if i ≤ 2 then 0 else if i ≤ n.1 + 2 then i - 2 else n.1 + 1 :=
    wBlockIdx_xVar n hi (by omega)
  have hbj_eq : wBlockIdx n (xVar j) =
      if j ≤ 2 then 0 else if j ≤ n.1 + 2 then j - 2 else n.1 + 1 :=
    wBlockIdx_xVar n (by omega) hj
  have hfy : ∀ k : ℕ,
      ([yVar k].filter (fun a ↦ decide (a ∈ ({xVar i, xVar j} : Set ℕ)))) = [] := fun k ↦ by
    simp [yVar_ne_xVar]
  have hfx : ∀ m : ℕ,
      ([xVar m].filter (fun a ↦ decide (a ∈ ({xVar i, xVar j} : Set ℕ)))) =
        (if m = i then [xVar i] else []) ++ (if m = j then [xVar j] else []) := by
    intro m
    by_cases hmi : m = i <;> by_cases hmj : m = j <;>
      simp [hmi, hmj, show i ≠ j by omega, show j ≠ i by omega]
  rw [wWordList_eq_flatMap, List.filter_flatMap]
  have hblocks : (List.range (n.1 + 2)).map (fun r ↦ (wBlockList n r).filter
      (fun a ↦ decide (a ∈ ({xVar i, xVar j} : Set ℕ)))) =
      (List.range (n.1 + 2)).map (fun r ↦
        (if r = wBlockIdx n (xVar i) then [xVar i] else []) ++
        (if r = wBlockIdx n (xVar j) then [xVar j] else [])) := by
    refine List.map_congr_left fun r hr ↦ ?_
    rw [List.mem_range] at hr
    rw [hbi_eq, hbj_eq]
    unfold wBlockList
    by_cases hr0 : r = 0
    · have h4 : [yVar 0, xVar 1, xVar 2, yVar 0] =
          [yVar 0] ++ [xVar 1] ++ [xVar 2] ++ [yVar 0] := rfl
      simp only [hr0, ite_true, h4, List.filter_append, hfy, hfx]
      by_cases hi2 : i ≤ 2 <;> by_cases hj2 : j ≤ 2
      · have : i = 1 := by omega
        have : j = 2 := by omega
        subst ‹i = 1›; subst ‹j = 2›; simp
      · have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl <;> (simp [hj2]; split_ifs <;> simp <;> omega)
      · omega
      · simp [hi2, hj2]; split_ifs <;> simp <;> omega
    · by_cases hrn : r ≤ n.1
      · have h3 : [yVar r, xVar (r + 2), yVar r] = [yVar r] ++ [xVar (r + 2)] ++ [yVar r] := rfl
        simp only [hr0, hrn, ite_false, ite_true, h3, List.filter_append, hfy, hfx,
          List.nil_append, List.append_nil]
        have hbi_r : (r = if i ≤ 2 then 0 else if i ≤ n.1 + 2 then i - 2 else n.1 + 1) ↔
            i = r + 2 := by
          by_cases hi2 : i ≤ 2 <;> by_cases hin2 : i ≤ n.1 + 2 <;> simp [hi2, hin2] <;> omega
        have hbj_r : (r = if j ≤ 2 then 0 else if j ≤ n.1 + 2 then j - 2 else n.1 + 1) ↔
            j = r + 2 := by
          by_cases hj2 : j ≤ 2 <;> by_cases hjn2 : j ≤ n.1 + 2 <;> simp [hj2, hjn2] <;> omega
        simp only [hbi_r, hbj_r, eq_comm]
      · have hr_eq : r = n.1 + 1 := by omega
        subst hr_eq
        have h4 : [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)] =
            [yVar (n.1 + 1)] ++ [xVar (n.1 + 3)] ++ [xVar (n.1 + 4)] ++ [yVar (n.1 + 1)] := rfl
        simp only [hr0, hrn, ite_false, h4, List.filter_append, hfy, hfx,
          List.nil_append, List.append_nil]
        have hbi_last :
            (n.1 + 1 = if i ≤ 2 then 0 else if i ≤ n.1 + 2 then i - 2 else n.1 + 1) ↔
              i = n.1 + 3 ∨ i = n.1 + 4 := by
          by_cases hi2 : i ≤ 2 <;> by_cases hin2 : i ≤ n.1 + 2 <;> simp [hi2, hin2] <;> omega
        have hbj_last :
            (n.1 + 1 = if j ≤ 2 then 0 else if j ≤ n.1 + 2 then j - 2 else n.1 + 1) ↔
              j = n.1 + 3 ∨ j = n.1 + 4 := by
          by_cases hj2 : j ≤ 2 <;> by_cases hjn2 : j ≤ n.1 + 2 <;> simp [hj2, hjn2] <;> omega
        simp only [hbi_last, hbj_last]
        by_cases hi_or : i = n.1 + 3 ∨ i = n.1 + 4 <;>
          by_cases hj_or : j = n.1 + 3 ∨ j = n.1 + 4
        · have : i = n.1 + 3 := by omega
          have : j = n.1 + 4 := by omega
          subst ‹i = n.1 + 3›; subst ‹j = n.1 + 4›; simp
        · push Not at hj_or
          rcases hi_or with rfl | rfl <;> simp [hj_or, Ne.symm]
        · push Not at hi_or
          rcases hj_or with rfl | rfl <;> simp [hi_or, Ne.symm]
        · push Not at hi_or hj_or
          simp [hi_or, hj_or, Ne.symm]
  have hbi : wBlockIdx n (xVar i) < n.1 + 2 := by rw [hbi_eq]; split_ifs <;> omega
  have hbj : wBlockIdx n (xVar j) < n.1 + 2 := by rw [hbj_eq]; split_ifs <;> omega
  have hble : wBlockIdx n (xVar i) ≤ wBlockIdx n (xVar j) := by
    rw [hbi_eq, hbj_eq]; split_ifs <;> omega
  exact (congrArg List.flatten hblocks).trans
    (flatMap_two_singletons (xVar i) (xVar j) (n.1 + 2) _ _ hbi hbj hble)

private lemma wWordList_filter_four (n : ℕ+) (k : ℕ) (hk : k ≤ n.1) (i j : ℕ)
    (hi : if k = 0 then i = 1 ∨ i = 2 else i = k + 2)
    (hj : if k = n.1 then j = n.1 + 3 ∨ j = n.1 + 4 else j = k + 3) :
    (wWordList n).filter (fun a ↦ decide (a ∈ ({yVar k, yVar (k + 1), xVar i, xVar j} : Set ℕ))) =
      [yVar k, xVar i, yVar k, yVar (k + 1), xVar j, yVar (k + 1)] := by
  let L : Set ℕ := {yVar k, yVar (k + 1), xVar i, xVar j}
  have hi_b : (k = 0 ∧ (i = 1 ∨ i = 2)) ∨ (1 ≤ k ∧ i = k + 2) := by
    by_cases hk0 : k = 0
    · simp only [hk0, ite_true] at hi; exact Or.inl ⟨hk0, hi⟩
    · simp only [hk0, ite_false] at hi; exact Or.inr ⟨by omega, hi⟩
  have hj_b : (k = n.1 ∧ (j = n.1 + 3 ∨ j = n.1 + 4)) ∨ (k < n.1 ∧ j = k + 3) := by
    by_cases hkn : k = n.1
    · simp only [hkn, ite_true] at hj; exact Or.inl ⟨hkn, hj⟩
    · simp only [hkn, ite_false] at hj; exact Or.inr ⟨by omega, hj⟩
  rw [wWordList_eq_flatMap, List.filter_flatMap]
  have hblocks : (List.range (n.1 + 2)).map (fun r ↦ (wBlockList n r).filter
      (fun a ↦ decide (a ∈ L))) =
      (List.range (n.1 + 2)).map (fun r ↦
        (if r = k then [yVar k, xVar i, yVar k] else []) ++
        (if r = k + 1 then [yVar (k + 1), xVar j, yVar (k + 1)] else [])) := by
    refine List.map_congr_left fun r _ ↦ ?_
    unfold wBlockList
    split_ifs <;>
      (simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, L, Set.mem_insert_iff,
        Set.mem_singleton_iff, xVar_inj, yVar_inj, xVar_ne_yVar, yVar_ne_xVar]
       split_ifs <;> simp_all <;> omega)
  have hflat : ∀ (M : ℕ), k + 1 < M →
      ((List.range M).map (fun r ↦
        (if r = k then [yVar k, xVar i, yVar k] else []) ++
        (if r = k + 1 then [yVar (k + 1), xVar j, yVar (k + 1)] else []))).flatten =
        [yVar k, xVar i, yVar k, yVar (k + 1), xVar j, yVar (k + 1)] := by
    intro M; induction M with
    | zero => intro h; omega
    | succ M ih =>
      intro hM
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
      by_cases hk1M : k + 1 = M
      · subst hk1M
        have hprev : ((List.range (k + 1)).map (fun r ↦
            (if r = k then [yVar k, xVar i, yVar k] else []) ++
            (if r = k + 1 then [yVar (k + 1), xVar j, yVar (k + 1)] else []))).flatten =
            [yVar k, xVar i, yVar k] := by
          rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton]
          have hemp : ((List.range k).map (fun r ↦
              (if r = k then [yVar k, xVar i, yVar k] else []) ++
              (if r = k + 1 then [yVar (k + 1), xVar j, yVar (k + 1)] else []))).flatten = [] := by
            rw [List.flatten_eq_nil_iff]; intro l hl
            rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
            rw [List.mem_range] at hr; simp [show r ≠ k by omega, show r ≠ k + 1 by omega]
          rw [hemp]; simp
        rw [hprev]; simp
      · simp [show M ≠ k by omega, show M ≠ k + 1 by omega, ih (by omega)]
  exact (congrArg List.flatten hblocks).trans (hflat (n.1 + 2) (by omega))

private lemma filter_eq_flatMap_blocks (M : ℕ) (f : ℕ → ℕ) (l : List ℕ)
    (hlt : ∀ a ∈ l, f a < M) (hord : List.Pairwise (fun a b ↦ f a ≤ f b) l) :
    l = (List.range M).flatMap (fun r ↦ l.filter (fun a ↦ decide (f a = r))) := by
  induction M generalizing f l with
  | zero =>
    cases l with
    | nil => rfl
    | cons a _ => exact absurd (hlt a (by simp)) (by omega)
  | succ M ih =>
    have hsplit : ∀ xs : List ℕ, List.Pairwise (fun a b ↦ f a ≤ f b) xs →
        xs = xs.filter (fun a ↦ decide (f a = 0)) ++ xs.filter (fun a ↦ decide (0 < f a)) := by
      intro xs hp; induction xs with
      | nil => rfl
      | cons x t iht =>
        rw [List.pairwise_cons] at hp; rw [List.filter_cons, List.filter_cons]
        by_cases hx0 : f x = 0
        · simp only [hx0, decide_true, ite_true, List.cons_append]
          exact congrArg (x :: ·) (iht hp.2)
        · have hxpos : 0 < f x := by omega
          have hnil : t.filter (fun a ↦ decide (f a = 0)) = [] := by
            rw [List.filter_eq_nil_iff]; intro y hy; have := hp.1 y hy; simp; omega
          have hself : t.filter (fun a ↦ decide (0 < f a)) = t :=
            List.filter_eq_self.mpr fun y hy ↦ by have := hp.1 y hy; simp; omega
          simp [hx0, hxpos, hnil, hself]
    rw [hsplit l hord, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    conv_rhs => rw [← hsplit l hord]
    refine congrArg (l.filter (fun a ↦ decide (f a = 0)) ++ ·) ?_
    let l' := l.filter (fun a ↦ decide (0 < f a))
    have hlt' : ∀ a ∈ l', f a - 1 < M := fun a ha ↦ by
      rw [List.mem_filter] at ha; have := hlt a ha.1; have : 0 < f a := of_decide_eq_true ha.2
      omega
    change l' = _
    rw [ih (fun a ↦ f a - 1) l' hlt' ((hord.filter _).imp fun h ↦ by omega)]
    refine List.flatMap_congr fun r _ ↦ ?_
    simp only [l', List.filter_filter]
    refine List.filter_congr fun a _ ↦ ?_
    by_cases h0 : 0 < f a <;> by_cases hr : f a - 1 = r <;> simp [h0, hr] <;> omega

private lemma not_subseq_pair_append_of_disjoint {l₁ l₂ : List ℕ} {a b : ℕ}
    (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) (ha : a ∈ l₂) (hb : b ∈ l₁) :
    ¬ List.Sublist [a, b] (l₁ ++ l₂) := by
  have ha_not : a ∉ l₁ := fun hal1 ↦ hdisj a hal1 a ha rfl
  have hb_not : b ∉ l₂ := fun hbl2 ↦ hdisj b hb b hbl2 rfl
  clear hdisj ha hb
  induction l₁ with
  | nil =>
    intro hsub
    exact hb_not (hsub.subset (by simp : b ∈ [a, b]))
  | cons x t ih =>
    rw [List.cons_append]
    intro hsub
    cases hsub with
    | cons _ h => exact ih (fun h1 ↦ ha_not (by simp [h1])) h
    | cons_cons _ h => exact ha_not (by simp)

private lemma filter_filter_of_bool_imp (l : List ℕ) (p q : ℕ → Bool)
    (hpq : ∀ a, p a = true → q a = true) :
    (l.filter q).filter p = l.filter p := by
  rw [List.filter_filter]; refine List.filter_congr fun a _ ↦ ?_
  cases hpa : p a
  · simp only [Bool.false_and]
  · simp only [hpq a hpa, Bool.true_and]

private lemma filter_three_from_two_pairs {l : List ℕ} {y x₁ x₂ : ℕ}
    (hy1 : y ≠ x₁) (hy2 : y ≠ x₂) (h12 : x₁ ≠ x₂)
    (hf1 : l.filter (fun a ↦ decide (a ∈ ({y, x₁} : Set ℕ))) = [y, x₁, y])
    (hf2 : l.filter (fun a ↦ decide (a ∈ ({y, x₂} : Set ℕ))) = [y, x₂, y])
    (hf12 : l.filter (fun a ↦ decide (a ∈ ({x₁, x₂} : Set ℕ))) = [x₁, x₂]) :
    l.filter (fun a ↦ decide (a ∈ ({y, x₁, x₂} : Set ℕ))) = [y, x₁, x₂, y] := by
  obtain ⟨m, hm_def⟩ : ∃ m, l.filter (fun a ↦ decide (a ∈ ({y, x₁, x₂} : Set ℕ))) = m := ⟨_, rfl⟩
  rw [hm_def]
  have hm1 : m.filter (fun a ↦ decide (a ∈ ({y, x₁} : Set ℕ))) = [y, x₁, y] := by
    rw [← hm_def]
    exact (filter_filter_of_bool_imp l _ _ fun a ha ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, decide_eq_true_eq] at ha ⊢
      tauto).trans hf1
  have hm2 : m.filter (fun a ↦ decide (a ∈ ({y, x₂} : Set ℕ))) = [y, x₂, y] := by
    rw [← hm_def]
    exact (filter_filter_of_bool_imp l _ _ fun a ha ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, decide_eq_true_eq] at ha ⊢
      tauto).trans hf2
  have hm12 : m.filter (fun a ↦ decide (a ∈ ({x₁, x₂} : Set ℕ))) = [x₁, x₂] := by
    rw [← hm_def]
    exact (filter_filter_of_bool_imp l _ _ fun a ha ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, decide_eq_true_eq] at ha ⊢
      tauto).trans hf12
  have hmem : ∀ a ∈ m, a = y ∨ a = x₁ ∨ a = x₂ := fun a ha ↦ by
    rw [← hm_def, List.mem_filter] at ha
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using of_decide_eq_true ha.2
  have hlen : m.length = 4 := by
    have hcy : m.count y = 2 := by
      have hc := congrArg (List.count y) hm1
      rw [List.count_filter] at hc
      · simpa [hy1.symm] using hc
      · simp
    have hpart := List.length_eq_length_filter_add
      (fun a ↦ decide (a ∈ ({x₁, x₂} : Set ℕ))) (l := m)
    have hrest : m.filter (fun a ↦ !decide (a ∈ ({x₁, x₂} : Set ℕ))) =
        m.filter (fun a ↦ decide (a = y)) :=
      List.filter_congr fun a ha ↦ by
        rcases hmem a ha with rfl | rfl | rfl <;> simp [hy1, hy2, hy1.symm, hy2.symm]
    rw [hm12, hrest, ← List.countP_eq_length_filter] at hpart
    have hcp : m.countP (fun a ↦ decide (a = y)) = m.count y := by
      rw [List.count_eq_countP]
      refine List.countP_congr fun a _ ↦ ?_
      by_cases h : a = y <;> simp [h]
    rw [hcp, hcy] at hpart
    simp only [List.length_cons, List.length_nil] at hpart
    omega
  match m with
  | [a, b, c, d] =>
    have h3 : ∀ z, z = y ∨ z = x₁ ∨ z = x₂ → ∃ i : Fin 3, ![y, x₁, x₂] i = z := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rcases h3 a (hmem a (by simp)) with ⟨ia, rfl⟩
    rcases h3 b (hmem b (by simp)) with ⟨ib, rfl⟩
    rcases h3 c (hmem c (by simp)) with ⟨ic, rfl⟩
    rcases h3 d (hmem d (by simp)) with ⟨id, rfl⟩
    fin_cases ia <;> fin_cases ib <;> fin_cases ic <;> fin_cases id <;>
      (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons] at hm1 hm2 hm12 ⊢
       first
       | rfl
       | simp [hy1, hy2, h12, hy1.symm, hy2.symm, h12.symm] at hm1 hm2 hm12)
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-- **Proposition 3.5**: if `S` is a unital ai-semiring with `M_2 ∈ V(S)` and
`xyxztz` is an isoterm for `S`, then every test word `w_n` (`n : ℕ+`) is an isoterm for `S`. -/
theorem isIsoterm_wWord_of_xyxztz {S : Type} [AddIdempSemiring S] [One S]
    [Std.LawfulIdentity (· * ·) (1 : S)]
    (hM2 : AddIdempSemiring.bundled AddIdempSemiring.M2 ∈ AddIdempSemiring.variety S)
    (hxyxztz : IsIsoterm S xyxztzWord) (n : ℕ+) :
    IsIsoterm S (wWord n) := by
  have h1l : ∀ x : S, 1 * x = x := Std.LawfulLeftIdentity.left_id (op := (· * ·))
  rw [← isMinimalWord_iff_isIsoterm]
  intro u huw
  have hvars : u.vars ⊆ (wWord n).vars := vars_subset_of_bundled_M2_mem_variety hM2 huw
  have hpair : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n.1 + 4 →
      u.toList.filter (fun a ↦ decide (a ∈ ({xVar i, xVar j} : Set ℕ))) = [xVar i, xVar j] := by
    intro i j hi hij hj
    let L : Set ℕ := {xVar i, xVar j}
    let xij : FreeSemigroup ℕ := FreeSemigroup.of (xVar i) * FreeSemigroup.of (xVar j)
    have hwL : deleteVars L (wWord n) = xij.toFreeMonoid := by
      have hlist : (deleteVars L (wWord n)).toList = xij.toFreeMonoid.toList := by
        rw [toList_deleteVars, toList_wWord, toList_toFreeMonoid_eq]
        simpa [L, xij] using wWordList_filter_pair_xVar n hi hij hj
      rw [← FreeMonoid.ofList_toList (deleteVars L (wWord n)),
        ← FreeMonoid.ofList_toList xij.toFreeMonoid, hlist]
    have hne_ij : xVar i ≠ xVar j := by intro h; rw [xVar_inj] at h; omega
    have hiso_ij : IsMinimalWord S xij :=
      (isMinimalWord_iff_isIsoterm S xij).mpr (isIsoterm_pair_of_xyxztz hxyxztz hne_ij)
    have hfilt_xij := filter_eq_of_deleteVars_isMinimalWord L huw hwL hiso_ij (Or.inr fun hemp ↦ ?_)
    · dsimp only [L] at hfilt_xij; simpa [xij] using hfilt_xij
    · have hiso_iji : IsMinimalWord S (xij * FreeSemigroup.of (xVar i)) := by
        have hrew : xij * FreeSemigroup.of (xVar i) =
            FreeSemigroup.of (xVar i) * FreeSemigroup.of (xVar j) * FreeSemigroup.of (xVar i) :=
          FreeSemigroup.toList_injective (by simp [xij])
        rw [hrew]
        exact (isMinimalWord_iff_isIsoterm S _).mpr (isIsoterm_aba_of_xyxztz hxyxztz hne_ij)
      have habs_iji : SatisfiesEquation S
          (AddIdempSemiring.addTerm (FreeSemigroup.of (xVar i)).toTerm
            (xij * FreeSemigroup.of (xVar i)).toTerm)
          (xij * FreeSemigroup.of (xVar i)).toTerm := fun v ↦ by
        simp only [AddIdempSemiring.realize_addTerm, FreeSemigroup.toTerm_of, Term.realize_var,
          FreeSemigroup.realize_toTerm, map_mul, FreeSemigroup.lift_of]
        calc v (xVar i) + FreeSemigroup.lift v xij * v (xVar i)
            = (1 + FreeSemigroup.lift v xij) * v (xVar i) := by rw [right_distrib, h1l]
          _ = FreeSemigroup.lift v xij * v (xVar i) := by
              have hv := hemp v; rw [FreeSemigroup.realize_toTerm] at hv; rw [hv]
      have hlen := congrArg FreeSemigroup.length (hiso_iji (FreeSemigroup.of (xVar i)) habs_iji)
      simp [xij] at hlen
  have hx_mem : ∀ i : ℕ, 1 ≤ i → i ≤ n.1 + 4 → xVar i ∈ u.toList := by
    intro i hi1 hin
    by_cases hi_eq : i = 1
    · have hp := hpair 1 2 le_rfl (by omega) (by omega)
      have hm : xVar 1 ∈ [xVar 1, xVar 2] := by simp
      rw [← hp, List.mem_filter] at hm; exact hi_eq ▸ hm.1
    · have hp := hpair 1 i le_rfl (by omega) hin
      have hm : xVar i ∈ [xVar 1, xVar i] := by simp
      rw [← hp, List.mem_filter] at hm; exact hm.1
  have hfour : ∀ (k : ℕ) (hk : k ≤ n.1) (i j : ℕ),
      (if k = 0 then i = 1 ∨ i = 2 else i = k + 2) →
      (if k = n.1 then j = n.1 + 3 ∨ j = n.1 + 4 else j = k + 3) →
      u.toList.filter (fun a ↦ decide (a ∈ ({yVar k, yVar (k + 1), xVar i, xVar j} : Set ℕ))) =
        [yVar k, xVar i, yVar k, yVar (k + 1), xVar j, yVar (k + 1)] := by
    intro k hk i j hi hj
    let L : Set ℕ := {yVar k, yVar (k + 1), xVar i, xVar j}
    let w6 : FreeSemigroup ℕ :=
      FreeSemigroup.ofList [yVar k, xVar i, yVar k, yVar (k + 1), xVar j, yVar (k + 1)]
        (List.cons_ne_nil _ _)
    have hwL : deleteVars L (wWord n) = w6.toFreeMonoid := by
      have hlist : (deleteVars L (wWord n)).toList = w6.toFreeMonoid.toList := by
        rw [toList_deleteVars, toList_wWord, toList_toFreeMonoid_eq]
        simpa [L, w6] using wWordList_filter_four n k hk i j hi hj
      rw [← FreeMonoid.ofList_toList (deleteVars L (wWord n)),
        ← FreeMonoid.ofList_toList w6.toFreeMonoid, hlist]
    have hi_val : 1 ≤ i ∧ i ≤ k + 2 := by
      by_cases hk0 : k = 0 <;> simp [hk0] at hi <;> omega
    have hj_val : k + 3 ≤ j ∧ j ≤ n.1 + 4 := by
      by_cases hkn : k = n.1 <;> simp [hkn] at hj <;> omega
    have hiso6 : IsMinimalWord S w6 :=
      (isMinimalWord_iff_isIsoterm S w6).mpr
        (isIsoterm_six_of_xyxztz hxyxztz
          (yVar_ne_xVar k i) (by intro h; rw [yVar_inj] at h; omega) (yVar_ne_xVar k j)
          (xVar_ne_yVar i (k + 1)) (by intro h; rw [xVar_inj] at h; omega)
          (yVar_ne_xVar (k + 1) j))
    have hfilt_w6 := filter_eq_of_deleteVars_isMinimalWord L huw hwL hiso6 (Or.inl fun hu1 ↦ ?_)
    · dsimp only [L] at hfilt_w6; simpa [w6] using hfilt_w6
    · have hlist := congrArg FreeMonoid.toList hu1
      rw [toList_deleteVars, FreeMonoid.toList_one] at hlist
      have hm : xVar i ∈ ([] : List ℕ) := by
        rw [← hlist, List.mem_filter]
        exact ⟨hx_mem i hi_val.1 (by omega),
          @decide_eq_true _ (Classical.propDecidable _) (by simp [L])⟩
      simp at hm
  have hadj_order : ∀ (r : ℕ) (hr : r ≤ n.1) (a b : ℕ),
      a ∈ u.toList → b ∈ u.toList → wBlockIdx n a = r + 1 → wBlockIdx n b = r →
      ∀ (l₁ l₂ l₃ : List ℕ), u.toList ≠ l₁ ++ a :: l₂ ++ b :: l₃ := by
    intro r hr a b ha hb hba hbb l₁ l₂ l₃ heq
    let i : ℕ := if r = 0 then (if b = xVar 2 then 2 else 1) else r + 2
    let j : ℕ := if r = n.1 then (if a = xVar (n.1 + 4) then n.1 + 4 else n.1 + 3) else r + 3
    have ha_blk := mem_wBlockList_of_wBlockIdx (by omega)
      (hvars (FreeSemigroup.mem_vars.mpr ha)) hba
    have hb_blk := mem_wBlockList_of_wBlockIdx (by omega)
      (hvars (FreeSemigroup.mem_vars.mpr hb)) hbb
    have ha_right : a ∈ [yVar (r + 1), xVar j, yVar (r + 1)] := by
      simp only [wBlockList, show r + 1 ≠ 0 by omega, ite_false] at ha_blk
      by_cases hr1n : r + 1 ≤ n.1
      · simp only [hr1n, ite_true, List.mem_cons, List.not_mem_nil, or_false] at ha_blk
        have hj_eq : j = r + 3 := by simp [j]; omega
        rcases ha_blk with rfl | rfl | rfl <;> simp [hj_eq]
      · simp only [hr1n, ite_false, List.mem_cons, List.not_mem_nil, or_false] at ha_blk
        have hrn : r = n.1 := by omega
        rcases ha_blk with rfl | rfl | rfl | rfl <;> simp [j, hrn]
    have hb_left : b ∈ [yVar r, xVar i, yVar r] := by
      simp only [wBlockList] at hb_blk
      by_cases hr0 : r = 0
      · subst hr0; simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hb_blk
        rcases hb_blk with rfl | rfl | rfl | rfl <;> simp [i]
      · simp only [hr0, hr, ite_false, ite_true, List.mem_cons, List.not_mem_nil,
          or_false] at hb_blk
        rcases hb_blk with rfl | rfl | rfl <;> simp [i, hr0]
    let L : Set ℕ := {yVar r, yVar (r + 1), xVar i, xVar j}
    have haL : a ∈ L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_right
      rcases ha_right with h1 | h2 | h3 <;> simp_all [L]
    have hbL : b ∈ L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_left
      rcases hb_left with h1 | h2 | h3 <;> simp_all [L]
    have hf := hfour r hr i j
      (by by_cases hr0 : r = 0 <;> simp [hr0, i]; by_cases hb2 : b = xVar 2 <;> simp [hb2])
      (by by_cases hrn : r = n.1 <;> simp [hrn, j];
            by_cases ha4 : a = xVar (n.1 + 4) <;> simp [ha4])
    have hsub : List.Sublist [a, b]
        ([yVar r, xVar i, yVar r] ++ [yVar (r + 1), xVar j, yVar (r + 1)]) := by
      have h6 : [yVar r, xVar i, yVar r] ++ [yVar (r + 1), xVar j, yVar (r + 1)] =
          [yVar r, xVar i, yVar r, yVar (r + 1), xVar j, yVar (r + 1)] := rfl
      rw [h6, ← hf, heq]
      simp only [L, List.filter_append, List.filter_cons, decide_eq_true haL, decide_eq_true hbL,
        ite_true, List.append_assoc]
      exact List.sublist_append_of_sublist_right
        (List.Sublist.cons_cons a (List.sublist_append_of_sublist_right
          (List.Sublist.cons_cons b (List.nil_sublist _))))
    have hdisj : ∀ x ∈ [yVar r, xVar i, yVar r],
        ∀ y ∈ [yVar (r + 1), xVar j, yVar (r + 1)], x ≠ y := by
      have hi_b : 1 ≤ i ∧ i ≤ r + 2 := by simp only [i]; split_ifs <;> omega
      have hj_b : r + 3 ≤ j ∧ j ≤ n.1 + 4 := by simp only [j]; split_ifs <;> omega
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp only [ne_eq, xVar_inj, yVar_inj, xVar_ne_yVar, yVar_ne_xVar, not_false_eq_true] <;>
        omega
    exact not_subseq_pair_append_of_disjoint hdisj ha_right hb_left hsub
  have hord : List.Pairwise (fun a b ↦ wBlockIdx n a ≤ wBlockIdx n b) u.toList := by
    rw [List.pairwise_iff_getElem]
    intro p0 q0 hp0 hq0 hpq0
    by_contra hgt
    have hzero : ∀ (p q : ℕ) (hp : p < u.toList.length) (hq : q < u.toList.length),
        p < q → wBlockIdx n u.toList[p] = wBlockIdx n u.toList[q] + 1 → False := by
      intro p q hp hq hpq hdiff
      have h_eq := List.take_append_drop p u.toList
      have h_dp : u.toList.drop p = u.toList[p] :: u.toList.drop (p + 1) :=
        List.drop_eq_getElem_cons hp
      have h_dq := List.take_append_drop (q - (p + 1)) (u.toList.drop (p + 1))
      have hq_idx : q - (p + 1) < (u.toList.drop (p + 1)).length := by
        rw [List.length_drop]; omega
      have h_dq2 : (u.toList.drop (p + 1)).drop (q - (p + 1)) =
          u.toList[q] :: (u.toList.drop (p + 1)).drop (q - (p + 1) + 1) := by
        rw [List.drop_eq_getElem_cons hq_idx]
        simp [Nat.add_sub_of_le (by omega : p + 1 ≤ q)]
      have hdecomp : u.toList = u.toList.take p ++ u.toList[p] ::
          (u.toList.drop (p + 1)).take (q - (p + 1)) ++
          u.toList[q] :: (u.toList.drop (p + 1)).drop (q - (p + 1) + 1) := by
        conv_lhs => rw [← h_eq, h_dp, ← h_dq, h_dq2]
        simp only [List.append_assoc, List.cons_append]
      have hp_lt := wBlockIdx_lt n (hvars (FreeSemigroup.mem_vars.mpr (List.getElem_mem hp)))
      have hr_le : wBlockIdx n u.toList[q] ≤ n.1 := by omega
      exact hadj_order (wBlockIdx n u.toList[q]) hr_le u.toList[p] u.toList[q]
        (List.getElem_mem hp) (List.getElem_mem hq) hdiff rfl _ _ _ hdecomp
    have hstep : ∀ (d p q : ℕ) (hp : p < u.toList.length) (hq : q < u.toList.length),
        p < q → wBlockIdx n u.toList[p] = wBlockIdx n u.toList[q] + (d + 1) → False := by
      intro d
      induction d with
      | zero => exact hzero
      | succ d ihd =>
        intro p q hp hq hpq hdiff
        let r := wBlockIdx n u.toList[q]
        have hp_lt := wBlockIdx_lt n (hvars (FreeSemigroup.mem_vars.mpr (List.getElem_mem hp)))
        have hr_le : r + 1 ≤ n.1 := by omega
        rcases List.getElem_of_mem (hx_mem (r + 3) (by omega) (by omega)) with ⟨m, hm, hcm⟩
        have hcm_blk : wBlockIdx n u.toList[m] = r + 1 := by
          rw [hcm, wBlockIdx_xVar n (by omega) (by omega)]
          have h1 : ¬ (r + 3 ≤ 2) := by omega
          have h2 : r + 3 ≤ n.1 + 2 := by omega
          simp [h1, h2]
        by_cases hmq : m < q
        · exact hzero m q hm hq hmq (by omega)
        · have hmq_ne : m ≠ q := fun h ↦ by subst h; omega
          exact ihd p m hp hm (by omega) (by omega)
    exact hstep (wBlockIdx n u.toList[p0] - wBlockIdx n u.toList[q0] - 1) p0 q0 hp0 hq0
      hpq0 (by omega)
  have hblock_u : ∀ r < n.1 + 2,
      u.toList.filter (fun a ↦ decide (wBlockIdx n a = r)) = wBlockList n r := by
    intro r hr
    have hchar : u.toList.filter (fun a ↦ decide (wBlockIdx n a = r)) =
        u.toList.filter (fun a ↦ decide (a ∈ wBlockList n r)) :=
      List.filter_congr fun a ha ↦ decide_eq_decide.mpr
        ⟨mem_wBlockList_of_wBlockIdx hr (hvars (FreeSemigroup.mem_vars.mpr ha)),
         wBlockIdx_eq_of_mem_wBlockList hr⟩
    rw [hchar]
    by_cases hr0 : r = 0
    · subst hr0
      have hfilt_eq : u.toList.filter (fun a ↦ decide (a ∈ wBlockList n 0)) =
          u.toList.filter (fun a ↦ decide (a ∈ ({yVar 0, xVar 1, xVar 2} : Set ℕ))) :=
        List.filter_congr fun a _ ↦
          decide_eq_decide.mpr (by simp [wBlockList, or_left_comm, or_comm, or_assoc])
      have hp1 : u.toList.filter (fun a ↦ decide (a ∈ ({yVar 0, xVar 1} : Set ℕ))) =
          [yVar 0, xVar 1, yVar 0] := by
        rw [← filter_filter_of_bool_imp u.toList _
          (fun a ↦ decide (a ∈ ({yVar 0, yVar 1, xVar 1, xVar 3} : Set ℕ)))
          (fun a ha ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
              decide_eq_true_eq] at ha ⊢
            tauto),
          hfour 0 (by omega) 1 3 (by simp) (by by_cases h : 0 = n.1 <;> simp [h])]
        simp [xVar_inj, yVar_inj, xVar_ne_yVar, yVar_ne_xVar]
      have hp2 : u.toList.filter (fun a ↦ decide (a ∈ ({yVar 0, xVar 2} : Set ℕ))) =
          [yVar 0, xVar 2, yVar 0] := by
        rw [← filter_filter_of_bool_imp u.toList _
          (fun a ↦ decide (a ∈ ({yVar 0, yVar 1, xVar 2, xVar 3} : Set ℕ)))
          (fun a ha ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
              decide_eq_true_eq] at ha ⊢
            tauto),
          hfour 0 (by omega) 2 3 (by simp) (by by_cases h : 0 = n.1 <;> simp [h])]
        simp [xVar_inj, yVar_inj, xVar_ne_yVar, yVar_ne_xVar]
      rw [hfilt_eq]
      exact filter_three_from_two_pairs (by simp) (by simp) (by simp) hp1 hp2
        (hpair 1 2 le_rfl (by omega) (by omega))
    · by_cases hrn : r ≤ n.1
      · have hfilt_eq : u.toList.filter (fun a ↦ decide (a ∈ wBlockList n r)) =
            u.toList.filter (fun a ↦ decide (a ∈ ({yVar r, xVar (r + 2)} : Set ℕ))) :=
          List.filter_congr fun a _ ↦
            decide_eq_decide.mpr (by simp [wBlockList, hr0, hrn]; tauto)
        rw [hfilt_eq, ← filter_filter_of_bool_imp u.toList _
          (fun a ↦ decide (a ∈ ({yVar r, yVar (r + 1), xVar (r + 2), xVar (r + 3)} : Set ℕ)))
          (fun a ha ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
              decide_eq_true_eq] at ha ⊢
            tauto),
          hfour r hrn (r + 2) (r + 3) (by simp [hr0])
            (by by_cases h : r = n.1 <;> simp [h])]
        simp [wBlockList, hr0, hrn]
      · have hreq : r = n.1 + 1 := by omega
        subst hreq
        have hfilt_eq : u.toList.filter (fun a ↦ decide (a ∈ wBlockList n (n.1 + 1))) =
            u.toList.filter (fun a ↦ decide (a ∈
              ({yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4)} : Set ℕ))) :=
          List.filter_congr fun a _ ↦ decide_eq_decide.mpr (by
            simp [wBlockList, show ¬ (n.1 + 1 ≤ n.1) by omega, or_left_comm, or_comm, or_assoc])
        have hsub_p : ∀ j ∈ ({n.1 + 3, n.1 + 4} : Set ℕ),
            u.toList.filter (fun a ↦ decide (a ∈ ({yVar (n.1 + 1), xVar j} : Set ℕ))) =
              [yVar (n.1 + 1), xVar j, yVar (n.1 + 1)] := by
          intro j hj
          have hn0 : n.1 ≠ 0 := Nat.ne_of_gt n.pos
          rw [← filter_filter_of_bool_imp u.toList _
            (fun a ↦ decide (a ∈ ({yVar n.1, yVar (n.1 + 1), xVar (n.1 + 2), xVar j} : Set ℕ)))
            (fun a ha ↦ by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, decide_eq_true_eq] at ha ⊢
              tauto),
            hfour n.1 le_rfl (n.1 + 2) j (by simp [hn0]) (by simpa using hj)]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
          rcases hj with rfl | rfl <;> simp [xVar_inj, yVar_inj, xVar_ne_yVar, yVar_ne_xVar]
        rw [hfilt_eq, filter_three_from_two_pairs (by simp) (by simp) (by simp)
          (hsub_p (n.1 + 3) (by simp)) (hsub_p (n.1 + 4) (by simp))
          (hpair (n.1 + 3) (n.1 + 4) (by omega) (by omega) le_rfl)]
        simp [wBlockList, show ¬ (n.1 + 1 ≤ n.1) by omega]
  have hu_list : u.toList = (List.range (n.1 + 2)).flatMap
      (fun r ↦ u.toList.filter (fun a ↦ decide (wBlockIdx n a = r))) :=
    filter_eq_flatMap_blocks (n.1 + 2) (wBlockIdx n) u.toList
      (fun a ha ↦ wBlockIdx_lt n (hvars (FreeSemigroup.mem_vars.mpr ha))) hord
  apply FreeSemigroup.toList_injective
  rw [toList_wWord, wWordList_eq_flatMap, hu_list]
  exact List.flatMap_congr fun r hr ↦ hblock_u r (List.mem_range.mp hr)

end TestWordCriterion

end Papers.arxiv_2601_07116
