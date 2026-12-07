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

public import Papers.arxiv_2601_07116.TestWordCriterion
import Mathlib.Data.Finset.Range

/-!
# Minimality of Zimin Words in $B_2^1$ and Isoterm Property of $\\mathbf{w}_n$

Formalizes the minimality of Zimin words $\\mathbf{z}_n$ in $B_2^1$ (`ziminWord_isMinimalWord_B21`,
cited as `\\cite[Lemma 5.3]{dgv}` at `GRY.tex:619`), the isoterm property of $xyxztz$ in $B_2^1$
(`xyxztz_isIsoterm_B21`), and Corollary 3.6 (`wWord_isIsoterm_B21`,
`GRY.tex:622-655`) under standard Lean axioms.

## Main declarations

- `B21.mulOneClass`, `ziminWord_isMinimalWord_B21`, `xyxztz_isIsoterm_B21`,
  `wWord_isIsoterm_B21`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 3 (Corollary 3.6,
  `GRY.tex:619-655`).
-/

public section

namespace Papers.arxiv_2601_07116

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

private lemma xVar_eq (i : ℕ) : xVar i = 2 * i := rfl
private lemma ziminWordAux_zero_eq : ziminWordAux 0 = FreeSemigroup.of (xVar 1) := rfl
private lemma ziminWordAux_succ_eq (k : ℕ) :
    ziminWordAux (k + 1) = ziminWordAux k * FreeSemigroup.of (xVar (k + 2)) * ziminWordAux k :=
  rfl

private lemma lift_eq_of_eq_on_vars {α M : Type*} [DecidableEq α] [Semigroup M]
    {f g : α → M} {w : FreeSemigroup α} (h : ∀ a ∈ w.vars, f a = g a) :
    FreeSemigroup.lift f w = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]; exact h a (by simp)
  | ih2 a u _ ihu =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h a (by simp), ihu (fun b hb ↦ h b (by simp [hb]))]

private lemma realize_map_id {S α : Type*} [AddIdempSemiring S] (f : α → S)
    (u : FreeSemigroup α) :
    (u.map f).toTerm.realize id = u.toTerm.realize f := by
  simp only [FreeSemigroup.realize_toTerm]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext
      (f := (FreeSemigroup.lift id).comp (FreeSemigroup.map f))
      (g := FreeSemigroup.lift f)
      (funext fun a ↦ by simp [FreeSemigroup.map_of])) u

/-! ### Zimin Words in `B_2^1` and Corollary 3.6 -/

section ZiminWordsB21

/-- Multiplicative identity structure on `B21` with `1 = B21.one`. -/
@[expose, instance_reducible]
def B21.mulOneClass : MulOneClass B21 where
  one := B21.one
  mul := (· * ·)
  one_mul := B21.one_mul
  mul_one := B21.mul_one

/-- Multiplicative identity `1 = B21.one` on `B21`. -/
scoped instance instOneB21 : One B21 := ⟨B21.one⟩

scoped instance instLawfulIdentityB21 : Std.LawfulIdentity (· * ·) (1 : B21) where
  left_id := B21.one_mul
  right_id := B21.mul_one

private lemma ziminWordAux_vars (k : ℕ) :
    (ziminWordAux k).vars = (Finset.range (k + 1)).image (fun i ↦ xVar (i + 1)) := by
  induction k with
  | zero => ext a; simp [ziminWordAux_zero_eq]
  | succ k ih =>
    simp only [ziminWordAux_succ_eq, FreeSemigroup.vars_mul, ih, FreeSemigroup.vars_of]
    conv_rhs => rw [Finset.range_add_one]
    ext a; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩)
      · exact ⟨i, Or.inr hi, rfl⟩
      · exact ⟨k + 1, Or.inl rfl, rfl⟩
      · exact ⟨i, Or.inr hi, rfl⟩
    · rintro ⟨i, rfl | hi, rfl⟩
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)

private lemma notMem_ziminWordAux_vars (k : ℕ) :
    xVar (k + 2) ∉ (ziminWordAux k).vars := by
  rw [ziminWordAux_vars]; simp only [Finset.mem_image, Finset.mem_range, xVar_inj]; omega

private lemma realize_ziminWordAux_ab (k : ℕ) :
    (ziminWordAux k).toTerm.realize (fun a ↦ if a = xVar 1 then B21.a else B21.b) = B21.a := by
  induction k with
  | zero => simp [ziminWordAux_zero_eq]
  | succ k ih =>
    have hne : xVar (k + 2) ≠ xVar 1 := by intro h; rw [xVar_inj] at h; omega
    rw [ziminWordAux_succ_eq, FreeSemigroup.realize_toTerm, map_mul, map_mul,
      FreeSemigroup.lift_of, ← FreeSemigroup.realize_toTerm, ih,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    decide

private lemma realize_ziminWordAux_mid (k : ℕ) :
    (ziminWordAux k).toTerm.realize (fun a ↦ if a = xVar (k + 2) then B21.a else B21.one) =
      B21.one := by
  rw [FreeSemigroup.realize_toTerm]
  have h1 : FreeSemigroup.lift
      (fun a ↦ if a = xVar (k + 2) then B21.a else B21.one) (ziminWordAux k) =
      FreeSemigroup.lift (fun _ ↦ B21.one) (ziminWordAux k) :=
    lift_eq_of_eq_on_vars fun a ha ↦ by
      have : a ≠ xVar (k + 2) := fun heq ↦ notMem_ziminWordAux_vars k (heq ▸ ha)
      simp [this]
  rw [h1]; clear h1
  induction k with
  | zero => simp [ziminWordAux_zero_eq]
  | succ k ih =>
    rw [ziminWordAux_succ_eq, map_mul, map_mul, FreeSemigroup.lift_of, ih]
    decide

private lemma B21_three_factor_absorb (p₁ p₂ q : B21)
    (h : ∀ x : B21, p₁ * x * p₂ + q * x * q = q * x * q) :
    p₁ + q = q ∧ p₂ + q = q := by
  revert p₁ p₂ q h; decide

private lemma B21_ab_prod_eq_a_head_last (l : List B21)
    (hmem : ∀ x ∈ l, x = B21.a ∨ x = B21.b) (hl : l ≠ [])
    (hval : (FreeSemigroup.ofList l hl).toTerm.realize id = B21.a) :
    l.head hl = B21.a ∧ l.getLast hl = B21.a := by
  refine ⟨?_, ?_⟩
  · cases l with
    | nil => exact (hl rfl).elim
    | cons x t =>
      rcases hmem x (by simp) with rfl | rfl
      · rfl
      · exfalso
        cases t with
        | nil =>
          have h1 : FreeSemigroup.ofList [B21.b] hl = FreeSemigroup.of B21.b := rfl
          rw [h1] at hval; simp at hval
        | cons y s =>
          have hmul : FreeSemigroup.ofList (B21.b :: y :: s) (List.cons_ne_nil _ _) =
              FreeSemigroup.of B21.b * FreeSemigroup.ofList (y :: s) (List.cons_ne_nil y s) :=
            FreeSemigroup.toList_injective (by simp)
          rw [hmul, FreeSemigroup.realize_toTerm, map_mul, FreeSemigroup.lift_of] at hval
          generalize FreeSemigroup.lift id (FreeSemigroup.ofList (y :: s) _) = r at hval
          fin_cases r <;> revert hval <;> decide
  · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hl) with ⟨x, t, hrev⟩
    have hl_eq : l = t.reverse ++ [x] := by
      have := congrArg List.reverse hrev; simpa using this
    have hlast_eq : l.getLast hl = x := by simp [hl_eq]
    rw [hlast_eq]
    rcases hmem x (by rw [hl_eq]; simp) with rfl | rfl
    · rfl
    · exfalso
      cases t with
      | nil =>
        have h1 : FreeSemigroup.ofList l hl = FreeSemigroup.of B21.b :=
          FreeSemigroup.toList_injective (by simp [hl_eq])
        rw [h1] at hval; simp at hval
      | cons y s =>
        have hne_pre : (y :: s).reverse ≠ [] := by simp
        have hmul : FreeSemigroup.ofList l hl =
            FreeSemigroup.ofList (y :: s).reverse hne_pre * FreeSemigroup.of B21.b :=
          FreeSemigroup.toList_injective (by simp [hl_eq])
        rw [hmul, FreeSemigroup.realize_toTerm, map_mul, FreeSemigroup.lift_of] at hval
        generalize FreeSemigroup.lift id (FreeSemigroup.ofList (y :: s).reverse hne_pre) = r at hval
        fin_cases r <;> revert hval <;> decide

private lemma B21_one_pow_a_count (l : List B21) (hmem : ∀ x ∈ l, x = B21.one ∨ x = B21.a)
    (hl : l ≠ []) (hval : (FreeSemigroup.ofList l hl).toTerm.realize id = B21.a) :
    l.count B21.a = 1 := by
  have hfold : ∀ (xs : List B21) (acc : B21), (∀ x ∈ xs, x = B21.one ∨ x = B21.a) →
      acc ∈ ({B21.one, B21.a, B21.zero} : Finset B21) →
      xs.foldl (· * ·) acc =
        if acc = B21.zero then B21.zero
        else if acc = B21.a then (if xs.count B21.a = 0 then B21.a else B21.zero)
        else if xs.count B21.a = 0 then B21.one
        else if xs.count B21.a = 1 then B21.a else B21.zero := by
    intro xs; induction xs with
    | nil => intro acc _ hacc; fin_cases hacc <;> simp
    | cons x t ih =>
      intro acc hxs hacc
      rw [List.foldl_cons, List.count_cons]
      have hacc' : acc * x ∈ ({B21.one, B21.a, B21.zero} : Finset B21) := by
        rcases hxs x (by simp) with rfl | rfl <;> fin_cases hacc <;> decide
      rw [ih (acc * x) (fun z hz ↦ hxs z (by simp [hz])) hacc']
      rcases hxs x (by simp) with rfl | rfl <;> fin_cases hacc <;>
        (simp only [beq_iff_eq]; split_ifs <;> simp_all)
  cases l with
  | nil => exact (hl rfl).elim
  | cons x t =>
    have hlift : (FreeSemigroup.ofList (x :: t) hl).toTerm.realize id =
        (x :: t).foldl (· * ·) B21.one := by
      have hof : FreeSemigroup.ofList (x :: t) hl = ⟨x, t⟩ := rfl
      rw [hof, FreeSemigroup.realize_toTerm, FreeSemigroup.lift_mk_eq_foldl]; simp
    rw [hlift, hfold (x :: t) B21.one hmem (by decide)] at hval
    simp only [show B21.one ≠ B21.zero by decide, show B21.one ≠ B21.a by decide, ite_false] at hval
    rcases lt_trichotomy ((x :: t).count B21.a) 1 with hlt | heq | hgt
    · have hc0 : (x :: t).count B21.a = 0 := by omega
      simp [hc0] at hval
    · exact heq
    · have hc0 : (x :: t).count B21.a ≠ 0 := by omega
      have hc1 : (x :: t).count B21.a ≠ 1 := by omega
      simp [hc0, hc1] at hval

private lemma realize_ofList_map_eq {S α : Type*} [AddIdempSemiring S] (f : α → S)
    (u : FreeSemigroup α) :
    (FreeSemigroup.ofList (u.toList.map f) (by simp)).toTerm.realize id = u.toTerm.realize f := by
  have hmap : FreeSemigroup.ofList (u.toList.map f) (by simp) = u.map f :=
    FreeSemigroup.toList_injective (by simp [toList_map_eq])
  rw [hmap, realize_map_id]

private lemma ziminWordAux_isMinimalWord_B21 (k : ℕ) :
    IsMinimalWord B21 (ziminWordAux k) := by
  have hm2 : AddIdempSemiring.bundled AddIdempSemiring.M2 ∈ AddIdempSemiring.variety B21 :=
    bundled_M2_mem_variety_of_emb m2EmbB21
  induction k with
  | zero =>
    intro u hu
    have hvars : u.vars ⊆ (ziminWordAux 0).vars :=
      vars_subset_of_bundled_M2_mem_variety hm2 hu
    have hall : ∀ a ∈ u.toList, a = xVar 1 := fun a ha ↦ by
      simpa [ziminWordAux_zero_eq] using hvars (FreeSemigroup.mem_vars.mpr ha)
    let v0 : ℕ → B21 := fun a ↦ if a = xVar 1 then B21.a else B21.b
    have hab : u.toTerm.realize v0 = B21.a := by
      have h0 := hu v0
      rw [AddIdempSemiring.realize_addTerm, realize_ziminWordAux_ab 0] at h0
      generalize u.toTerm.realize v0 = y at h0
      fin_cases y <;> revert h0 <;> decide
    have hmap_a : u.toList.map v0 = List.replicate u.toList.length B21.a :=
      List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; simp [v0, hall a ha]⟩
    have hcnt := B21_one_pow_a_count (u.toList.map v0)
      (fun x hx ↦ Or.inr ((List.eq_replicate_iff.mp hmap_a).2 x hx))
      (by simp) ((realize_ofList_map_eq v0 u).trans hab)
    rw [hmap_a, List.count_replicate] at hcnt
    have hlen : u.toList.length = 1 := by simpa using hcnt
    match hm_eq : u.toList with
    | [a] =>
      have ha : a = xVar 1 := hall a (by simp [hm_eq])
      subst ha
      exact FreeSemigroup.toList_injective (by simpa [ziminWordAux_zero_eq] using hm_eq)
    | [] | _ :: _ :: _ => simp [hm_eq] at hlen
  | succ k ih =>
    intro u hu
    let vab : ℕ → B21 := fun a ↦ if a = xVar 1 then B21.a else B21.b
    have hab : u.toTerm.realize vab = B21.a := by
      have h0 := hu vab
      rw [AddIdempSemiring.realize_addTerm, realize_ziminWordAux_ab (k + 1)] at h0
      generalize u.toTerm.realize vab = y at h0
      fin_cases y <;> revert h0 <;> decide
    have hhl := B21_ab_prod_eq_a_head_last (u.toList.map vab)
      (fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        by_cases ha : a = xVar 1 <;> simp [vab, ha])
      (by simp) ((realize_ofList_map_eq vab u).trans hab)
    have hhead : u.toList.head u.toList_ne_nil = xVar 1 := by
      have hh := hhl.1; rw [List.head_map] at hh
      by_cases h1 : u.toList.head u.toList_ne_nil = xVar 1
      · exact h1
      · simp [vab, h1] at hh
    have hlast : u.toList.getLast u.toList_ne_nil = xVar 1 := by
      have hl := hhl.2; rw [List.getLast_map] at hl
      by_cases h1 : u.toList.getLast u.toList_ne_nil = xVar 1
      · exact h1
      · simp [vab, h1] at hl
    let vmid : ℕ → B21 := fun a ↦ if a = xVar (k + 2) then B21.a else B21.one
    have hmid_val : u.toTerm.realize vmid = B21.a := by
      have h0 := hu vmid
      have hzk1 : (ziminWordAux (k + 1)).toTerm.realize vmid = B21.a := by
        rw [ziminWordAux_succ_eq, FreeSemigroup.realize_toTerm, map_mul, map_mul,
          FreeSemigroup.lift_of, ← FreeSemigroup.realize_toTerm, realize_ziminWordAux_mid k]
        simp [vmid]
      rw [AddIdempSemiring.realize_addTerm, hzk1] at h0
      generalize u.toTerm.realize vmid = y at h0
      fin_cases y <;> revert h0 <;> decide
    have hcnt_mid := B21_one_pow_a_count (u.toList.map vmid)
      (fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        by_cases ha : a = xVar (k + 2) <;> simp [vmid, ha])
      (by simp) ((realize_ofList_map_eq vmid u).trans hmid_val)
    have hcnt_xk2 : u.toList.count (xVar (k + 2)) = 1 := by
      have hcount_eq : (u.toList.map vmid).count B21.a = u.toList.count (xVar (k + 2)) := by
        rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
        congr 1; ext a; by_cases h : a = xVar (k + 2) <;> simp [vmid, h]
      exact hcount_eq.symm.trans hcnt_mid
    have hpos_xk2 : 0 < u.toList.count (xVar (k + 2)) := by rw [hcnt_xk2]; exact Nat.zero_lt_one
    rcases List.append_of_mem (List.count_pos_iff.mp hpos_xk2) with ⟨l₁, l₂, hl12⟩
    have hcnt_split := congrArg (List.count (xVar (k + 2))) hl12
    rw [hcnt_xk2, List.count_append, List.count_cons_self] at hcnt_split
    have hnot_l1 : xVar (k + 2) ∉ l₁ := List.count_eq_zero.mp (by omega)
    have hnot_l2 : xVar (k + 2) ∉ l₂ := List.count_eq_zero.mp (by omega)
    have hne_xk2_x1 : xVar (k + 2) ≠ xVar 1 := by intro h; rw [xVar_inj] at h; omega
    have hh0 : (l₁ ++ xVar (k + 2) :: l₂).head (by simp) = xVar 1 := by simpa [← hl12] using hhead
    have hl0 : (l₁ ++ xVar (k + 2) :: l₂).getLast (by simp) = xVar 1 := by
      simpa [← hl12] using hlast
    have hl1_ne : l₁ ≠ [] := by intro hnil; subst hnil; simp [hne_xk2_x1] at hh0
    have hl2_ne : l₂ ≠ [] := by intro hnil; subst hnil; simp [hne_xk2_x1] at hl0
    let u₁ : FreeSemigroup ℕ := FreeSemigroup.ofList l₁ hl1_ne
    let u₂ : FreeSemigroup ℕ := FreeSemigroup.ofList l₂ hl2_ne
    have hu_split : u = u₁ * FreeSemigroup.of (xVar (k + 2)) * u₂ :=
      FreeSemigroup.toList_injective (by simpa [u₁, u₂, List.append_assoc] using hl12)
    have hu₁_not : xVar (k + 2) ∉ u₁.vars := by
      intro hm; rw [FreeSemigroup.mem_vars] at hm; exact hnot_l1 (by simpa [u₁] using hm)
    have hu₂_not : xVar (k + 2) ∉ u₂.vars := by
      intro hm; rw [FreeSemigroup.mem_vars] at hm; exact hnot_l2 (by simpa [u₂] using hm)
    have h3 := fun v : ℕ → B21 ↦ B21_three_factor_absorb
      (u₁.toTerm.realize v) (u₂.toTerm.realize v) ((ziminWordAux k).toTerm.realize v)
      (fun x ↦ by
        let vx : ℕ → B21 := fun a ↦ if a = xVar (k + 2) then x else v a
        have hlift_vx : ∀ q : FreeSemigroup ℕ, xVar (k + 2) ∉ q.vars →
            q.toTerm.realize vx = q.toTerm.realize v := fun q hq ↦ by
          rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
          exact lift_eq_of_eq_on_vars fun a ha ↦ by
            have : a ≠ xVar (k + 2) := fun heq ↦ hq (heq ▸ ha)
            simp [vx, this]
        have h0 := hu vx
        rw [hu_split, ziminWordAux_succ_eq, AddIdempSemiring.realize_addTerm,
          FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm, map_mul, map_mul,
          map_mul, map_mul, FreeSemigroup.lift_of, ← FreeSemigroup.realize_toTerm,
          ← FreeSemigroup.realize_toTerm, ← FreeSemigroup.realize_toTerm,
          hlift_vx u₁ hu₁_not, hlift_vx u₂ hu₂_not,
          hlift_vx (ziminWordAux k) (notMem_ziminWordAux_vars k)] at h0
        simpa [vx] using h0)
    rw [hu_split, ih u₁ fun v ↦ (h3 v).1, ih u₂ fun v ↦ (h3 v).2]
    rfl

/-- Every Zimin word `z_n` (`n : ℕ+`) is minimal for `B_2^1`. -/
theorem ziminWord_isMinimalWord_B21 (n : ℕ+) : IsMinimalWord B21 (ziminWord n) :=
  ziminWordAux_isMinimalWord_B21 (n.1 - 1)

/-- The six-letter word `xyxztz` is an isoterm for `B_2^1`. -/
theorem xyxztz_isIsoterm_B21 : IsIsoterm B21 xyxztzWord := by
  rw [← isMinimalWord_iff_isIsoterm]
  intro u hu
  have hz3 : IsMinimalWord B21 (ziminWord 3) := ziminWord_isMinimalWord_B21 3
  let w_yztz : FreeSemigroup (Fin 4) := FreeSemigroup.ofList [1, 2, 3, 2] (by decide)
  have hiso_yztz : IsMinimalWord B21 w_yztz := by
    let s_sub : FreeSemigroup ℕ := FreeSemigroup.ofList [xVar 3, xVar 1, xVar 2, xVar 1] (by decide)
    have hsub : s_sub.IsSubword (ziminWord 3) :=
      (FreeSemigroup.isSubword_iff _ _).mpr ⟨[xVar 1, xVar 2, xVar 1], [], by decide⟩
    let f : ℕ → Fin 4 := fun a ↦ if a = xVar 3 then 1 else if a = xVar 1 then 2 else 3
    have hinj : Set.InjOn f (s_sub.vars : Set ℕ) := by
      intro a ha b hb hab
      have hw : s_sub.vars = {xVar 3, xVar 1, xVar 2} := by decide
      rw [hw] at ha hb
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [f, xVar_eq]
    have hmap : s_sub.map f = w_yztz :=
      FreeSemigroup.toList_injective (by simp [toList_map_eq, s_sub, w_yztz, f, xVar_eq])
    rw [← hmap]; exact (hz3.of_isSubword hsub).map_of_injOn hinj
  let w_xyxt : FreeSemigroup (Fin 4) := FreeSemigroup.ofList [0, 1, 0, 3] (by decide)
  have hiso_xyxt : IsMinimalWord B21 w_xyxt := by
    let p_sub : FreeSemigroup ℕ := FreeSemigroup.ofList [xVar 1, xVar 2, xVar 1, xVar 3] (by decide)
    have hsub : p_sub.IsSubword (ziminWord 3) :=
      (FreeSemigroup.isSubword_iff _ _).mpr ⟨[], [xVar 1, xVar 2, xVar 1], by decide⟩
    let g : ℕ → Fin 4 := fun a ↦ if a = xVar 1 then 0 else if a = xVar 2 then 1 else 3
    have hinj : Set.InjOn g (p_sub.vars : Set ℕ) := by
      intro a ha b hb hab
      have hw : p_sub.vars = {xVar 1, xVar 2, xVar 3} := by decide
      rw [hw] at ha hb
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [g, xVar_eq]
    have hmap : p_sub.map g = w_xyxt :=
      FreeSemigroup.toList_injective (by simp [toList_map_eq, p_sub, w_xyxt, g, xVar_eq])
    rw [← hmap]; exact (hz3.of_isSubword hsub).map_of_injOn hinj
  have hux : u.toList.filter (fun a ↦ decide (a ∈ ({1, 2, 3} : Set (Fin 4)))) = [1, 2, 3, 2] := by
    let Lx : Set (Fin 4) := {1, 2, 3}
    have hwLx : deleteVars Lx xyxztzWord = w_yztz.toFreeMonoid := by
      rw [← FreeMonoid.ofList_toList (deleteVars Lx xyxztzWord),
        ← FreeMonoid.ofList_toList w_yztz.toFreeMonoid]
      congr 1
      rw [toList_deleteVars, toList_toFreeMonoid_eq, toList_xyxztzWord]
      simp [w_yztz, Lx]
    rcases deleteVars_absorb_of_absorb Lx hu hwLx with ⟨u', hu', habs'⟩ | ⟨_, hemp⟩
    · have hu'_eq := hiso_yztz u' habs'
      subst hu'_eq
      have hlist := congrArg FreeMonoid.toList hu'
      rw [toList_deleteVars, toList_toFreeMonoid_eq] at hlist
      exact (List.filter_congr fun a _ ↦ by
        by_cases ha : a ∈ ({1, 2, 3} : Set (Fin 4)) <;> simp [ha, Lx]).trans hlist
    · exfalso; have hc := hemp ![B21.one, B21.a, B21.one, B21.one]; revert hc; decide
  have huz : u.toList.filter (fun a ↦ decide (a ∈ ({0, 1, 3} : Set (Fin 4)))) = [0, 1, 0, 3] := by
    let Lz : Set (Fin 4) := {0, 1, 3}
    have hwLz : deleteVars Lz xyxztzWord = w_xyxt.toFreeMonoid := by
      rw [← FreeMonoid.ofList_toList (deleteVars Lz xyxztzWord),
        ← FreeMonoid.ofList_toList w_xyxt.toFreeMonoid]
      congr 1
      rw [toList_deleteVars, toList_toFreeMonoid_eq, toList_xyxztzWord]
      simp [w_xyxt, Lz]
    rcases deleteVars_absorb_of_absorb Lz hu hwLz with ⟨u', hu', habs'⟩ | ⟨_, hemp⟩
    · have hu'_eq := hiso_xyxt u' habs'
      subst hu'_eq
      have hlist := congrArg FreeMonoid.toList hu'
      rw [toList_deleteVars, toList_toFreeMonoid_eq] at hlist
      exact (List.filter_congr fun a _ ↦ by
        by_cases ha : a ∈ ({0, 1, 3} : Set (Fin 4)) <;> simp [ha, Lz]).trans hlist
    · exfalso; have hc := hemp ![B21.one, B21.a, B21.one, B21.one]; revert hc; decide
  have hlen_u : u.toList.length = 6 := by
    have h0 : u.toList.count 0 = 2 := by
      have hc := congrArg (List.count (0 : Fin 4)) huz
      rw [List.count_filter] at hc
      · simpa using hc
      · simp
    have hpart := List.length_eq_length_filter_add
      (fun a : Fin 4 ↦ decide (a ∈ ({1, 2, 3} : Set (Fin 4)))) (l := u.toList)
    have hrest : u.toList.filter (fun a : Fin 4 ↦ !decide (a ∈ ({1, 2, 3} : Set (Fin 4)))) =
        u.toList.filter (fun a : Fin 4 ↦ decide (a = 0)) :=
      List.filter_congr fun a _ ↦ by fin_cases a <;> rfl
    rw [hux, hrest, ← List.countP_eq_length_filter] at hpart
    have hcp : u.toList.countP (fun a : Fin 4 ↦ decide (a = 0)) = u.toList.count 0 := by
      rw [List.count_eq_countP]; congr 1
    rw [hcp, h0] at hpart
    simp only [FreeSemigroup.length_toList, List.length_cons, List.length_nil] at hpart
    exact hpart
  have hcases : u.toList = [0, 1, 0, 2, 3, 2] ∨ u.toList = [0, 1, 2, 0, 3, 2] := by
    match hm_eq : u.toList with
    | [a, b, c, d, e, f] =>
      rw [hm_eq] at hux huz
      have hstep : ∀ x : Fin 4,
          (decide (x ∈ ({1, 2, 3} : Set (Fin 4))) = (x != 0)) ∧
          (decide (x ∈ ({0, 1, 3} : Set (Fin 4))) = (x != 2)) := by
        intro x; fin_cases x <;> decide
      have hux' : [a, b, c, d, e, f].filter (· != 0) = [1, 2, 3, 2] :=
        (List.filter_congr fun x _ ↦ (hstep x).1.symm).trans hux
      have huz' : [a, b, c, d, e, f].filter (· != 2) = [0, 1, 0, 3] :=
        (List.filter_congr fun x _ ↦ (hstep x).2.symm).trans huz
      have hdec : ∀ a b c d e f : Fin 4,
          [a, b, c, d, e, f].filter (· != 0) = [1, 2, 3, 2] →
          [a, b, c, d, e, f].filter (· != 2) = [0, 1, 0, 3] →
          [a, b, c, d, e, f] = [0, 1, 0, 2, 3, 2] ∨ [a, b, c, d, e, f] = [0, 1, 2, 0, 3, 2] := by
        decide
      exact hdec a b c d e f hux' huz'
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [hm_eq] at hlen_u
  rcases hcases with hok | hbad
  · exact FreeSemigroup.toList_injective (hok.trans toList_xyxztzWord.symm)
  · exfalso
    have hψ := hu ![B21.a, B21.b, B21.b, B21.a]
    have hu_bad : u = FreeSemigroup.ofList [0, 1, 2, 0, 3, 2] (by decide) :=
      FreeSemigroup.toList_injective hbad
    rw [hu_bad, xyxztzWord_def] at hψ; revert hψ; decide

/-- **Corollary 3.6**: every test word `w_n` (`n : ℕ+`) is an isoterm for
`B_2^1`. -/
theorem wWord_isIsoterm_B21 (n : ℕ+) : IsIsoterm B21 (wWord n) :=
  isIsoterm_wWord_of_xyxztz (bundled_M2_mem_variety_of_emb m2EmbB21) xyxztz_isIsoterm_B21 n

end ZiminWordsB21

end Papers.arxiv_2601_07116
