module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.lipics_itcs_2026_49.Straightening
public import Papers.lipics_itcs_2026_49.Substitution
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal

/-!
# Standard Bideterminant Basis (Corollary 19) and Determinantal Ideal Basis (Proposition 20)

This file proves the linear independence and determinantal ideal characterizations of Sections 2.2
and 3.1:
* Iterated upper-triangular substitution coefficient extraction (`coeff_iterElem_left`,
  `coeff_iterElem_right`, `coeff_iterElem_full`), matching `subCountList` lexicographically.
* **Corollary 19** (`corollary_19_standard_bideterminant_linearIndependent`,
  `standardBideterminantBasis`): standard bideterminants form an `R`-module basis of `R[X]` over
  any commutative ring `R`.
* **Proposition 20** (`proposition_20_determinantalIdeal_span`): the determinantal ideal `I_r` is
  spanned over `R` by the standard bideterminants whose first row has length at least `r`.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial

/-! ### Iterated elementary substitutions and variable avoidance -/

/-- Left product of elementary matrices along a list `ps` of pairs `(i, j)`. -/
@[expose] def elemProdLeft {A : Type*} [CommRing A] {n : ℕ}
    (ps : List (Fin n × Fin n)) (lam : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A :=
  match ps with
  | [] => 1
  | p :: ps => elemMatrix p.1 p.2 (lam p) * elemProdLeft ps lam

@[simp] lemma elemProdLeft_nil {A : Type*} [CommRing A] {n : ℕ} (lam : Fin n × Fin n → A) :
    elemProdLeft [] lam = 1 := rfl

@[simp] lemma elemProdLeft_cons {A : Type*} [CommRing A] {n : ℕ} (p : Fin n × Fin n)
    (ps : List (Fin n × Fin n)) (lam : Fin n × Fin n → A) :
    elemProdLeft (p :: ps) lam = elemMatrix p.1 p.2 (lam p) * elemProdLeft ps lam := rfl

/-- Right product (transpose of `elemProdLeft`) of elementary matrices along `qs`. -/
@[expose] def elemProdRight {A : Type*} [CommRing A] {m : ℕ}
    (qs : List (Fin m × Fin m)) (xi : Fin m × Fin m → A) : Matrix (Fin m) (Fin m) A :=
  Matrix.transpose (elemProdLeft qs xi)

lemma elemProdRight_eq {A : Type*} [CommRing A] {m : ℕ}
    (qs : List (Fin m × Fin m)) (xi : Fin m × Fin m → A) :
    elemProdRight qs xi = Matrix.transpose (elemProdLeft qs xi) := rfl

lemma elemProdRight_nil {A : Type*} [CommRing A] {m : ℕ} (xi : Fin m × Fin m → A) :
    elemProdRight [] xi = 1 := by
  simp [elemProdRight, elemProdLeft]

lemma elemProdRight_cons {A : Type*} [CommRing A] {m : ℕ} (q : Fin m × Fin m)
    (qs : List (Fin m × Fin m)) (xi : Fin m × Fin m → A) :
    elemProdRight (q :: qs) xi =
      elemProdRight qs xi * Matrix.transpose (elemMatrix q.1 q.2 (xi q)) := by
  simp [elemProdRight, elemProdLeft, Matrix.transpose_mul]

/-- Monomial exponent vector on `ι` formed by matching `ps` with counts `hs`. -/
@[expose] noncomputable def pairExp {ι : Type*} (ps : List ι) (hs : List ℕ) : ι →₀ ℕ :=
  (List.zipWith Finsupp.single ps hs).sum

lemma pairExp_eq {ι : Type*} (ps : List ι) (hs : List ℕ) :
    pairExp ps hs = (List.zipWith Finsupp.single ps hs).sum := rfl

@[simp] lemma pairExp_nil_left {ι : Type*} (hs : List ℕ) :
    pairExp ([] : List ι) hs = 0 := by
  simp [pairExp]

@[simp] lemma pairExp_nil_right {ι : Type*} (ps : List ι) :
    pairExp ps ([] : List ℕ) = 0 := by
  simp [pairExp]

lemma pairExp_cons {ι : Type*} (p : ι) (ps : List ι) (h : ℕ) (hs : List ℕ) :
    pairExp (p :: ps) (h :: hs) = Finsupp.single p h + pairExp ps hs := by
  simp [pairExp, List.zipWith_cons_cons, List.sum_cons]

lemma pairExp_apply_of_not_mem {ι : Type*} {ps : List ι} {hs : List ℕ}
    {q : ι} (hq : q ∉ ps) : pairExp ps hs q = 0 := by
  classical
  induction ps generalizing hs with
  | nil => simp [pairExp]
  | cons p ps ih =>
    cases hs with
    | nil => simp [pairExp]
    | cons k ks =>
      rw [pairExp_cons, Finsupp.add_apply, Finsupp.single_apply]
      simp only [List.mem_cons, not_or] at hq
      simp [Ne.symm hq.1, ih hq.2]

lemma pairExp_apply_self {ι : Type*} (p : ι) (ps : List ι) (hp : p ∉ ps)
    (k : ℕ) (ks : List ℕ) : pairExp (p :: ps) (k :: ks) p = k := by
  classical
  rw [pairExp_cons, Finsupp.add_apply, Finsupp.single_eq_same, pairExp_apply_of_not_mem hp,
    add_zero]

/-- List-level lexicographic `≤` on lists of equal length. -/
@[expose] def listLexLe : List ℕ → List ℕ → Prop
  | [], [] => True
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLe as bs)
  | _, _ => False

lemma listLexLe_refl (l : List ℕ) : listLexLe l l := by
  induction l with
  | nil => trivial
  | cons a as ih => exact Or.inr ⟨rfl, ih⟩

lemma listLexLe_total : ∀ (a b : List ℕ), a.length = b.length → listLexLe a b ∨ listLexLe b a
  | [], [], _ => Or.inl trivial
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl (Or.inl hab)
    · rcases listLexLe_total as bs hlen with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inr (Or.inl hab)

lemma listLexLe_trans : ∀ {a b c : List ℕ},
    listLexLe a b → listLexLe b c → listLexLe a c
  | [], [], [], _, _ => trivial
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    rcases h1 with ha | ⟨rfl, h1⟩ <;> rcases h2 with hb | ⟨rfl, h2⟩
    · exact Or.inl (lt_trans ha hb)
    · exact Or.inl ha
    · exact Or.inl hb
    · exact Or.inr ⟨rfl, listLexLe_trans h1 h2⟩

lemma listLexLe_append_iff {a₁ b₁ a₂ b₂ : List ℕ} (hl : a₁.length = b₁.length) :
    listLexLe (a₁ ++ a₂) (b₁ ++ b₂) ↔
      listLexLe a₁ b₁ ∧ (a₁ = b₁ → listLexLe a₂ b₂) := by
  induction a₁ generalizing b₁ with
  | nil =>
    cases b₁ with
    | nil => simp [listLexLe]
    | cons _ _ => simp at hl
  | cons a as ih =>
    cases b₁ with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.cons_append, listLexLe, List.cons.injEq]
      constructor
      · rintro (hlt | ⟨rfl, htl⟩)
        · exact ⟨Or.inl hlt, fun h ↦ absurd h.1 (ne_of_lt hlt)⟩
        · obtain ⟨hl1, hl2⟩ := (ih hl).1 htl
          exact ⟨Or.inr ⟨rfl, hl1⟩, fun h ↦ hl2 h.2⟩
      · rintro ⟨hlt | ⟨rfl, hl1⟩, h2⟩
        · exact Or.inl hlt
        · refine Or.inr ⟨rfl, (ih hl).2 ⟨hl1, fun ha ↦ h2 ⟨rfl, ha⟩⟩⟩

lemma exists_max_listLexLe {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → List ℕ)
    (L : ℕ) (hlen : ∀ a ∈ s, (f a).length = L) :
    ∃ a₀ ∈ s, ∀ a ∈ s, listLexLe (f a) (f a₀) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert x s' _ ih =>
    by_cases hne : s'.Nonempty
    · obtain ⟨y, hy, hmax⟩ := ih hne (fun a ha ↦ hlen a (Finset.mem_insert_of_mem ha))
      rcases listLexLe_total (f x) (f y)
          ((hlen x (Finset.mem_insert_self _ _)).trans
            (hlen y (Finset.mem_insert_of_mem hy)).symm) with hxy | hyx
      · refine ⟨y, Finset.mem_insert_of_mem hy, fun a ha ↦ ?_⟩
        rw [Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact hxy
        · exact hmax a ha
      · refine ⟨x, Finset.mem_insert_self _ _, fun a ha ↦ ?_⟩
        rw [Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact listLexLe_refl _
        · exact listLexLe_trans (hmax a ha) hyx
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨x, Finset.mem_insert_self _ _, fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha
        subst ha
        exact listLexLe_refl _⟩

/-- Polynomial avoids variable `x`. -/
@[expose] def AvoidVar {σ B : Type*} [CommSemiring B] (x : σ) (f : MvPolynomial σ B) : Prop :=
  ∀ e ∈ f.support, e x = 0

lemma avoidVar_zero {σ B : Type*} [CommRing B] (x : σ) : AvoidVar x (0 : MvPolynomial σ B) := by
  intro e he; simp at he

lemma avoidVar_C {σ B : Type*} [CommRing B] (x : σ) (b : B) :
    AvoidVar x (MvPolynomial.C b : MvPolynomial σ B) := by
  classical
  intro e he
  have hc := MvPolynomial.mem_support_iff.1 he
  rw [MvPolynomial.coeff_C] at hc
  split_ifs at hc with h0
  · subst h0; rfl
  · exact absurd rfl hc

lemma avoidVar_X {σ B : Type*} [CommRing B] {x y : σ} (h : y ≠ x) :
    AvoidVar x (MvPolynomial.X y : MvPolynomial σ B) := by
  classical
  intro e he
  have hc := MvPolynomial.mem_support_iff.1 he
  rw [MvPolynomial.coeff_X] at hc
  split_ifs at hc with h0
  · subst h0; exact Finsupp.single_eq_of_ne h.symm
  · exact absurd rfl hc

lemma avoidVar_add {σ B : Type*} [CommRing B] {x : σ} {f g : MvPolynomial σ B}
    (hf : AvoidVar x f) (hg : AvoidVar x g) : AvoidVar x (f + g) := by
  classical
  intro e he
  rcases Finset.mem_union.1 (MvPolynomial.support_add he) with h | h
  · exact hf e h
  · exact hg e h

lemma avoidVar_mul {σ B : Type*} [CommRing B] {x : σ} {f g : MvPolynomial σ B}
    (hf : AvoidVar x f) (hg : AvoidVar x g) : AvoidVar x (f * g) := by
  classical
  intro e he
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ he)
  simp [hf e₁ he₁, hg e₂ he₂]

lemma avoidVar_sum {σ B ι : Type*} [CommRing B] {x : σ} (s : Finset ι)
    (f : ι → MvPolynomial σ B) (hf : ∀ i ∈ s, AvoidVar x (f i)) :
    AvoidVar x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avoidVar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact avoidVar_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma avoidVar_prod {σ B ι : Type*} [CommRing B] {x : σ} (s : Finset ι)
    (f : ι → MvPolynomial σ B) (hf : ∀ i ∈ s, AvoidVar x (f i)) :
    AvoidVar x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using avoidVar_C x (1 : B)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact avoidVar_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma avoidVar_det {σ B : Type*} [CommRing B] {k : ℕ} {x : σ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial σ B)) (hM : ∀ i j, AvoidVar x (M i j)) :
    AvoidVar x M.det := by
  rw [Matrix.det_apply]
  refine avoidVar_sum Finset.univ _ fun π _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : B →+* _)]
  exact avoidVar_mul (avoidVar_C x _)
    (avoidVar_prod Finset.univ _ fun i _ ↦ hM (π i) i)

private lemma coeff_X_pow_mul_avoid {σ B : Type*} [CommRing B] (x : σ) (k : ℕ)
    (g : MvPolynomial σ B) (hg : AvoidVar x g) (e_tot : σ →₀ ℕ) :
    (MvPolynomial.X x ^ k * g).coeff e_tot =
      if k = e_tot x then g.coeff (e_tot - Finsupp.single x k) else 0 := by
  classical
  conv_lhs => rw [g.as_sum, Finset.mul_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ e ∈ g.support,
      (MvPolynomial.X x ^ k * MvPolynomial.monomial e (g.coeff e)).coeff e_tot =
        if e = e_tot - Finsupp.single x k ∧ k = e_tot x then g.coeff e else 0 := by
    intro e he
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial]
    have hex : e x = 0 := hg e he
    by_cases h : Finsupp.single x k + e = e_tot
    · have hkx : k = e_tot x := by
        have := congrArg (fun f : σ →₀ ℕ ↦ f x) h
        simpa [hex] using this
      have hee : e = e_tot - Finsupp.single x k := by
        ext y
        have hy := congrArg (fun f : σ →₀ ℕ ↦ f y) h
        simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hy ⊢
        omega
      simp [hkx, hee]
    · have hn : ¬ (e = e_tot - Finsupp.single x k ∧ k = e_tot x) := by
        rintro ⟨rfl, hkx⟩
        apply h
        ext y
        by_cases hy : y = x
        · subst hy; simp [hkx]
        · simp [Ne.symm hy]
      simp [h, hn]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k = e_tot x
  · subst hk
    simp only [and_true, ↓reduceIte]
    by_cases hmem : e_tot - Finsupp.single x (e_tot x) ∈ g.support
    · rw [Finset.sum_eq_single (e_tot - Finsupp.single x (e_tot x))
        (fun e _ hne ↦ by simp [hne]) (fun h ↦ absurd hmem h)]
      simp
    · rw [Finset.sum_eq_zero fun e he ↦ by
        simp [show e ≠ e_tot - Finsupp.single x (e_tot x) from fun heq ↦ hmem (heq ▸ he)]]
      exact (MvPolynomial.notMem_support_iff.1 hmem).symm
  · simp [hk]

private lemma avoidVar_elemProdLeft {B : Type*} [CommRing B] {n m : ℕ}
    (ps : List (Fin n × Fin n)) (p₀ : Fin n × Fin n) (hp₀ : p₀ ∉ ps) (i j : Fin n) :
    AvoidVar (Sum.inl p₀ : (Fin n × Fin n) ⊕ (Fin m × Fin m))
      ((elemProdLeft ps fun p ↦ (MvPolynomial.X (Sum.inl p) :
        MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) B)) i j) := by
  induction ps generalizing i j with
  | nil =>
    by_cases hij : i = j
    · subst hij; simpa [elemProdLeft] using avoidVar_C _ (1 : B)
    · simp [elemProdLeft, Matrix.one_apply_ne hij, avoidVar_zero]
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at hp₀
    rw [elemProdLeft, elemMatrix_mul_apply]
    split_ifs
    · refine avoidVar_add (ih hp₀.2 _ _) (avoidVar_mul ?_ (ih hp₀.2 _ _))
      exact avoidVar_X (fun h ↦ hp₀.1 (Sum.inl.inj h).symm)
    · exact ih hp₀.2 _ _

private lemma avoidVar_elemProdRight_inl {B : Type*} [CommRing B] {n m : ℕ}
    (qs : List (Fin m × Fin m)) (p₀ : Fin n × Fin n) (i j : Fin m) :
    AvoidVar (Sum.inl p₀ : (Fin n × Fin n) ⊕ (Fin m × Fin m))
      ((elemProdRight qs fun q ↦ (MvPolynomial.X (Sum.inr q) :
        MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) B)) i j) := by
  induction qs generalizing i j with
  | nil =>
    by_cases hij : i = j
    · subst hij; simpa [elemProdRight, elemProdLeft] using avoidVar_C _ (1 : B)
    · simp [elemProdRight, elemProdLeft, Matrix.one_apply_ne (Ne.symm hij), avoidVar_zero]
  | cons q qs ih =>
    rw [elemProdRight_cons, mul_elemMatrix_transpose_apply]
    split_ifs
    · refine avoidVar_add (ih _ _) (avoidVar_mul (avoidVar_X (by simp)) (ih _ _))
    · exact ih _ _

private lemma avoidVar_elemProdRight_inr {B : Type*} [CommRing B] {n m : ℕ}
    (qs : List (Fin m × Fin m)) (q₀ : Fin m × Fin m) (hq₀ : q₀ ∉ qs) (i j : Fin m) :
    AvoidVar (Sum.inr q₀ : (Fin n × Fin n) ⊕ (Fin m × Fin m))
      ((elemProdRight qs fun q ↦ (MvPolynomial.X (Sum.inr q) :
        MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) B)) i j) := by
  induction qs generalizing i j with
  | nil =>
    by_cases hij : i = j
    · subst hij; simpa [elemProdRight, elemProdLeft] using avoidVar_C _ (1 : B)
    · simp [elemProdRight, elemProdLeft, Matrix.one_apply_ne (Ne.symm hij), avoidVar_zero]
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hq₀
    rw [elemProdRight_cons, mul_elemMatrix_transpose_apply]
    split_ifs
    · refine avoidVar_add (ih hq₀.2 _ _)
        (avoidVar_mul (avoidVar_X (fun h ↦ hq₀.1 (Sum.inr.inj h).symm)) (ih hq₀.2 _ _))
    · exact ih hq₀.2 _ _

/-- Product of minors evaluated at a matrix `M`. -/
@[expose] noncomputable def bideProd {A : Type*} [CommRing A] {σ : YoungDiagram} {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) A) (S : Tableau σ n) (T : Tableau σ m) : A :=
  ∏ a ∈ Finset.range (σ.colLen 0), (M.submatrix (S.row a) (T.row a)).det

lemma bideProd_eq {A : Type*} [CommRing A] {σ : YoungDiagram} {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) A) (S : Tableau σ n) (T : Tableau σ m) :
    bideProd M S T = ∏ a ∈ Finset.range (σ.colLen 0), (M.submatrix (S.row a) (T.row a)).det := rfl

private lemma coeff_iterElem_left {R₀ : Type*} [CommRing R₀] {n m : ℕ} {σ : YoungDiagram} :
    ∀ (todo done : List (Fin n × Fin n)),
      done.reverse ++ todo = orderedPairs n →
      ∀ (S : Tableau σ n) (T : Tableau σ m)
        (B : Matrix (Fin n) (Fin m) (MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) R₀)),
        S.IsConjSemistandard → IterSubInv done S →
        (∀ p ∈ todo, ∀ a b,
          AvoidVar (Sum.inl p : (Fin n × Fin n) ⊕ (Fin m × Fin m)) (B a b)) →
        ∀ (hs : List ℕ) (e_rem : ((Fin n × Fin n) ⊕ (Fin m × Fin m)) →₀ ℕ),
          hs.length = todo.length →
          listLexLe (subCountList todo S) hs →
          (∀ p ∈ todo, e_rem (Sum.inl p) = 0) →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            (bideProd (elemProdLeft todo (fun p ↦ MvPolynomial.X (Sum.inl p)) * B) S T).coeff
              (pairExp (todo.map Sum.inl) hs + e_rem) =
            if subCountList todo S = hs then
              (ε : R₀) * (bideProd B (applySubList todo S) T).coeff e_rem
            else 0
  | [], done, _, S, T, B, _, _, _, hs, e_rem, hlen, _, _ => by
    cases hs with
    | nil =>
      refine ⟨1, Or.inl rfl, ?_⟩
      simp [elemProdLeft, applySubList, subCountList, pairExp]
    | cons _ _ => simp at hlen
  | p :: ps, done, hsp, S, T, B, hS, hinv, hB, hs, e_rem, hlen, hlex, hrem => by
    cases hs with
    | nil => simp at hlen
    | cons k ks =>
      have hp_mem : p ∈ orderedPairs n := by
        rw [← hsp]; exact List.mem_append_right _ List.mem_cons_self
      have hp_lt : p.1 < p.2 := mem_orderedPairs.1 hp_mem
      have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
      have hp_notin : p ∉ ps := by
        have hnd : (p :: ps).Nodup :=
          ((hsp ▸ nodup_orderedPairs n).sublist (List.sublist_append_right _ _))
        exact (List.nodup_cons.1 hnd).1
      have hsub_ne : (Sum.inl p : (Fin n × Fin n) ⊕ (Fin m × Fin m)) ∉ ps.map Sum.inl := by
        simp only [List.mem_map, Sum.inl.injEq, exists_eq_right]
        exact hp_notin
      have he_val : ((pairExp ((p :: ps).map Sum.inl) (k :: ks) + e_rem :
          ((Fin n × Fin n) ⊕ (Fin m × Fin m)) →₀ ℕ)) (Sum.inl p) = k := by
        rw [Finsupp.add_apply, List.map_cons, pairExp_apply_self _ _ hsub_ne,
          hrem p List.mem_cons_self, add_zero]
      have he_sub : (pairExp ((p :: ps).map Sum.inl) (k :: ks) + e_rem) -
          Finsupp.single (Sum.inl p) k = pairExp (ps.map Sum.inl) ks + e_rem := by
        ext y
        simp only [List.map_cons, pairExp_cons, Finsupp.tsub_apply, Finsupp.add_apply]
        omega
      let M_ps := elemProdLeft ps (fun q ↦ (MvPolynomial.X (Sum.inl q) :
        MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) R₀))
      have hM_avoid : ∀ a b,
          AvoidVar (Sum.inl p : (Fin n × Fin n) ⊕ (Fin m × Fin m)) ((M_ps * B) a b) := by
        intro a b
        rw [Matrix.mul_apply]
        refine avoidVar_sum Finset.univ _ fun c _ ↦ avoidVar_mul ?_ ?_
        · exact avoidVar_elemProdLeft ps p hp_notin a c
        · exact hB p List.mem_cons_self c b
      have hbide_avoid : ∀ U : Finset ℕ,
          AvoidVar (Sum.inl p : (Fin n × Fin n) ⊕ (Fin m × Fin m))
            (bideProd (M_ps * B) (partialSub p.1 p.2 U S) T) := by
        intro U
        refine avoidVar_prod (Finset.range (σ.colLen 0)) _ fun a _ ↦ avoidVar_det _ fun i j ↦ ?_
        exact hM_avoid _ _
      have hexpand : bideProd (elemProdLeft (p :: ps) (fun q ↦ MvPolynomial.X (Sum.inl q)) * B)
          S T =
          MvPolynomial.X (Sum.inl p) ^ (subCount p.1 p.2 S) *
            (MvPolynomial.C ((partialSubSign p.1 p.2 (replacedRows p.1 p.2 S) S : ℤ) : R₀) *
              bideProd (M_ps * B) (subOp p.1 p.2 S) T) +
          ∑ U ∈ (replacedRows p.1 p.2 S).powerset.erase (replacedRows p.1 p.2 S),
            MvPolynomial.X (Sum.inl p) ^ U.card *
              (MvPolynomial.C ((partialSubSign p.1 p.2 U S : ℤ) : R₀) *
                bideProd (M_ps * B) (partialSub p.1 p.2 U S) T) := by
        simp only [bideProd, elemProdLeft, Matrix.mul_assoc, M_ps, map_intCast]
        exact lemma_34_elemMatrix_left hp_ne (MvPolynomial.X (Sum.inl p)) (M_ps * B) hS.1 T
      have hdone_all : ∀ a b : Fin n, a < b → pairLexLt (a, b) p → (a, b) ∈ done := by
        intro a b hab hlt
        have hpw : (done.reverse ++ (p :: ps)).Pairwise pairLexLt :=
          hsp ▸ pairwise_orderedPairs n
        have hmem : (a, b) ∈ done.reverse ++ (p :: ps) := by
          rw [hsp]; exact mem_orderedPairs.2 hab
        rcases List.mem_append.1 hmem with hL | hR
        · exact List.mem_reverse.1 hL
        · simp only [List.mem_cons] at hR
          rcases hR with rfl | htail
          · exact absurd hlt (pairLexLt_irrefl _)
          · exact absurd (pairLexLt_trans hlt
              ((List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 (a, b) htail))
              (pairLexLt_irrefl _)
      have hpw : (done.reverse ++ (p :: ps)).Pairwise pairLexLt := hsp ▸ pairwise_orderedPairs n
      have hpre : ∀ q ∈ done, pairLexLt q p := fun q hq ↦
        (List.pairwise_append.1 hpw).2.2 q (List.mem_reverse.2 hq) p List.mem_cons_self
      have hprev : ∀ a : Fin n, a < p.1 → (a, p.2) ∈ done :=
        fun a ha ↦ hdone_all a p.2 (lt_trans ha hp_lt) (Or.inl ha)
      have hhyp : SubOpHyp p.1 p.2 S := subOpHyp_of_iterSubInv hdone_all hinv
      have hS' : (subOp p.1 p.2 S).IsConjSemistandard := isConjSemistandard_subOp hp_lt hS hhyp
      have hinv' : IterSubInv (p :: done) (subOp p.1 p.2 S) :=
        iterSubInv_step hp_lt hpre hprev hS.1 hinv
      have hsp' : (p :: done).reverse ++ ps = orderedPairs n := by
        simpa [List.reverse_cons, List.append_assoc] using hsp
      have hk_ge : subCount p.1 p.2 S ≤ k := by
        rw [subCountList_cons] at hlex
        dsimp only [listLexLe] at hlex
        rcases hlex with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      have hsum_zero : (∑ U ∈ (replacedRows p.1 p.2 S).powerset.erase (replacedRows p.1 p.2 S),
          MvPolynomial.X (Sum.inl p) ^ U.card *
            (MvPolynomial.C ((partialSubSign p.1 p.2 U S : ℤ) : R₀) *
              bideProd (M_ps * B) (partialSub p.1 p.2 U S) T)).coeff
            (pairExp ((p :: ps).map Sum.inl) (k :: ks) + e_rem) = 0 := by
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        have hUss : U ⊂ replacedRows p.1 p.2 S :=
          Finset.ssubset_iff_subset_ne.2
            ⟨Finset.mem_powerset.1 (Finset.mem_of_mem_erase hU), (Finset.mem_erase.1 hU).1⟩
        have hUlt : U.card < k := lt_of_lt_of_le (Finset.card_lt_card hUss) hk_ge
        have hav : AvoidVar (Sum.inl p : (Fin n × Fin n) ⊕ (Fin m × Fin m))
            (MvPolynomial.C ((partialSubSign p.1 p.2 U S : ℤ) : R₀) *
              bideProd (M_ps * B) (partialSub p.1 p.2 U S) T) :=
          avoidVar_mul (avoidVar_C _ _) (hbide_avoid U)
        rw [coeff_X_pow_mul_avoid _ _ _ hav, he_val]
        simp [ne_of_lt hUlt]
      have hlead_av : AvoidVar (Sum.inl p : (Fin n × Fin n) ⊕ (Fin m × Fin m))
          (MvPolynomial.C ((partialSubSign p.1 p.2 (replacedRows p.1 p.2 S) S : ℤ) : R₀) *
            bideProd (M_ps * B) (subOp p.1 p.2 S) T) := by
        have h0 := hbide_avoid (replacedRows p.1 p.2 S)
        rw [partialSub_replacedRows] at h0
        exact avoidVar_mul (avoidVar_C _ _) h0
      rcases eq_or_lt_of_le hk_ge with hkeq | hklt
      · have htl_lex : listLexLe (subCountList ps (subOp p.1 p.2 S)) ks := by
          rw [subCountList_cons] at hlex
          dsimp only [listLexLe] at hlex
          rcases hlex with hlt | ⟨_, htl⟩
          · exact absurd hkeq (ne_of_lt hlt)
          · exact htl
        obtain ⟨ε₂, hε₂, hih⟩ := coeff_iterElem_left ps (p :: done) hsp' (subOp p.1 p.2 S) T B
          hS' hinv' (fun q hq ↦ hB q (List.mem_cons_of_mem p hq)) ks e_rem
          (by simpa using hlen) htl_lex (fun q hq ↦ hrem q (List.mem_cons_of_mem p hq))
        let ε₁ := partialSubSign p.1 p.2 (replacedRows p.1 p.2 S) S
        refine ⟨ε₁ * ε₂, ?_, ?_⟩
        · rcases partialSubSign_eq_one_or_neg_one p.1 p.2 (replacedRows p.1 p.2 S) S with
            h1 | h1 <;> rcases hε₂ with rfl | rfl <;> simp [ε₁, h1]
        · rw [hexpand, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hsum_zero,
            add_zero, coeff_X_pow_mul_avoid _ _ _ hlead_av, he_val]
          simp only [hkeq, ↓reduceIte]
          rw [he_sub, MvPolynomial.coeff_C_mul]
          dsimp only [M_ps]
          rw [hih]
          simp only [subCountList_cons, applySubList_cons, List.cons.injEq, hkeq, true_and, ε₁]
          split_ifs <;> simp [Int.cast_mul, mul_assoc]
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hexpand, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hsum_zero,
          add_zero, coeff_X_pow_mul_avoid _ _ _ hlead_av, he_val]
        simp [ne_of_lt hklt]

private lemma coeff_iterElem_right {R₀ : Type*} [CommRing R₀] {n m : ℕ} {σ : YoungDiagram} :
    ∀ (todo done : List (Fin m × Fin m)),
      done.reverse ++ todo = orderedPairs m →
      ∀ (S : Tableau σ n) (T : Tableau σ m)
        (B : Matrix (Fin n) (Fin m) (MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) R₀)),
        T.IsConjSemistandard → IterSubInv done T →
        (∀ q ∈ todo, ∀ a b,
          AvoidVar (Sum.inr q : (Fin n × Fin n) ⊕ (Fin m × Fin m)) (B a b)) →
        ∀ (hs : List ℕ) (e_rem : ((Fin n × Fin n) ⊕ (Fin m × Fin m)) →₀ ℕ),
          hs.length = todo.length →
          listLexLe (subCountList todo T) hs →
          (∀ q ∈ todo, e_rem (Sum.inr q) = 0) →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            (bideProd (B * elemProdRight todo (fun q ↦ MvPolynomial.X (Sum.inr q))) S T).coeff
              (pairExp (todo.map Sum.inr) hs + e_rem) =
            if subCountList todo T = hs then
              (ε : R₀) * (bideProd B S (applySubList todo T)).coeff e_rem
            else 0
  | [], done, _, S, T, B, _, _, _, hs, e_rem, hlen, _, _ => by
    cases hs with
    | nil =>
      refine ⟨1, Or.inl rfl, ?_⟩
      simp [elemProdRight_nil, applySubList, subCountList, pairExp]
    | cons _ _ => simp at hlen
  | q :: qs, done, hsp, S, T, B, hT, hinv, hB, hs, e_rem, hlen, hlex, hrem => by
    cases hs with
    | nil => simp at hlen
    | cons k ks =>
      have hq_mem : q ∈ orderedPairs m := by
        rw [← hsp]; exact List.mem_append_right _ List.mem_cons_self
      have hq_lt : q.1 < q.2 := mem_orderedPairs.1 hq_mem
      have hq_ne : q.1 ≠ q.2 := ne_of_lt hq_lt
      have hq_notin : q ∉ qs := by
        have hnd : (q :: qs).Nodup :=
          ((hsp ▸ nodup_orderedPairs m).sublist (List.sublist_append_right _ _))
        exact (List.nodup_cons.1 hnd).1
      have hsub_ne : (Sum.inr q : (Fin n × Fin n) ⊕ (Fin m × Fin m)) ∉ qs.map Sum.inr := by
        simp only [List.mem_map, Sum.inr.injEq, exists_eq_right]
        exact hq_notin
      have he_val : ((pairExp ((q :: qs).map Sum.inr) (k :: ks) + e_rem :
          ((Fin n × Fin n) ⊕ (Fin m × Fin m)) →₀ ℕ)) (Sum.inr q) = k := by
        rw [Finsupp.add_apply, List.map_cons, pairExp_apply_self _ _ hsub_ne,
          hrem q List.mem_cons_self, add_zero]
      have he_sub : (pairExp ((q :: qs).map Sum.inr) (k :: ks) + e_rem) -
          Finsupp.single (Sum.inr q) k = pairExp (qs.map Sum.inr) ks + e_rem := by
        ext y
        simp only [List.map_cons, pairExp_cons, Finsupp.tsub_apply, Finsupp.add_apply]
        omega
      let M_qs := elemProdRight qs (fun p ↦ (MvPolynomial.X (Sum.inr p) :
        MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) R₀))
      have hM_avoid : ∀ a b,
          AvoidVar (Sum.inr q : (Fin n × Fin n) ⊕ (Fin m × Fin m)) ((B * M_qs) a b) := by
        intro a b
        rw [Matrix.mul_apply]
        refine avoidVar_sum Finset.univ _ fun c _ ↦ avoidVar_mul ?_ ?_
        · exact hB q List.mem_cons_self a c
        · exact avoidVar_elemProdRight_inr qs q hq_notin c b
      have hbide_avoid : ∀ U : Finset ℕ,
          AvoidVar (Sum.inr q : (Fin n × Fin n) ⊕ (Fin m × Fin m))
            (bideProd (B * M_qs) S (partialSub q.1 q.2 U T)) := by
        intro U
        refine avoidVar_prod (Finset.range (σ.colLen 0)) _ fun a _ ↦ avoidVar_det _ fun i j ↦ ?_
        exact hM_avoid _ _
      have hexpand : bideProd (B * elemProdRight (q :: qs) (fun p ↦ MvPolynomial.X (Sum.inr p)))
          S T =
          MvPolynomial.X (Sum.inr q) ^ (subCount q.1 q.2 T) *
            (MvPolynomial.C ((partialSubSign q.1 q.2 (replacedRows q.1 q.2 T) T : ℤ) : R₀) *
              bideProd (B * M_qs) S (subOp q.1 q.2 T)) +
          ∑ U ∈ (replacedRows q.1 q.2 T).powerset.erase (replacedRows q.1 q.2 T),
            MvPolynomial.X (Sum.inr q) ^ U.card *
              (MvPolynomial.C ((partialSubSign q.1 q.2 U T : ℤ) : R₀) *
                bideProd (B * M_qs) S (partialSub q.1 q.2 U T)) := by
        simp only [bideProd, elemProdRight_cons, ← Matrix.mul_assoc, M_qs, map_intCast]
        exact lemma_34_elemMatrix_right hq_ne (MvPolynomial.X (Sum.inr q)) (B * M_qs) S hT.1
      have hdone_all : ∀ a b : Fin m, a < b → pairLexLt (a, b) q → (a, b) ∈ done := by
        intro a b hab hlt
        have hpw : (done.reverse ++ (q :: qs)).Pairwise pairLexLt :=
          hsp ▸ pairwise_orderedPairs m
        have hmem : (a, b) ∈ done.reverse ++ (q :: qs) := by
          rw [hsp]; exact mem_orderedPairs.2 hab
        rcases List.mem_append.1 hmem with hL | hR
        · exact List.mem_reverse.1 hL
        · simp only [List.mem_cons] at hR
          rcases hR with rfl | htail
          · exact absurd hlt (pairLexLt_irrefl _)
          · exact absurd (pairLexLt_trans hlt
              ((List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 (a, b) htail))
              (pairLexLt_irrefl _)
      have hpw : (done.reverse ++ (q :: qs)).Pairwise pairLexLt := hsp ▸ pairwise_orderedPairs m
      have hpre : ∀ p ∈ done, pairLexLt p q := fun p hp ↦
        (List.pairwise_append.1 hpw).2.2 p (List.mem_reverse.2 hp) q List.mem_cons_self
      have hprev : ∀ a : Fin m, a < q.1 → (a, q.2) ∈ done :=
        fun a ha ↦ hdone_all a q.2 (lt_trans ha hq_lt) (Or.inl ha)
      have hhyp : SubOpHyp q.1 q.2 T := subOpHyp_of_iterSubInv hdone_all hinv
      have hT' : (subOp q.1 q.2 T).IsConjSemistandard := isConjSemistandard_subOp hq_lt hT hhyp
      have hinv' : IterSubInv (q :: done) (subOp q.1 q.2 T) :=
        iterSubInv_step hq_lt hpre hprev hT.1 hinv
      have hsp' : (q :: done).reverse ++ qs = orderedPairs m := by
        simpa [List.reverse_cons, List.append_assoc] using hsp
      have hk_ge : subCount q.1 q.2 T ≤ k := by
        rw [subCountList_cons] at hlex
        dsimp only [listLexLe] at hlex
        rcases hlex with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      have hsum_zero : (∑ U ∈ (replacedRows q.1 q.2 T).powerset.erase (replacedRows q.1 q.2 T),
          MvPolynomial.X (Sum.inr q) ^ U.card *
            (MvPolynomial.C ((partialSubSign q.1 q.2 U T : ℤ) : R₀) *
              bideProd (B * M_qs) S (partialSub q.1 q.2 U T))).coeff
            (pairExp ((q :: qs).map Sum.inr) (k :: ks) + e_rem) = 0 := by
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        have hUss : U ⊂ replacedRows q.1 q.2 T :=
          Finset.ssubset_iff_subset_ne.2
            ⟨Finset.mem_powerset.1 (Finset.mem_of_mem_erase hU), (Finset.mem_erase.1 hU).1⟩
        have hUlt : U.card < k := lt_of_lt_of_le (Finset.card_lt_card hUss) hk_ge
        have hav : AvoidVar (Sum.inr q : (Fin n × Fin n) ⊕ (Fin m × Fin m))
            (MvPolynomial.C ((partialSubSign q.1 q.2 U T : ℤ) : R₀) *
              bideProd (B * M_qs) S (partialSub q.1 q.2 U T)) :=
          avoidVar_mul (avoidVar_C _ _) (hbide_avoid U)
        rw [coeff_X_pow_mul_avoid _ _ _ hav, he_val]
        simp [ne_of_lt hUlt]
      have hlead_av : AvoidVar (Sum.inr q : (Fin n × Fin n) ⊕ (Fin m × Fin m))
          (MvPolynomial.C ((partialSubSign q.1 q.2 (replacedRows q.1 q.2 T) T : ℤ) : R₀) *
            bideProd (B * M_qs) S (subOp q.1 q.2 T)) := by
        have h0 := hbide_avoid (replacedRows q.1 q.2 T)
        rw [partialSub_replacedRows] at h0
        exact avoidVar_mul (avoidVar_C _ _) h0
      rcases eq_or_lt_of_le hk_ge with hkeq | hklt
      · have htl_lex : listLexLe (subCountList qs (subOp q.1 q.2 T)) ks := by
          rw [subCountList_cons] at hlex
          dsimp only [listLexLe] at hlex
          rcases hlex with hlt | ⟨_, htl⟩
          · exact absurd hkeq (ne_of_lt hlt)
          · exact htl
        obtain ⟨ε₂, hε₂, hih⟩ := coeff_iterElem_right qs (q :: done) hsp' S (subOp q.1 q.2 T) B
          hT' hinv' (fun p hp ↦ hB p (List.mem_cons_of_mem q hp)) ks e_rem
          (by simpa using hlen) htl_lex (fun p hp ↦ hrem p (List.mem_cons_of_mem q hp))
        let ε₁ := partialSubSign q.1 q.2 (replacedRows q.1 q.2 T) T
        refine ⟨ε₁ * ε₂, ?_, ?_⟩
        · rcases partialSubSign_eq_one_or_neg_one q.1 q.2 (replacedRows q.1 q.2 T) T with
            h1 | h1 <;> rcases hε₂ with rfl | rfl <;> simp [ε₁, h1]
        · rw [hexpand, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hsum_zero,
            add_zero, coeff_X_pow_mul_avoid _ _ _ hlead_av, he_val]
          simp only [hkeq, ↓reduceIte]
          rw [he_sub, MvPolynomial.coeff_C_mul]
          dsimp only [M_qs]
          rw [hih]
          simp only [subCountList_cons, applySubList_cons, List.cons.injEq, hkeq, true_and, ε₁]
          split_ifs <;> simp [Int.cast_mul, mul_assoc]
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hexpand, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hsum_zero,
          add_zero, coeff_X_pow_mul_avoid _ _ _ hlead_av, he_val]
        simp [ne_of_lt hklt]

lemma coeff_iterElem_full {R : Type*} [CommRing R] {n m : ℕ} {σ : YoungDiagram}
    (S : Tableau σ n) (T : Tableau σ m) (hS : S.IsConjSemistandard) (hT : T.IsConjSemistandard)
    (hs₁ hs₂ : List ℕ) (hl₁ : hs₁.length = (orderedPairs n).length)
    (hl₂ : hs₂.length = (orderedPairs m).length)
    (hlex : listLexLe (subCountList (orderedPairs n) S ++ subCountList (orderedPairs m) T)
      (hs₁ ++ hs₂)) :
    let X_A : Matrix (Fin n) (Fin m) (MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m))
        (MvPolynomial (Fin n × Fin m) R)) :=
      (Matrix.mvPolynomialX (Fin n) (Fin m) R).map MvPolynomial.C
    let M_L := elemProdLeft (orderedPairs n) (fun p ↦ (MvPolynomial.X (Sum.inl p) :
      MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) (MvPolynomial (Fin n × Fin m) R)))
    let M_R := elemProdRight (orderedPairs m) (fun q ↦ (MvPolynomial.X (Sum.inr q) :
      MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) (MvPolynomial (Fin n × Fin m) R)))
    let e := pairExp ((orderedPairs n).map Sum.inl) hs₁ +
      pairExp ((orderedPairs m).map Sum.inr) hs₂
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (bideProd (M_L * X_A * M_R) S T).coeff e =
        if subCountList (orderedPairs n) S = hs₁ ∧ subCountList (orderedPairs m) T = hs₂ then
          (ε : MvPolynomial (Fin n × Fin m) R) *
            bideterminant R (applySubList (orderedPairs n) S) (applySubList (orderedPairs m) T)
        else 0 := by
  intro X_A M_L M_R e
  have hlen_eq : (subCountList (orderedPairs n) S).length = hs₁.length := by
    rw [length_subCountList, hl₁]
  obtain ⟨hlex₁, hlex₂⟩ := (listLexLe_append_iff hlen_eq).1 hlex
  have hB_avoid_L : ∀ p ∈ orderedPairs n, ∀ a b,
      AvoidVar (Sum.inl p : (Fin n × Fin n) ⊕ (Fin m × Fin m)) ((X_A * M_R) a b) := by
    intro p _ a b
    rw [Matrix.mul_apply]
    refine avoidVar_sum Finset.univ _ fun c _ ↦ avoidVar_mul (avoidVar_C _ _) ?_
    exact avoidVar_elemProdRight_inl _ _ _ _
  have hrem_L : ∀ p ∈ orderedPairs n,
      (pairExp ((orderedPairs m).map Sum.inr) hs₂) (Sum.inl p) = 0 := by
    intro p _
    refine pairExp_apply_of_not_mem ?_
    simp
  have hB_avoid_R : ∀ q ∈ orderedPairs m, ∀ a b,
      AvoidVar (Sum.inr q : (Fin n × Fin n) ⊕ (Fin m × Fin m)) (X_A a b) :=
    fun q _ a b ↦ avoidVar_C _ _
  have hinv_n : IterSubInv ([] : List (Fin n × Fin n)) S := fun _ h ↦ absurd h (List.not_mem_nil)
  have hinv_m : IterSubInv ([] : List (Fin m × Fin m)) T := fun _ h ↦ absurd h (List.not_mem_nil)
  obtain ⟨ε₁, hε₁, hL⟩ := coeff_iterElem_left (orderedPairs n) [] rfl S T (X_A * M_R)
    hS hinv_n hB_avoid_L hs₁ (pairExp ((orderedPairs m).map Sum.inr) hs₂) hl₁ hlex₁ hrem_L
  rw [Matrix.mul_assoc]
  by_cases h1 : subCountList (orderedPairs n) S = hs₁
  · obtain ⟨ε₂, hε₂, hR⟩ := coeff_iterElem_right (orderedPairs m) [] rfl
      (applySubList (orderedPairs n) S) T X_A hT hinv_m hB_avoid_R hs₂ 0 hl₂ (hlex₂ h1)
      (fun _ _ ↦ rfl)
    refine ⟨ε₁ * ε₂, ?_, ?_⟩
    · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
    · change (bideProd (M_L * (X_A * M_R)) S T).coeff e = _
      have h0 : (bideProd X_A (applySubList (orderedPairs n) S)
          (applySubList (orderedPairs m) T)).coeff 0 =
          bideterminant R (applySubList (orderedPairs n) S) (applySubList (orderedPairs m) T) := by
        have hbideC : bideProd X_A (applySubList (orderedPairs n) S)
            (applySubList (orderedPairs m) T) =
            MvPolynomial.C (bideterminant R (applySubList (orderedPairs n) S)
              (applySubList (orderedPairs m) T)) := by
          simp only [bideProd, bideterminant_eq, map_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Matrix.mvPolynomialMinor_eq_det_submatrix, RingHom.map_det]
          congr 1
        rw [hbideC]
        simp
      have hR' : (bideProd (X_A * M_R) (applySubList (orderedPairs n) S) T).coeff
          (pairExp ((orderedPairs m).map Sum.inr) hs₂) =
          if subCountList (orderedPairs m) T = hs₂ then
            (ε₂ : MvPolynomial (Fin n × Fin m) R) *
              bideterminant R (applySubList (orderedPairs n) S) (applySubList (orderedPairs m) T)
          else 0 := by
        simpa [add_zero, h0] using hR
      rw [hL]
      simp only [h1, ↓reduceIte, hR', true_and]
      split_ifs <;> simp [Int.cast_mul, mul_assoc]
  · refine ⟨1, Or.inl rfl, ?_⟩
    change (bideProd (M_L * (X_A * M_R)) S T).coeff e = _
    rw [hL]
    simp [h1]

/-! ### Corollary 19: Linear independence and basis of standard bideterminants -/

/-- The type of all standard `(n, m)`-bitableaux, indexed by their shape `σ`. -/
abbrev StdBitableau (n m : ℕ) : Type :=
  (σ : YoungDiagram) × {B : Bitableau σ n m // B.IsStandard}

lemma rowLen_zero_le_of_isConjSemistandard {σ : YoungDiagram} {n : ℕ} {S : Tableau σ n}
    (hS : S.IsConjSemistandard) : σ.rowLen 0 ≤ n := by
  simpa using Fintype.card_le_of_injective (S.row 0) (hS.1 0).injective

private lemma eval_antiCanonical_revUnit {σ : YoungDiagram} {n m : ℕ} (R : Type*) [CommRing R]
    (hn : σ.rowLen 0 ≤ n) (hm : σ.rowLen 0 ≤ m) :
    let J : Fin n × Fin m → R := fun ij ↦ if n - 1 - ij.1.val = m - 1 - ij.2.val then 1 else 0
    (bideterminant R (antiCanonicalTableau σ n hn) (antiCanonicalTableau σ m hm)).eval J = 1 := by
  intro J
  change (MvPolynomial.aeval J) (bideterminant R (antiCanonicalTableau σ n hn)
    (antiCanonicalTableau σ m hm)) = 1
  have hae := aeval_bideterminant (R := R) (A := R) (Matrix.of fun a b ↦ J (a, b))
    (antiCanonicalTableau σ n hn) (antiCanonicalTableau σ m hm)
  dsimp only [Matrix.of_apply] at hae
  rw [hae]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hsub : (Matrix.of fun a b ↦ J (a, b)).submatrix
      ((antiCanonicalTableau σ n hn).row i) ((antiCanonicalTableau σ m hm).row i) = 1 := by
    ext a b
    have hn_i : σ.rowLen i ≤ n := (σ.rowLen_anti 0 i (Nat.zero_le i)).trans hn
    have hm_i : σ.rowLen i ≤ m := (σ.rowLen_anti 0 i (Nat.zero_le i)).trans hm
    have ha := a.isLt
    have hb := b.isLt
    simp only [J, Matrix.submatrix_apply, Matrix.of_apply, antiCanonicalTableau_row,
      Matrix.one_apply, Fin.ext_iff]
    have hiff : n - 1 - (n - σ.rowLen i + a.val) = m - 1 - (m - σ.rowLen i + b.val) ↔
        a.val = b.val := by omega
    simp only [hiff]
  rw [hsub, Matrix.det_one]

private noncomputable def evalMultidegAt {R : Type*} [CommRing R] {n m : ℕ}
    (J : Fin n × Fin m → R) (s : Fin n → ℕ) (t : Fin m → ℕ)
    (p : MvPolynomial (Fin n × Fin m) R) : R :=
  ∑ e ∈ p.support,
    if monomialMultidegree e = (s, t) then
      (MvPolynomial.monomial e (p.coeff e)).eval J
    else 0

private lemma evalMultidegAt_sum {R ι : Type*} [CommRing R] {n m : ℕ}
    (J : Fin n × Fin m → R) (s : Fin n → ℕ) (t : Fin m → ℕ)
    (I : Finset ι) (f : ι → MvPolynomial (Fin n × Fin m) R) :
    evalMultidegAt J s t (∑ i ∈ I, f i) = ∑ i ∈ I, evalMultidegAt J s t (f i) := by
  classical
  let F := (∑ i ∈ I, f i).support ∪ I.biUnion fun i ↦ (f i).support
  have hsub_tot : (∑ i ∈ I, f i).support ⊆ F := Finset.subset_union_left
  have hsub_i : ∀ i ∈ I, (f i).support ⊆ F := fun i hi ↦
    (Finset.subset_biUnion_of_mem (fun i ↦ (f i).support) hi).trans Finset.subset_union_right
  have heq_sub : ∀ (p : MvPolynomial (Fin n × Fin m) R), p.support ⊆ F →
      evalMultidegAt J s t p = ∑ e ∈ F,
        if monomialMultidegree e = (s, t) then (MvPolynomial.monomial e (p.coeff e)).eval J
        else 0 := by
    intro p hp
    rw [evalMultidegAt]
    refine Finset.sum_subset hp fun e _ hne ↦ ?_
    have hc : p.coeff e = 0 := MvPolynomial.notMem_support_iff.1 hne
    simp [hc]
  rw [heq_sub _ hsub_tot]
  have hswap : ∑ e ∈ F, (if monomialMultidegree e = (s, t) then
      (MvPolynomial.monomial e ((∑ i ∈ I, f i).coeff e)).eval J else 0) =
      ∑ i ∈ I, ∑ e ∈ F, if monomialMultidegree e = (s, t) then
        (MvPolynomial.monomial e ((f i).coeff e)).eval J else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · simp only [MvPolynomial.coeff_sum, MvPolynomial.eval_monomial, Finset.sum_mul]
    · simp
  rw [hswap]
  exact Finset.sum_congr rfl fun i hi ↦ (heq_sub _ (hsub_i i hi)).symm

private lemma evalMultidegAt_of_isMultihomogeneous_eq {R : Type*} [CommRing R] {n m : ℕ}
    (J : Fin n × Fin m → R) (s : Fin n → ℕ) (t : Fin m → ℕ)
    {p : MvPolynomial (Fin n × Fin m) R} (hp : IsMultihomogeneous s t p) :
    evalMultidegAt J s t p = p.eval J := by
  rw [evalMultidegAt]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  simp only [hp e he, ↓reduceIte]

private lemma evalMultidegAt_of_isMultihomogeneous_ne {R : Type*} [CommRing R] {n m : ℕ}
    (J : Fin n × Fin m → R) {s s' : Fin n → ℕ} {t t' : Fin m → ℕ}
    {p : MvPolynomial (Fin n × Fin m) R} (hp : IsMultihomogeneous s' t' p)
    (hne : (s', t') ≠ (s, t)) : evalMultidegAt J s t p = 0 := by
  rw [evalMultidegAt]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [hp e he]
  simp [hne]

private lemma isMultihomogeneous_C_mul {R : Type*} [CommRing R] {n m : ℕ}
    (r : R) (s : Fin n → ℕ) (t : Fin m → ℕ) {p : MvPolynomial (Fin n × Fin m) R}
    (hp : IsMultihomogeneous s t p) :
    IsMultihomogeneous s t (MvPolynomial.C r * p) := by
  intro e he
  have hmem : e ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    exact MvPolynomial.mem_support_iff.1 he (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact hp e hmem

/-- **Corollary 19 (Linear independence)**: over any commutative ring `R`, the standard
bideterminants `(S | T)(X)` are `R`-linearly independent in `R[X]`. -/
theorem corollary_19_standard_bideterminant_linearIndependent (R : Type*) [CommRing R] (n m : ℕ) :
    LinearIndependent R
      (fun b : StdBitableau n m ↦ bideterminant R b.2.1.left b.2.1.right) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hnot
  push Not at hnot
  set s₀ := s.filter fun b ↦ g b ≠ 0
  have hs₀_ne : s₀.Nonempty := by
    obtain ⟨b, hb, hgb⟩ := hnot
    exact ⟨b, Finset.mem_filter.2 ⟨hb, hgb⟩⟩
  let hVec : StdBitableau n m → List ℕ := fun b ↦
    subCountList (orderedPairs n) b.2.1.left ++ subCountList (orderedPairs m) b.2.1.right
  have hlen_vec : ∀ b ∈ s₀,
      (hVec b).length = (orderedPairs n).length + (orderedPairs m).length := by
    intro b _
    simp [hVec, length_subCountList]
  obtain ⟨b₀, hb₀, hmax⟩ := exists_max_listLexLe s₀ hs₀_ne hVec _ hlen_vec
  let hs₁ := subCountList (orderedPairs n) b₀.2.1.left
  let hs₂ := subCountList (orderedPairs m) b₀.2.1.right
  have hl₁ : hs₁.length = (orderedPairs n).length := length_subCountList _ _
  have hl₂ : hs₂.length = (orderedPairs m).length := length_subCountList _ _
  let X_A : Matrix (Fin n) (Fin m) (MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m))
      (MvPolynomial (Fin n × Fin m) R)) :=
    (Matrix.mvPolynomialX (Fin n) (Fin m) R).map MvPolynomial.C
  let M_L := elemProdLeft (orderedPairs n) (fun p ↦ (MvPolynomial.X (Sum.inl p) :
    MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) (MvPolynomial (Fin n × Fin m) R)))
  let M_R := elemProdRight (orderedPairs m) (fun q ↦ (MvPolynomial.X (Sum.inr q) :
    MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) (MvPolynomial (Fin n × Fin m) R)))
  let Φ : MvPolynomial (Fin n × Fin m) R →ₐ[R]
      MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m)) (MvPolynomial (Fin n × Fin m) R) :=
    MvPolynomial.aeval fun ij : Fin n × Fin m ↦ (M_L * X_A * M_R) ij.1 ij.2
  have hΦ_sum : ∑ b ∈ s₀, g b • Φ (bideterminant R b.2.1.left b.2.1.right) = 0 := by
    have hs_eq : ∑ b ∈ s, g b • bideterminant R b.2.1.left b.2.1.right =
        ∑ b ∈ s₀, g b • bideterminant R b.2.1.left b.2.1.right := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun b ↦ g b ≠ 0)]
      have h0 : ∑ b ∈ s.filter (fun b ↦ ¬ g b ≠ 0),
          g b • bideterminant R b.2.1.left b.2.1.right = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hgb : g b = 0 := by simpa using (Finset.mem_filter.1 hb).2
        simp [hgb]
      rw [h0, add_zero]
    have h0 := congrArg Φ hsum
    rw [map_zero, hs_eq, map_sum] at h0
    simpa [map_smul] using h0
  let e₀ := pairExp ((orderedPairs n).map Sum.inl) hs₁ +
    pairExp ((orderedPairs m).map Sum.inr) hs₂
  have hcoeff_smul : ∀ (r : R) (f : MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m))
      (MvPolynomial (Fin n × Fin m) R)),
      (r • f).coeff e₀ = MvPolynomial.C r * f.coeff e₀ := by
    intro r f
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n × Fin m) R) _,
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
  have h0_coeff : ∑ b ∈ s₀, MvPolynomial.C (g b) *
      (bideProd (M_L * X_A * M_R) b.2.1.left b.2.1.right).coeff e₀ = 0 := by
    have h := congrArg (fun p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin m × Fin m))
      (MvPolynomial (Fin n × Fin m) R) ↦ p.coeff e₀) hΦ_sum
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_) |>.symm
    rw [hcoeff_smul]
    congr 1
    dsimp only [Φ]
    rw [aeval_bideterminant]
    rfl
  have hn₀ := rowLen_zero_le_of_isConjSemistandard b₀.2.2.1
  have hm₀ := rowLen_zero_le_of_isConjSemistandard b₀.2.2.2
  let anti₀L := antiCanonicalTableau b₀.1 n hn₀
  let anti₀R := antiCanonicalTableau b₀.1 m hm₀
  let J : Fin n × Fin m → R := fun ij ↦ if n - 1 - ij.1.val = m - 1 - ij.2.val then 1 else 0
  have heval_sum := congrArg (evalMultidegAt J anti₀L.content anti₀R.content) h0_coeff
  rw [evalMultidegAt_sum, show evalMultidegAt J anti₀L.content anti₀R.content 0 = 0 by
    simp [evalMultidegAt]] at heval_sum
  choose ε hε hcoeff_b using fun b (hb : b ∈ s₀) ↦
    coeff_iterElem_full (R := R) b.2.1.left b.2.1.right b.2.2.1 b.2.2.2 hs₁ hs₂ hl₁ hl₂
      (hmax b hb)
  have hsingle : ∀ b ∈ s₀, b ≠ b₀ →
      evalMultidegAt J anti₀L.content anti₀R.content
        (MvPolynomial.C (g b) * (bideProd (M_L * X_A * M_R) b.2.1.left b.2.1.right).coeff e₀) =
        0 := by
    intro b hb hne
    rw [hcoeff_b b hb]
    by_cases hm_eq : subCountList (orderedPairs n) b.2.1.left = hs₁ ∧
        subCountList (orderedPairs m) b.2.1.right = hs₂
    · simp only [hm_eq, and_self, ↓reduceIte]
      have hsh_ne : b.1 ≠ b₀.1 := by
        intro hsh
        apply hne
        rcases b with ⟨σ₁, ⟨⟨S₁, T₁⟩, hst₁⟩⟩
        rcases b₀ with ⟨σ₂, ⟨⟨S₂, T₂⟩, hst₂⟩⟩
        dsimp only at hsh hm_eq hs₁ hs₂
        subst hsh
        have hl := lemma_32_determined_by_hSeq hst₁.1 hst₂.1 hm_eq.1
        have hr := lemma_32_determined_by_hSeq hst₁.2 hst₂.2 hm_eq.2
        congr 1
        exact Subtype.ext (Bitableau.ext hl hr)
      have hnb := rowLen_zero_le_of_isConjSemistandard b.2.2.1
      have hmb := rowLen_zero_le_of_isConjSemistandard b.2.2.2
      rw [lemma_33_full_iterSub_eq_antiCanonical hnb b.2.2.1,
        lemma_33_full_iterSub_eq_antiCanonical hmb b.2.2.2]
      have hmhom : IsMultihomogeneous (antiCanonicalTableau b.1 n hnb).content
          (antiCanonicalTableau b.1 m hmb).content
          (MvPolynomial.C (g ⟨b.1, b.2⟩) * ((ε ⟨b.1, b.2⟩ hb : MvPolynomial (Fin n × Fin m) R) *
            bideterminant R (antiCanonicalTableau b.1 n hnb)
              (antiCanonicalTableau b.1 m hmb))) := by
        rw [← mul_assoc, ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin n × Fin m) R),
          ← map_mul]
        exact isMultihomogeneous_C_mul _ _ _ (lemma_22_isMultihomogeneous_bideterminant R _ _)
      have hdeg_ne : ((antiCanonicalTableau b.1 n hnb).content,
          (antiCanonicalTableau b.1 m hmb).content) ≠ (anti₀L.content, anti₀R.content) := by
        intro h
        exact hsh_ne (antiCanonicalTableau_content_injective hnb hn₀ (congrArg Prod.fst h))
      exact evalMultidegAt_of_isMultihomogeneous_ne J hmhom hdeg_ne
    · simp [hm_eq, evalMultidegAt]
  rw [Finset.sum_eq_single b₀ (fun b hb hne ↦ hsingle b hb hne) (fun h ↦ absurd hb₀ h)] at heval_sum
  rw [hcoeff_b b₀ hb₀] at heval_sum
  simp only [hs₁, hs₂, and_self, ↓reduceIte,
    lemma_33_full_iterSub_eq_antiCanonical hn₀ b₀.2.2.1,
    lemma_33_full_iterSub_eq_antiCanonical hm₀ b₀.2.2.2] at heval_sum
  have hmhom₀ : IsMultihomogeneous anti₀L.content anti₀R.content
      (MvPolynomial.C (g b₀) * ((ε b₀ hb₀ : MvPolynomial (Fin n × Fin m) R) *
        bideterminant R anti₀L anti₀R)) := by
    rw [← mul_assoc, ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin n × Fin m) R),
      ← map_mul]
    exact isMultihomogeneous_C_mul _ _ _ (lemma_22_isMultihomogeneous_bideterminant R _ _)
  rw [evalMultidegAt_of_isMultihomogeneous_eq J _ _ hmhom₀] at heval_sum
  have hJ := eval_antiCanonical_revUnit R hn₀ hm₀
  dsimp only at hJ
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, map_mul, map_intCast, hJ, mul_one] at heval_sum
  have hgb0 : g b₀ = 0 := by
    rcases hε b₀ hb₀ with h1 | h1 <;> rw [h1] at heval_sum
    · simpa using heval_sum
    · simpa using congrArg Neg.neg heval_sum
  exact (Finset.mem_filter.1 hb₀).2 hgb0

/-- **Corollary 19 (`R`-module basis)**: the standard bideterminants form an `R`-module basis of
`MvPolynomial (Fin n × Fin m) R` over any commutative ring `R`. -/
noncomputable def standardBideterminantBasis (R : Type*) [CommRing R] (n m : ℕ) :
    Module.Basis (StdBitableau n m) R (MvPolynomial (Fin n × Fin m) R) :=
  Module.Basis.mk (corollary_19_standard_bideterminant_linearIndependent R n m)
    (by
      rw [← stdBideSpanAll_eq_top R n m, stdBideSpanAll_eq]
      refine Submodule.span_mono ?_
      rintro f ⟨σ, S, T, hstd, rfl⟩
      exact ⟨⟨σ, ⟨⟨S, T⟩, hstd⟩⟩, rfl⟩)

/-! ### Proposition 20: Standard bideterminants in the determinantal ideal `I_r` -/

lemma mvPolynomialMinor_mem_determinantalIdeal_of_le (R : Type*) [CommRing R] {n m r : ℕ} :
    ∀ (d : ℕ) (row : Fin (r + d) → Fin n) (col : Fin (r + d) → Fin m),
      Matrix.mvPolynomialMinor R row col ∈ MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r)
  | 0, row, col => MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal row col
  | d + 1, row, col => by
    rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_succ_row _ 0, Fin.succAbove_zero]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    refine Ideal.mul_mem_left _ _ ?_
    have hsub : ((Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix row col).submatrix
        Fin.succ (Fin.succAbove j) =
        (Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix (row ∘ Fin.succ)
          (col ∘ Fin.succAbove j) := by
      ext a b; rfl
    rw [hsub, ← Matrix.mvPolynomialMinor_eq_det_submatrix]
    exact mvPolynomialMinor_mem_determinantalIdeal_of_le R d (row ∘ Fin.succ)
      (col ∘ Fin.succAbove j)

lemma bideterminant_mem_determinantalIdeal_of_le (R : Type*) [CommRing R] {n m r : ℕ}
    {σ : YoungDiagram} (hr : r ≤ σ.rowLen 0) (S : Tableau σ n) (T : Tableau σ m) :
    bideterminant R S T ∈ MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r) := by
  by_cases hr0 : r = 0
  · subst hr0
    have h1 : (1 : MvPolynomial (Fin n × Fin m) R) ∈
        MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin 0) := by
      have hm := MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal (R := R) (n := Fin m)
        (m := Fin n) (t := Fin 0) Fin.elim0 Fin.elim0
      simpa [Matrix.mvPolynomialMinor_eq_det_submatrix] using hm
    exact (Ideal.eq_top_iff_one _).2 h1 ▸ Submodule.mem_top
  · have hrow_pos : 0 < σ.rowLen 0 := lt_of_lt_of_le (Nat.pos_of_ne_zero hr0) hr
    have hcol_pos : 0 < σ.colLen 0 :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hrow_pos)
    have hmem0 : 0 ∈ Finset.range (σ.colLen 0) := Finset.mem_range.2 hcol_pos
    rw [bideterminant_eq, ← Finset.mul_prod_erase (Finset.range (σ.colLen 0)) _ hmem0]
    refine Ideal.mul_mem_right _ _ ?_
    have hlen : σ.rowLen 0 = r + (σ.rowLen 0 - r) := by omega
    let e : Fin (r + (σ.rowLen 0 - r)) ≃ Fin (σ.rowLen 0) := finCongr hlen.symm
    have hminor_eq : Matrix.mvPolynomialMinor R (S.row 0) (T.row 0) =
        Matrix.mvPolynomialMinor R (S.row 0 ∘ e) (T.row 0 ∘ e) := by
      rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.mvPolynomialMinor_eq_det_submatrix]
      have hsub : (Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix (S.row 0 ∘ e) (T.row 0 ∘ e) =
          ((Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix (S.row 0) (T.row 0)).submatrix
            e e := by
        ext a b; rfl
      rw [hsub, Matrix.det_submatrix_equiv_self e]
    rw [hminor_eq]
    exact mvPolynomialMinor_mem_determinantalIdeal_of_le R (σ.rowLen 0 - r) (S.row 0 ∘ e)
      (T.row 0 ∘ e)

/-- **Proposition 20**: the determinantal ideal `I_r` of `r × r` minors equals the `R`-submodule
spanned by all standard bideterminants whose first row has length at least `r`. -/
theorem proposition_20_determinantalIdeal_span (R : Type*) [CommRing R] (n m r : ℕ) :
    (MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r)).restrictScalars R =
      Submodule.span R {f | ∃ b : StdBitableau n m, r ≤ b.1.rowLen 0 ∧
        bideterminant R b.2.1.left b.2.1.right = f} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    change f ∈ MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r) at hf
    rw [MvPolynomial.determinantalIdeal_eq_span_determinantalMinors] at hf
    classical
    obtain ⟨k, c, g, rfl⟩ := Submodule.mem_span_set'.1 hf
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    have hg_mem := (g idx).2
    obtain ⟨r₀, c₀, hg_eq⟩ := MvPolynomial.mem_determinantalMinors.1 hg_mem
    change c idx * (g idx : MvPolynomial (Fin n × Fin m) R) ∈ _
    rw [← hg_eq, (c idx).as_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [MvPolynomial.monomial_eq, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    let L : List (Fin n × Fin m) :=
      e.support.val.toList.flatMap fun x ↦ List.replicate (e x) x
    have hprod : (∏ x ∈ e.support, (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R) ^ e x) =
        ∏ i : Fin L.length, MvPolynomial.X L[i.val] := by
      have hL : (L.map (fun x ↦ (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R))).prod =
          ∏ x ∈ e.support, (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R) ^ e x := by
        dsimp only [L]
        rw [List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
        simp only [Function.comp_def, List.map_replicate, List.prod_replicate]
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
        rfl
      have hfin : (L.map (fun x ↦ (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R))).prod =
          ∏ i : Fin L.length, MvPolynomial.X L[i.val] := by
        have hof_eq : List.ofFn (fun i : Fin L.length ↦
            (MvPolynomial.X L[i.val] : MvPolynomial (Fin n × Fin m) R)) =
            L.map (fun x ↦ (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R)) := by
          apply List.ext_getElem <;> simp
        rw [← hof_eq, List.prod_ofFn]
      exact hL.symm.trans hfin
    rw [Finsupp.prod, hprod]
    by_cases hr0 : r = 0
    · subst hr0
      have hm1 : Matrix.mvPolynomialMinor R r₀ c₀ = 1 := by simp
      rw [hm1, mul_one]
      have hmem : (∏ i : Fin L.length, MvPolynomial.X L[i.val] :
          MvPolynomial (Fin n × Fin m) R) ∈ stdBideSpanAll R n m := by
        rw [stdBideSpanAll_eq_top]; trivial
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨σ, S', T', hstd, rfl⟩
      exact ⟨⟨σ, ⟨⟨S', T'⟩, hstd⟩⟩, Nat.zero_le _, rfl⟩
    · let L_rows : List (RowMinor n m) :=
        ⟨r, r₀, c₀⟩ :: List.ofFn fun i : Fin L.length ↦ ⟨1, fun _ ↦ L[i.val].1, fun _ ↦ L[i.val].2⟩
      obtain ⟨S₀, T₀, hprod_rows⟩ := prod_map_eq_bideterminant_of_rowList R L_rows
      have hLHS : (∏ i : Fin L.length, MvPolynomial.X L[i.val]) * Matrix.mvPolynomialMinor R r₀ c₀ =
          bideterminant R S₀ T₀ := by
        rw [← hprod_rows]
        simp only [L_rows, List.map_cons, List.prod_cons, List.map_ofFn, Function.comp_def]
        have hprod_one : (List.ofFn fun i : Fin L.length ↦
            Matrix.mvPolynomialMinor R (fun _ : Fin 1 ↦ L[i.val].1)
              (fun _ : Fin 1 ↦ L[i.val].2)).prod =
            ∏ i : Fin L.length, MvPolynomial.X L[i.val] := by
          rw [List.prod_ofFn]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Matrix.mvPolynomialMinor_one]
        rw [hprod_one, mul_comm]
      rw [hLHS]
      let σ₀ := youngDiagramOfList (L_rows.map Sigma.fst)
      have hr_mem : r ∈ σ₀.rowLens := by
        have hpos_all : ∀ k ∈ ((L_rows.map Sigma.fst).filter (0 < ·)).mergeSort (· ≥ ·),
            0 < k := fun _ hk ↦ pos_of_mem_posFilter_mergeSort hk
        dsimp only [σ₀]
        rw [youngDiagramOfList_eq,
          YoungDiagram.rowLens_ofRowLens_eq_self (hw := List.sortedGE_mergeSort) hpos_all]
        exact mem_posFilter_mergeSort.2 ⟨Nat.pos_of_ne_zero hr0, by simp [L_rows]⟩
      have hr_le : r ≤ σ₀.rowLen 0 := by
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hr_mem
        have hi0 : 0 ≤ i := Nat.zero_le i
        have hget : σ₀.rowLens[i]'hi = σ₀.rowLen i := by simp [YoungDiagram.rowLens]
        rw [← heq, hget]
        exact σ₀.rowLen_anti 0 i hi0
      have hstr := theorem_18_straightening_law R σ₀ rfl S₀ T₀
      refine Submodule.span_mono ?_ hstr
      rintro _ ⟨τ, S', T', hcard, hle, hstd, rfl⟩
      exact ⟨⟨τ, ⟨⟨S', T'⟩, hstd⟩⟩,
        le_trans hr_le (rowLen_zero_le_of_partitionLexLe hcard.symm hle), rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨σ, ⟨⟨S, T⟩, _⟩⟩, hr, rfl⟩
    exact bideterminant_mem_determinantalIdeal_of_le R hr S T

attribute [nolint defsWithUnderscore]
  AvoidVar StdBitableau bideProd elemProdLeft elemProdRight listLexLe pairExp
  standardBideterminantBasis

end Papers.lipics_itcs_2026_49
