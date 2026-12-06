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

public import Papers.lipics_itcs_2026_49.StraighteningBasis
public import Papers.lipics_itcs_2026_49.Unitriangular
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal

/-!
# Straightening Expansions for Polynomials in Determinantal Ideals (Lemmas 35–36, Corollary 37)

This file formalizes the finite-support straightening-law decompositions for any nonzero
`f ∈ I_{n, m, r}^{det}`:
* `exists_stdBide_repr_of_mem_determinantalIdeal`: finite standard-bideterminant expansion of `f`
  with all shapes satisfying `r ≤ σ.rowLen 0` and `σ.card ≤ f.totalDegree`.
* `lemma_35_left_elem_expansion`: expansion of `f(M(Λ) X)` into leading anti-canonical terms
  `± c_k Λ^{e_k} (\bar K_{σ_k} | T_k)(X)` and lexicographically smaller remainder terms.
* `lemma_36_two_sided_elem_expansion`: expansion of `f(M(Λ) X N(Ξ))` into leading terms
  `c_k Λ^{e_k} Ξ^{f_k} (\bar K_{σ_k} | \bar K_{σ_k})(X)` with distinct `(e_k, f_k, σ_k)` and
  lexicographically smaller remainder terms.
* `corollary_37_canonical_expansion`: conjugation by anti-diagonal permutation matrices `J_n, J_m`,
  converting anti-canonical tableaux `\bar K_σ` into canonical tableaux `K_σ`.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial Matrix

/-! ### Bounded-degree standard bideterminant representation in `I_r` -/

/-- Any nonzero polynomial `f ∈ I_{n, m, r}^{det}` over a commutative ring `R` is a finite
nonempty `R`-linear combination of distinct standard bideterminants `(S_b | T_b)(X)` with
`c b ≠ 0`, `r ≤ b.1.rowLen 0`, and `b.1.card ≤ f.totalDegree`. -/
theorem exists_stdBide_repr_of_mem_determinantalIdeal (R : Type*) [CommRing R] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) R} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r)) :
    ∃ (B : Finset (StdBitableau n m)) (c : StdBitableau n m → R),
      B.Nonempty ∧
      (∀ b ∈ B, c b ≠ 0 ∧ r ≤ b.1.rowLen 0 ∧ b.1.card ≤ f.totalDegree) ∧
      f = ∑ b ∈ B, c b • bideterminant R b.2.1.left b.2.1.right := by
  classical
  have hmem : f ∈ (MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r)).restrictScalars R :=
    hfI
  rw [proposition_20_determinantalIdeal_span] at hmem
  obtain ⟨k, c₀, g₀, hsum⟩ := Submodule.mem_span_set'.1 hmem
  choose bg hbg_r hbg_eq using fun i : Fin k ↦ (g₀ i).2
  let c : StdBitableau n m → R := fun b ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ bg i = b), c₀ i
  let B₀ : Finset (StdBitableau n m) := Finset.univ.image bg
  have hsum_B₀ : f = ∑ b ∈ B₀, c b • bideterminant R b.2.1.left b.2.1.right := by
    rw [← hsum]
    have hfib : ∑ i : Fin k, c₀ i • (g₀ i : MvPolynomial (Fin n × Fin m) R) =
        ∑ b ∈ B₀, ∑ i ∈ Finset.univ.filter (fun i ↦ bg i = b),
          c₀ i • (g₀ i : MvPolynomial (Fin n × Fin m) R) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := bg) (fun i _ ↦ Finset.mem_image_of_mem _
        (Finset.mem_univ i))]
    rw [hfib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinner : ∑ i ∈ Finset.univ.filter (fun i ↦ bg i = b),
        c₀ i • (g₀ i : MvPolynomial (Fin n × Fin m) R) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ bg i = b),
          c₀ i • bideterminant R b.2.1.left b.2.1.right := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have heq : bg i = b := (Finset.mem_filter.1 hi).2
      rw [← hbg_eq i, heq]
    rw [hinner, ← Finset.sum_smul]
  let B : Finset (StdBitableau n m) := B₀.filter fun b ↦ c b ≠ 0
  have hsum_B : f = ∑ b ∈ B, c b • bideterminant R b.2.1.left b.2.1.right := by
    rw [hsum_B₀, ← Finset.sum_filter_add_sum_filter_not B₀ (fun b ↦ c b ≠ 0)]
    have h0 : ∑ b ∈ B₀.filter (fun b ↦ ¬ c b ≠ 0),
        c b • bideterminant R b.2.1.left b.2.1.right = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hcb : c b = 0 := by simpa using (Finset.mem_filter.1 hb).2
      simp [hcb]
    rw [h0, add_zero]
  have hB_ne : B.Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    rw [hnot, Finset.sum_empty] at hsum_B
    exact hf0 hsum_B
  refine ⟨B, c, hB_ne, fun b hb ↦ ⟨(Finset.mem_filter.1 hb).2, ?_, ?_⟩, hsum_B⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb).1
    exact hbg_r i
  · by_contra hgt
    push Not at hgt
    let deg := b.1.card
    have hhom_f : MvPolynomial.homogeneousComponent deg f = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero deg f hgt
    have hhom_sum : MvPolynomial.homogeneousComponent deg f =
        ∑ b' ∈ B.filter (fun b' ↦ b'.1.card = deg),
          c b' • bideterminant R b'.2.1.left b'.2.1.right := by
      conv_lhs => rw [hsum_B, map_sum]
      have hterm : ∀ b' ∈ B, MvPolynomial.homogeneousComponent deg
          (c b' • bideterminant R b'.2.1.left b'.2.1.right) =
          if b'.1.card = deg then c b' • bideterminant R b'.2.1.left b'.2.1.right else 0 := by
        intro b' _
        rw [LinearMap.map_smul]
        have hhom := isHomogeneous_bideterminant R b'.2.1.left b'.2.1.right
        by_cases hcard : b'.1.card = deg
        · rw [hcard] at hhom
          simp only [hcard, ↓reduceIte]
          congr 1
          ext m
          rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs with hm
          · rfl
          · by_contra hne
            have hdeg : m.degree = deg := by
              change (∑ i ∈ m.support, m i) = deg
              simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (fun h ↦ hne h.symm)
            exact hm hdeg
        · simp only [hcard, ↓reduceIte]
          suffices MvPolynomial.homogeneousComponent deg
              (bideterminant R b'.2.1.left b'.2.1.right) = 0 by simp [this]
          ext m
          rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
          split_ifs with hm
          · by_contra hne
            have hdeg : m.degree = b'.1.card := by
              change (∑ i ∈ m.support, m i) = b'.1.card
              simpa [Finsupp.weight_apply, Finsupp.sum] using hhom hne
            exact hcard (hdeg.symm.trans hm)
          · rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    rw [hhom_f] at hhom_sum
    have hli := (linearIndependent_iff'.1
      (corollary_19_standard_bideterminant_linearIndependent R n m))
      (B.filter fun b' ↦ b'.1.card = deg) c hhom_sum.symm
    exact (Finset.mem_filter.1 hb).2 (hli b (Finset.mem_filter.2 ⟨hb, rfl⟩))

/-! ### Strict list-lexicographic order and monomial indexing -/

/-- Variable space `(Fin n × Fin n) ⊕ (Fin m × Fin m)` for `(Λ, Ξ)`. -/
abbrev VarLX (n m : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin m × Fin m)

/-- Strict list-level lexicographic order `<` on lists of equal length. -/
@[expose] def listLexLt : List ℕ → List ℕ → Prop
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLt as bs)
  | _, _ => False

theorem listLexLt_irrefl : ∀ l : List ℕ, ¬ listLexLt l l
  | [], h => h
  | a :: _, Or.inl hlt => lt_irrefl a hlt
  | _ :: as, Or.inr ⟨_, htl⟩ => listLexLt_irrefl as htl

theorem listLexLt_trans : ∀ {a b c : List ℕ},
    listLexLt a b → listLexLt b c → listLexLt a c
  | _ :: _, _ :: _, _ :: _, Or.inl ha, Or.inl hb => Or.inl (lt_trans ha hb)
  | _ :: _, _ :: _, _ :: _, Or.inl ha, Or.inr ⟨rfl, _⟩ => Or.inl ha
  | _ :: _, _ :: _, _ :: _, Or.inr ⟨rfl, _⟩, Or.inl hb => Or.inl hb
  | _ :: _, _ :: _, _ :: _, Or.inr ⟨rfl, ha⟩, Or.inr ⟨rfl, hb⟩ =>
      Or.inr ⟨rfl, listLexLt_trans ha hb⟩

theorem listLexLt_append_left : ∀ {a₁ a₂ b₁ b₂ : List ℕ},
    a₁.length = a₂.length → listLexLt a₁ a₂ → listLexLt (a₁ ++ b₁) (a₂ ++ b₂)
  | _ :: _, _ :: _, _, _, _, Or.inl hlt => Or.inl hlt
  | _ :: _, _ :: _, _, _, hlen, Or.inr ⟨rfl, htl⟩ =>
      Or.inr ⟨rfl, listLexLt_append_left (Nat.succ.inj hlen) htl⟩

theorem listLexLt_append_right : ∀ {a : List ℕ} {b₁ b₂ : List ℕ},
    listLexLt b₁ b₂ → listLexLt (a ++ b₁) (a ++ b₂)
  | [], _, _, hb => hb
  | _ :: _, _, _, hb => Or.inr ⟨rfl, listLexLt_append_right hb⟩

theorem pairExp_le_of_nodup {ι : Type*} {d : ℕ} :
    ∀ (ps : List ι), ps.Nodup → ∀ (hs : List ℕ), (∀ k ∈ hs, k ≤ d) →
      ∀ x : ι, pairExp ps hs x ≤ d
  | [], _, _, _, _ => by simp [pairExp_nil_left]
  | p :: ps, hnd, [], _, x => by simp [pairExp_nil_right]
  | p :: ps, hnd, k :: ks, hbnd, x => by
    classical
    rw [pairExp_cons, Finsupp.add_apply, Finsupp.single_apply]
    obtain ⟨hp_notin, hnd'⟩ := List.nodup_cons.1 hnd
    by_cases hpx : p = x
    · subst hpx
      simp only [↓reduceIte, pairExp_apply_of_not_mem hp_notin, add_zero]
      exact hbnd k List.mem_cons_self
    · simp only [hpx, ↓reduceIte, zero_add]
      exact pairExp_le_of_nodup ps hnd' ks (fun y hy ↦ hbnd y (List.mem_cons_of_mem k hy)) x

/-! ### General and lexicographic expansions along `elemProdLeft` and `elemProdRight` -/

private lemma c_eq_monomial {σ R : Type*} [CommRing R] (a : R) :
    (MvPolynomial.C a : MvPolynomial σ R) = MvPolynomial.monomial 0 a := rfl

private lemma mul_list_sum {α : Type*} [NonUnitalNonAssocSemiring α] (a : α) (l : List α) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (g : α → List β) :
    (l.flatMap g).sum = (l.map fun x ↦ (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma finset_sum_eq_toList_map_sum {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) : ∑ x ∈ s, f x = (s.toList.map f).sum := by
  change (s.1.map f).sum = _
  rw [← s.coe_toList, Multiset.map_coe, Multiset.sum_coe]

private lemma monomial_X_pow_mul {σ R : Type*} [CommRing R] (x : σ) (k : ℕ)
    (e : σ →₀ ℕ) (c : R) :
    (MvPolynomial.X x : MvPolynomial σ R) ^ k * MvPolynomial.monomial e c =
      MvPolynomial.monomial (Finsupp.single x k + e) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma x_pow_mul_c_mul_monomial {σ R₀ : Type*} [CommRing R₀]
    (v : σ) (k : ℕ) (a b : ℤ) (e : σ →₀ ℕ) :
    (MvPolynomial.X v : MvPolynomial σ R₀) ^ k *
        (MvPolynomial.C (a : R₀) * MvPolynomial.monomial e (b : R₀)) =
      MvPolynomial.monomial (Finsupp.single v k + e) ((a * b : ℤ) : R₀) := by
  rw [mul_comm (MvPolynomial.C (a : R₀)), ← mul_assoc, monomial_X_pow_mul,
    mul_comm _ (MvPolynomial.C (a : R₀)), MvPolynomial.C_mul_monomial,
    Int.cast_mul]

private lemma mul_x_pow_c_sum_expPiece {σ : Type*} {R₀ : Type*} [CommRing R₀]
    (v : σ) (k : ℕ) (a : ℤ) (ps : List σ)
    {α : Type*} (L : List α) (hsFn : α → List ℕ) (sgnFn : α → ℤ)
    (fFn : α → MvPolynomial σ R₀) :
    MvPolynomial.X v ^ k * (MvPolynomial.C (a : R₀) *
      (L.map fun t ↦ MvPolynomial.monomial (pairExp ps (hsFn t)) (sgnFn t : R₀) * fFn t).sum) =
      (L.map fun t ↦ MvPolynomial.monomial (pairExp (v :: ps) (k :: hsFn t))
        ((a * sgnFn t : ℤ) : R₀) * fFn t).sum := by
  rw [mul_list_sum, mul_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [pairExp_cons, ← mul_assoc (MvPolynomial.C _), ← mul_assoc (MvPolynomial.X _ ^ _),
    x_pow_mul_c_mul_monomial]

private structure ExpPiece (σ : YoungDiagram) (n : ℕ) where
  hs : List ℕ
  sign : ℤ
  tab : Tableau σ n

private lemma bideProd_elemProdLeft_expand {R₀ : Type*} [CommRing R₀] {n m : ℕ}
    {σ : YoungDiagram} :
    ∀ (ps : List (Fin n × Fin n)), ps.Nodup → (∀ p ∈ ps, p.1 < p.2) →
      ∀ (S : Tableau σ n) (T : Tableau σ m)
        (B_mat : Matrix (Fin n) (Fin m) (MvPolynomial (VarLX n m) R₀)),
        (∀ a, StrictMono (S.row a)) →
        ∃ (L : List (ExpPiece σ n)),
          (∀ t ∈ L, t.hs.length = ps.length ∧ (∀ k ∈ t.hs, k ≤ σ.card) ∧
            (t.sign = 1 ∨ t.sign = -1) ∧ (∀ a, StrictMono (t.tab.row a))) ∧
          bideProd (elemProdLeft ps (fun p ↦ MvPolynomial.X (Sum.inl p)) * B_mat) S T =
            (L.map fun t ↦ MvPolynomial.monomial (pairExp (ps.map Sum.inl) t.hs) (t.sign : R₀) *
              bideProd B_mat t.tab T).sum
  | [], _, _, S, T, B_mat, hS => by
    refine ⟨[⟨[], 1, S⟩], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨rfl, fun _ h ↦ absurd h (List.not_mem_nil), Or.inl rfl, hS⟩
    · simp [elemProdLeft_nil, pairExp_nil_left]
  | p :: ps, hnd, hlt, S, T, B_mat, hS => by
    obtain ⟨hp_notin, hnd'⟩ := List.nodup_cons.1 hnd
    have hp_lt : p.1 < p.2 := hlt p List.mem_cons_self
    have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
    have hlt' : ∀ q ∈ ps, q.1 < q.2 := fun q hq ↦ hlt q (List.mem_cons_of_mem p hq)
    let M_ps := elemProdLeft ps (fun q ↦ (MvPolynomial.X (Sum.inl q) :
      MvPolynomial (VarLX n m) R₀))
    have hexpand : bideProd (elemProdLeft (p :: ps) (fun q ↦ MvPolynomial.X (Sum.inl q)) * B_mat)
        S T =
        ∑ U ∈ (replacedRows p.1 p.2 S).powerset,
          MvPolynomial.X (Sum.inl p) ^ U.card *
            (MvPolynomial.C ((partialSubSign p.1 p.2 U S : ℤ) : R₀) *
              bideProd (M_ps * B_mat) (partialSub p.1 p.2 U S) T) := by
      have h34 := lemma_34_elemMatrix_left hp_ne (MvPolynomial.X (Sum.inl p)) (M_ps * B_mat) hS T
      simp only [bideProd_eq, elemProdLeft_cons, Matrix.mul_assoc, M_ps, map_intCast]
      rw [h34, ← Finset.add_sum_erase _ _
        (Finset.mem_powerset.2 (Finset.Subset.refl (replacedRows p.1 p.2 S))),
        partialSub_replacedRows]
      rfl
    let expandU (U : Finset ℕ) : List (ExpPiece σ n) :=
      (Classical.choose (bideProd_elemProdLeft_expand ps hnd' hlt' (partialSub p.1 p.2 U S) T
        B_mat (strictMono_partialSub p.1 p.2 U hS))).map fun t ↦
          ⟨U.card :: t.hs, partialSubSign p.1 p.2 U S * t.sign, t.tab⟩
    let allU := (replacedRows p.1 p.2 S).powerset.toList
    refine ⟨allU.flatMap expandU, ?_, ?_⟩
    · intro t ht
      rw [List.mem_flatMap] at ht
      obtain ⟨U, hU_mem, ht_mem⟩ := ht
      have hU_sub : U ⊆ replacedRows p.1 p.2 S :=
        Finset.mem_powerset.1 (Finset.mem_toList.1 hU_mem)
      dsimp only [expandU] at ht_mem
      rw [List.mem_map] at ht_mem
      obtain ⟨t', ht'_mem, ht'_eq⟩ := ht_mem
      rw [← ht'_eq]
      have hspec := (Classical.choose_spec (bideProd_elemProdLeft_expand ps hnd' hlt'
        (partialSub p.1 p.2 U S) T B_mat (strictMono_partialSub p.1 p.2 U hS))).1 t' ht'_mem
      refine ⟨by simp [hspec.1], ?_, ?_, hspec.2.2.2⟩
      · intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact (Finset.card_le_card hU_sub).trans (subCount_le_card p.1 p.2 S)
        · exact hspec.2.1 k hk
      · rcases partialSubSign_eq_one_or_neg_one p.1 p.2 U S with h1 | h1 <;>
          rcases hspec.2.2.1 with h2 | h2 <;> simp [h1, h2]
    · rw [hexpand, finset_sum_eq_toList_map_sum, List.map_flatMap, list_sum_flatMap]
      dsimp only [allU]
      refine congrArg List.sum (List.map_congr_left fun U _ ↦ ?_)
      have hUeq := (Classical.choose_spec (bideProd_elemProdLeft_expand ps hnd' hlt'
        (partialSub p.1 p.2 U S) T B_mat (strictMono_partialSub p.1 p.2 U hS))).2
      rw [hUeq, mul_x_pow_c_sum_expPiece, List.map_map]
      simp only [List.map_cons]; rfl

private lemma bideProd_elemProdRight_expand {R₀ : Type*} [CommRing R₀] {n m : ℕ}
    {σ : YoungDiagram} :
    ∀ (qs : List (Fin m × Fin m)), qs.Nodup → (∀ q ∈ qs, q.1 < q.2) →
      ∀ (S : Tableau σ n) (T : Tableau σ m)
        (B_mat : Matrix (Fin n) (Fin m) (MvPolynomial (VarLX n m) R₀)),
        (∀ a, StrictMono (T.row a)) →
        ∃ (L : List (ExpPiece σ m)),
          (∀ t ∈ L, t.hs.length = qs.length ∧ (∀ k ∈ t.hs, k ≤ σ.card) ∧
            (t.sign = 1 ∨ t.sign = -1) ∧ (∀ a, StrictMono (t.tab.row a))) ∧
          bideProd (B_mat * elemProdRight qs (fun q ↦ MvPolynomial.X (Sum.inr q))) S T =
            (L.map fun t ↦ MvPolynomial.monomial (pairExp (qs.map Sum.inr) t.hs) (t.sign : R₀) *
              bideProd B_mat S t.tab).sum
  | [], _, _, S, T, B_mat, hT => by
    refine ⟨[⟨[], 1, T⟩], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨rfl, fun _ h ↦ absurd h (List.not_mem_nil), Or.inl rfl, hT⟩
    · simp [elemProdRight_nil, pairExp_nil_left]
  | q :: qs, hnd, hlt, S, T, B_mat, hT => by
    obtain ⟨hq_notin, hnd'⟩ := List.nodup_cons.1 hnd
    have hq_lt : q.1 < q.2 := hlt q List.mem_cons_self
    have hq_ne : q.1 ≠ q.2 := ne_of_lt hq_lt
    have hlt' : ∀ p ∈ qs, p.1 < p.2 := fun p hp ↦ hlt p (List.mem_cons_of_mem q hp)
    let M_qs := elemProdRight qs (fun p ↦ (MvPolynomial.X (Sum.inr p) :
      MvPolynomial (VarLX n m) R₀))
    have hexpand : bideProd (B_mat * elemProdRight (q :: qs) (fun p ↦ MvPolynomial.X (Sum.inr p)))
        S T =
        ∑ U ∈ (replacedRows q.1 q.2 T).powerset,
          MvPolynomial.X (Sum.inr q) ^ U.card *
            (MvPolynomial.C ((partialSubSign q.1 q.2 U T : ℤ) : R₀) *
              bideProd (B_mat * M_qs) S (partialSub q.1 q.2 U T)) := by
      have h34 := lemma_34_elemMatrix_right hq_ne (MvPolynomial.X (Sum.inr q)) (B_mat * M_qs) S hT
      simp only [bideProd_eq, elemProdRight_cons, ← Matrix.mul_assoc, M_qs, map_intCast]
      rw [h34, ← Finset.add_sum_erase _ _
        (Finset.mem_powerset.2 (Finset.Subset.refl (replacedRows q.1 q.2 T))),
        partialSub_replacedRows]
      rfl
    let expandU (U : Finset ℕ) : List (ExpPiece σ m) :=
      (Classical.choose (bideProd_elemProdRight_expand qs hnd' hlt' S (partialSub q.1 q.2 U T)
        B_mat (strictMono_partialSub q.1 q.2 U hT))).map fun t ↦
          ⟨U.card :: t.hs, partialSubSign q.1 q.2 U T * t.sign, t.tab⟩
    let allU := (replacedRows q.1 q.2 T).powerset.toList
    refine ⟨allU.flatMap expandU, ?_, ?_⟩
    · intro t ht
      rw [List.mem_flatMap] at ht
      obtain ⟨U, hU_mem, ht_mem⟩ := ht
      have hU_sub : U ⊆ replacedRows q.1 q.2 T :=
        Finset.mem_powerset.1 (Finset.mem_toList.1 hU_mem)
      dsimp only [expandU] at ht_mem
      rw [List.mem_map] at ht_mem
      obtain ⟨t', ht'_mem, ht'_eq⟩ := ht_mem
      rw [← ht'_eq]
      have hspec := (Classical.choose_spec (bideProd_elemProdRight_expand qs hnd' hlt' S
        (partialSub q.1 q.2 U T) B_mat (strictMono_partialSub q.1 q.2 U hT))).1 t' ht'_mem
      refine ⟨by simp [hspec.1], ?_, ?_, hspec.2.2.2⟩
      · intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact (Finset.card_le_card hU_sub).trans (subCount_le_card q.1 q.2 T)
        · exact hspec.2.1 k hk
      · rcases partialSubSign_eq_one_or_neg_one q.1 q.2 U T with h1 | h1 <;>
          rcases hspec.2.2.1 with h2 | h2 <;> simp [h1, h2]
    · rw [hexpand, finset_sum_eq_toList_map_sum, List.map_flatMap, list_sum_flatMap]
      dsimp only [allU]
      refine congrArg List.sum (List.map_congr_left fun U _ ↦ ?_)
      have hUeq := (Classical.choose_spec (bideProd_elemProdRight_expand qs hnd' hlt' S
        (partialSub q.1 q.2 U T) B_mat (strictMono_partialSub q.1 q.2 U hT))).2
      rw [hUeq, mul_x_pow_c_sum_expPiece, List.map_map]
      simp only [List.map_cons]; rfl

private lemma iterElem_left_expand {R₀ : Type*} [CommRing R₀] {n m : ℕ} {σ : YoungDiagram} :
    ∀ (todo done : List (Fin n × Fin n)),
      done.reverse ++ todo = orderedPairs n →
      ∀ (S : Tableau σ n) (T : Tableau σ m)
        (B_mat : Matrix (Fin n) (Fin m) (MvPolynomial (VarLX n m) R₀)),
        S.IsConjSemistandard → IterSubInv done S →
        ∃ (ε : ℤ) (L : List (ExpPiece σ n)),
          (ε = 1 ∨ ε = -1) ∧
          (∀ t ∈ L, t.hs.length = todo.length ∧ (∀ k ∈ t.hs, k ≤ σ.card) ∧
            (t.sign = 1 ∨ t.sign = -1) ∧ (∀ a, StrictMono (t.tab.row a)) ∧
            listLexLt t.hs (subCountList todo S)) ∧
          bideProd (elemProdLeft todo (fun p ↦ MvPolynomial.X (Sum.inl p)) * B_mat) S T =
            MvPolynomial.monomial (pairExp (todo.map Sum.inl) (subCountList todo S)) (ε : R₀) *
              bideProd B_mat (applySubList todo S) T +
            (L.map fun t ↦ MvPolynomial.monomial (pairExp (todo.map Sum.inl) t.hs) (t.sign : R₀) *
              bideProd B_mat t.tab T).sum
  | [], _, _, S, T, B_mat, _, _ => by
    refine ⟨1, [], Or.inl rfl, fun _ h ↦ absurd h (List.not_mem_nil), ?_⟩
    simp [elemProdLeft_nil, applySubList_nil, subCountList_nil, pairExp_nil_left]
  | p :: ps, done, hsp, S, T, B_mat, hS, hinv => by
    have hnd_all : (p :: ps).Nodup :=
      (hsp ▸ nodup_orderedPairs n).sublist (List.sublist_append_right _ _)
    obtain ⟨_, hnd_ps⟩ := List.nodup_cons.1 hnd_all
    have hp_mem : p ∈ orderedPairs n := by
      rw [← hsp]; exact List.mem_append_right _ List.mem_cons_self
    have hp_lt : p.1 < p.2 := mem_orderedPairs.1 hp_mem
    have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
    have hlt_ps : ∀ q ∈ ps, q.1 < q.2 := fun q hq ↦ by
      apply mem_orderedPairs.1
      rw [← hsp]
      exact List.mem_append_right _ (List.mem_cons_of_mem p hq)
    have hdone_all : ∀ a b : Fin n, a < b → pairLexLt (a, b) p → (a, b) ∈ done := by
      intro a b hab hlt
      have hpw : (done.reverse ++ (p :: ps)).Pairwise pairLexLt := hsp ▸ pairwise_orderedPairs n
      have hmem : (a, b) ∈ done.reverse ++ (p :: ps) := by rw [hsp]; exact mem_orderedPairs.2 hab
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
    let M_ps := elemProdLeft ps (fun q ↦ (MvPolynomial.X (Sum.inl q) :
      MvPolynomial (VarLX n m) R₀))
    have hexpand : bideProd (elemProdLeft (p :: ps) (fun q ↦ MvPolynomial.X (Sum.inl q)) * B_mat)
        S T =
        MvPolynomial.X (Sum.inl p) ^ (subCount p.1 p.2 S) *
          (MvPolynomial.C ((partialSubSign p.1 p.2 (replacedRows p.1 p.2 S) S : ℤ) : R₀) *
            bideProd (M_ps * B_mat) (subOp p.1 p.2 S) T) +
        ∑ U ∈ (replacedRows p.1 p.2 S).powerset.erase (replacedRows p.1 p.2 S),
          MvPolynomial.X (Sum.inl p) ^ U.card *
            (MvPolynomial.C ((partialSubSign p.1 p.2 U S : ℤ) : R₀) *
              bideProd (M_ps * B_mat) (partialSub p.1 p.2 U S) T) := by
      simp only [bideProd_eq, elemProdLeft_cons, Matrix.mul_assoc, M_ps, map_intCast]
      exact lemma_34_elemMatrix_left hp_ne (MvPolynomial.X (Sum.inl p)) (M_ps * B_mat) hS.1 T
    obtain ⟨ε₂, L₂, hε₂, hL₂, hih⟩ :=
      iterElem_left_expand ps (p :: done) hsp' (subOp p.1 p.2 S) T B_mat hS' hinv'
    let ε₁ := partialSubSign p.1 p.2 (replacedRows p.1 p.2 S) S
    let L_main : List (ExpPiece σ n) := L₂.map fun t ↦
      ⟨subCount p.1 p.2 S :: t.hs, ε₁ * t.sign, t.tab⟩
    let expandGarbU (U : Finset ℕ) : List (ExpPiece σ n) :=
      (Classical.choose (bideProd_elemProdLeft_expand ps hnd_ps hlt_ps
        (partialSub p.1 p.2 U S) T B_mat (strictMono_partialSub p.1 p.2 U hS.1))).map fun t ↦
          ⟨U.card :: t.hs, partialSubSign p.1 p.2 U S * t.sign, t.tab⟩
    let remU := ((replacedRows p.1 p.2 S).powerset.erase (replacedRows p.1 p.2 S)).toList
    let L_garb := remU.flatMap expandGarbU
    refine ⟨ε₁ * ε₂, L_main ++ L_garb, ?_, ?_, ?_⟩
    · rcases partialSubSign_eq_one_or_neg_one p.1 p.2 (replacedRows p.1 p.2 S) S with h1 | h1 <;>
        rcases hε₂ with rfl | rfl <;> simp [ε₁, h1]
    · intro t ht
      rcases List.mem_append.1 ht with hm | hg
      · simp only [L_main, List.mem_map] at hm
        obtain ⟨t', ht', ht'_eq⟩ := hm
        rw [← ht'_eq]
        obtain ⟨hlen, hbnd, hsg, hst, hlex⟩ := hL₂ t' ht'
        refine ⟨by simp [hlen], ?_, ?_, hst, Or.inr ⟨rfl, hlex⟩⟩
        · intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          · exact subCount_le_card p.1 p.2 S
          · exact hbnd k hk
        · rcases partialSubSign_eq_one_or_neg_one p.1 p.2 (replacedRows p.1 p.2 S) S with
            h1 | h1 <;> rcases hsg with h2 | h2 <;> simp [ε₁, h1, h2]
      · simp only [L_garb, List.mem_flatMap] at hg
        obtain ⟨U, hU_mem, ht_mem⟩ := hg
        have hU_er := Finset.mem_toList.1 hU_mem
        have hU_ss : U ⊂ replacedRows p.1 p.2 S := Finset.ssubset_iff_subset_ne.2
          ⟨Finset.mem_powerset.1 (Finset.mem_of_mem_erase hU_er), (Finset.mem_erase.1 hU_er).1⟩
        have hU_lt : U.card < subCount p.1 p.2 S := Finset.card_lt_card hU_ss
        dsimp only [expandGarbU] at ht_mem
        rw [List.mem_map] at ht_mem
        obtain ⟨t', ht', ht'_eq⟩ := ht_mem
        rw [← ht'_eq]
        have hspec := (Classical.choose_spec (bideProd_elemProdLeft_expand ps hnd_ps hlt_ps
          (partialSub p.1 p.2 U S) T B_mat (strictMono_partialSub p.1 p.2 U hS.1))).1 t' ht'
        refine ⟨by simp [hspec.1], ?_, ?_, hspec.2.2.2, Or.inl hU_lt⟩
        · intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          · exact hU_lt.le.trans (subCount_le_card p.1 p.2 S)
          · exact hspec.2.1 k hk
        · rcases partialSubSign_eq_one_or_neg_one p.1 p.2 U S with h1 | h1 <;>
            rcases hspec.2.2.1 with h2 | h2 <;> simp [h1, h2]
    · rw [hexpand]
      have hmain_eq :
          MvPolynomial.X (Sum.inl p) ^ subCount p.1 p.2 S *
            (MvPolynomial.C ((ε₁ : ℤ) : R₀) * bideProd (M_ps * B_mat) (subOp p.1 p.2 S) T) =
          MvPolynomial.monomial (pairExp ((p :: ps).map Sum.inl) (subCountList (p :: ps) S))
              ((ε₁ * ε₂ : ℤ) : R₀) *
            bideProd B_mat (applySubList (p :: ps) S) T +
          (L_main.map fun t ↦ MvPolynomial.monomial (pairExp ((p :: ps).map Sum.inl) t.hs)
            (t.sign : R₀) * bideProd B_mat t.tab T).sum := by
        dsimp only [M_ps]
        rw [hih, mul_add, mul_add]
        congr 1
        · rw [List.map_cons, subCountList_cons, pairExp_cons, applySubList_cons,
            ← mul_assoc (MvPolynomial.C _), ← mul_assoc (MvPolynomial.X _ ^ _),
            x_pow_mul_c_mul_monomial]
        · rw [mul_x_pow_c_sum_expPiece, List.map_map]; simp only [List.map_cons]; rfl
      have hgarb_eq :
          ∑ U ∈ (replacedRows p.1 p.2 S).powerset.erase (replacedRows p.1 p.2 S),
            MvPolynomial.X (Sum.inl p) ^ U.card *
              (MvPolynomial.C ((partialSubSign p.1 p.2 U S : ℤ) : R₀) *
                bideProd (M_ps * B_mat) (partialSub p.1 p.2 U S) T) =
          (L_garb.map fun t ↦ MvPolynomial.monomial (pairExp ((p :: ps).map Sum.inl) t.hs)
            (t.sign : R₀) * bideProd B_mat t.tab T).sum := by
        rw [finset_sum_eq_toList_map_sum]
        simp only [L_garb, List.map_flatMap, list_sum_flatMap]
        dsimp only [remU]
        refine congrArg List.sum (List.map_congr_left fun U _ ↦ ?_)
        have hUeq := (Classical.choose_spec (bideProd_elemProdLeft_expand ps hnd_ps hlt_ps
          (partialSub p.1 p.2 U S) T B_mat (strictMono_partialSub p.1 p.2 U hS.1))).2
        rw [hUeq, mul_x_pow_c_sum_expPiece, List.map_map]; simp only [List.map_cons]; rfl
      rw [hmain_eq, hgarb_eq, List.map_append, List.sum_append, add_assoc]

private lemma iterElem_right_expand {R₀ : Type*} [CommRing R₀] {n m : ℕ} {σ : YoungDiagram} :
    ∀ (todo done : List (Fin m × Fin m)),
      done.reverse ++ todo = orderedPairs m →
      ∀ (S : Tableau σ n) (T : Tableau σ m)
        (B_mat : Matrix (Fin n) (Fin m) (MvPolynomial (VarLX n m) R₀)),
        T.IsConjSemistandard → IterSubInv done T →
        ∃ (ε : ℤ) (L : List (ExpPiece σ m)),
          (ε = 1 ∨ ε = -1) ∧
          (∀ t ∈ L, t.hs.length = todo.length ∧ (∀ k ∈ t.hs, k ≤ σ.card) ∧
            (t.sign = 1 ∨ t.sign = -1) ∧ (∀ a, StrictMono (t.tab.row a)) ∧
            listLexLt t.hs (subCountList todo T)) ∧
          bideProd (B_mat * elemProdRight todo (fun q ↦ MvPolynomial.X (Sum.inr q))) S T =
            MvPolynomial.monomial (pairExp (todo.map Sum.inr) (subCountList todo T)) (ε : R₀) *
              bideProd B_mat S (applySubList todo T) +
            (L.map fun t ↦ MvPolynomial.monomial (pairExp (todo.map Sum.inr) t.hs) (t.sign : R₀) *
              bideProd B_mat S t.tab).sum
  | [], _, _, S, T, B_mat, _, _ => by
    refine ⟨1, [], Or.inl rfl, fun _ h ↦ absurd h (List.not_mem_nil), ?_⟩
    simp [elemProdRight_nil, applySubList_nil, subCountList_nil, pairExp_nil_left]
  | q :: qs, done, hsp, S, T, B_mat, hT, hinv => by
    have hnd_all : (q :: qs).Nodup :=
      (hsp ▸ nodup_orderedPairs m).sublist (List.sublist_append_right _ _)
    obtain ⟨_, hnd_qs⟩ := List.nodup_cons.1 hnd_all
    have hq_mem : q ∈ orderedPairs m := by
      rw [← hsp]; exact List.mem_append_right _ List.mem_cons_self
    have hq_lt : q.1 < q.2 := mem_orderedPairs.1 hq_mem
    have hq_ne : q.1 ≠ q.2 := ne_of_lt hq_lt
    have hlt_qs : ∀ p ∈ qs, p.1 < p.2 := fun p hp ↦ by
      apply mem_orderedPairs.1
      rw [← hsp]
      exact List.mem_append_right _ (List.mem_cons_of_mem q hp)
    have hdone_all : ∀ a b : Fin m, a < b → pairLexLt (a, b) q → (a, b) ∈ done := by
      intro a b hab hlt
      have hpw : (done.reverse ++ (q :: qs)).Pairwise pairLexLt := hsp ▸ pairwise_orderedPairs m
      have hmem : (a, b) ∈ done.reverse ++ (q :: qs) := by rw [hsp]; exact mem_orderedPairs.2 hab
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
    let M_qs := elemProdRight qs (fun p ↦ (MvPolynomial.X (Sum.inr p) :
      MvPolynomial (VarLX n m) R₀))
    have hexpand : bideProd (B_mat * elemProdRight (q :: qs) (fun p ↦ MvPolynomial.X (Sum.inr p)))
        S T =
        MvPolynomial.X (Sum.inr q) ^ (subCount q.1 q.2 T) *
          (MvPolynomial.C ((partialSubSign q.1 q.2 (replacedRows q.1 q.2 T) T : ℤ) : R₀) *
            bideProd (B_mat * M_qs) S (subOp q.1 q.2 T)) +
        ∑ U ∈ (replacedRows q.1 q.2 T).powerset.erase (replacedRows q.1 q.2 T),
          MvPolynomial.X (Sum.inr q) ^ U.card *
            (MvPolynomial.C ((partialSubSign q.1 q.2 U T : ℤ) : R₀) *
              bideProd (B_mat * M_qs) S (partialSub q.1 q.2 U T)) := by
      simp only [bideProd_eq, elemProdRight_cons, ← Matrix.mul_assoc, M_qs, map_intCast]
      exact lemma_34_elemMatrix_right hq_ne (MvPolynomial.X (Sum.inr q)) (B_mat * M_qs) S hT.1
    obtain ⟨ε₂, L₂, hε₂, hL₂, hih⟩ :=
      iterElem_right_expand qs (q :: done) hsp' S (subOp q.1 q.2 T) B_mat hT' hinv'
    let ε₁ := partialSubSign q.1 q.2 (replacedRows q.1 q.2 T) T
    let L_main : List (ExpPiece σ m) := L₂.map fun t ↦
      ⟨subCount q.1 q.2 T :: t.hs, ε₁ * t.sign, t.tab⟩
    let expandGarbU (U : Finset ℕ) : List (ExpPiece σ m) :=
      (Classical.choose (bideProd_elemProdRight_expand qs hnd_qs hlt_qs S
        (partialSub q.1 q.2 U T) B_mat (strictMono_partialSub q.1 q.2 U hT.1))).map fun t ↦
          ⟨U.card :: t.hs, partialSubSign q.1 q.2 U T * t.sign, t.tab⟩
    let remU := ((replacedRows q.1 q.2 T).powerset.erase (replacedRows q.1 q.2 T)).toList
    let L_garb := remU.flatMap expandGarbU
    refine ⟨ε₁ * ε₂, L_main ++ L_garb, ?_, ?_, ?_⟩
    · rcases partialSubSign_eq_one_or_neg_one q.1 q.2 (replacedRows q.1 q.2 T) T with h1 | h1 <;>
        rcases hε₂ with rfl | rfl <;> simp [ε₁, h1]
    · intro t ht
      rcases List.mem_append.1 ht with hm | hg
      · simp only [L_main, List.mem_map] at hm
        obtain ⟨t', ht', ht'_eq⟩ := hm
        rw [← ht'_eq]
        obtain ⟨hlen, hbnd, hsg, hst, hlex⟩ := hL₂ t' ht'
        refine ⟨by simp [hlen], ?_, ?_, hst, Or.inr ⟨rfl, hlex⟩⟩
        · intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          · exact subCount_le_card q.1 q.2 T
          · exact hbnd k hk
        · rcases partialSubSign_eq_one_or_neg_one q.1 q.2 (replacedRows q.1 q.2 T) T with
            h1 | h1 <;> rcases hsg with h2 | h2 <;> simp [ε₁, h1, h2]
      · simp only [L_garb, List.mem_flatMap] at hg
        obtain ⟨U, hU_mem, ht_mem⟩ := hg
        have hU_er := Finset.mem_toList.1 hU_mem
        have hU_ss : U ⊂ replacedRows q.1 q.2 T := Finset.ssubset_iff_subset_ne.2
          ⟨Finset.mem_powerset.1 (Finset.mem_of_mem_erase hU_er), (Finset.mem_erase.1 hU_er).1⟩
        have hU_lt : U.card < subCount q.1 q.2 T := Finset.card_lt_card hU_ss
        dsimp only [expandGarbU] at ht_mem
        rw [List.mem_map] at ht_mem
        obtain ⟨t', ht', ht'_eq⟩ := ht_mem
        rw [← ht'_eq]
        have hspec := (Classical.choose_spec (bideProd_elemProdRight_expand qs hnd_qs hlt_qs S
          (partialSub q.1 q.2 U T) B_mat (strictMono_partialSub q.1 q.2 U hT.1))).1 t' ht'
        refine ⟨by simp [hspec.1], ?_, ?_, hspec.2.2.2, Or.inl hU_lt⟩
        · intro k hk
          rcases List.mem_cons.1 hk with rfl | hk
          · exact hU_lt.le.trans (subCount_le_card q.1 q.2 T)
          · exact hspec.2.1 k hk
        · rcases partialSubSign_eq_one_or_neg_one q.1 q.2 U T with h1 | h1 <;>
            rcases hspec.2.2.1 with h2 | h2 <;> simp [h1, h2]
    · rw [hexpand]
      have hmain_eq :
          MvPolynomial.X (Sum.inr q) ^ subCount q.1 q.2 T *
            (MvPolynomial.C ((ε₁ : ℤ) : R₀) * bideProd (B_mat * M_qs) S (subOp q.1 q.2 T)) =
          MvPolynomial.monomial (pairExp ((q :: qs).map Sum.inr) (subCountList (q :: qs) T))
              ((ε₁ * ε₂ : ℤ) : R₀) *
            bideProd B_mat S (applySubList (q :: qs) T) +
          (L_main.map fun t ↦ MvPolynomial.monomial (pairExp ((q :: qs).map Sum.inr) t.hs)
            (t.sign : R₀) * bideProd B_mat S t.tab).sum := by
        dsimp only [M_qs]
        rw [hih, mul_add, mul_add]
        congr 1
        · rw [List.map_cons, subCountList_cons, pairExp_cons, applySubList_cons,
            ← mul_assoc (MvPolynomial.C _), ← mul_assoc (MvPolynomial.X _ ^ _),
            x_pow_mul_c_mul_monomial]
        · rw [mul_x_pow_c_sum_expPiece, List.map_map]; simp only [List.map_cons]; rfl
      have hgarb_eq :
          ∑ U ∈ (replacedRows q.1 q.2 T).powerset.erase (replacedRows q.1 q.2 T),
            MvPolynomial.X (Sum.inr q) ^ U.card *
              (MvPolynomial.C ((partialSubSign q.1 q.2 U T : ℤ) : R₀) *
                bideProd (B_mat * M_qs) S (partialSub q.1 q.2 U T)) =
          (L_garb.map fun t ↦ MvPolynomial.monomial (pairExp ((q :: qs).map Sum.inr) t.hs)
            (t.sign : R₀) * bideProd B_mat S t.tab).sum := by
        rw [finset_sum_eq_toList_map_sum]
        simp only [L_garb, List.map_flatMap, list_sum_flatMap]
        dsimp only [remU]
        refine congrArg List.sum (List.map_congr_left fun U _ ↦ ?_)
        have hUeq := (Classical.choose_spec (bideProd_elemProdRight_expand qs hnd_qs hlt_qs S
          (partialSub q.1 q.2 U T) B_mat (strictMono_partialSub q.1 q.2 U hT.1))).2
        rw [hUeq, mul_x_pow_c_sum_expPiece, List.map_map]; simp only [List.map_cons]; rfl
      rw [hmain_eq, hgarb_eq, List.map_append, List.sum_append, add_assoc]

/-! ### Lemma 35: Expansion of `f(M(Λ) X)` -/

/-- A remainder term produced by Lemma 35 in the expansion of `f(M(Λ) X)`. -/
structure LeftRemTerm (R : Type*) [CommRing R] (n m : ℕ) where
  /-- Scalar coefficient of the remainder term. -/
  coeff : R
  /-- Young diagram shape of the remainder bideterminant. -/
  shape : YoungDiagram
  /-- Exponent vector in the left elementary-matrix variables `Λ`. -/
  eVec : List ℕ
  /-- Left tableau of the remainder bideterminant. -/
  leftTab : Tableau shape n
  /-- Right tableau of the remainder bideterminant. -/
  rightTab : Tableau shape m

/-- **Lemma 35**: for any nonzero `f ∈ I_{n, m, r}^{det}` of degree `d`, `f(M(Λ) X)` expands into
a nonempty sum of leading anti-canonical terms `c_k Λ^{e_k} (\bar K_{σ_k} | T_k)(X)` with
distinct triples `(e_k, σ_k, T_k)`, plus remainder terms with strictly lexicographically smaller
`Λ`-exponents `e_ℓ < e_k` and matching shape `σ_ℓ = σ_k`. -/
theorem lemma_35_left_elem_expansion (R : Type*) [CommRing R] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) R} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r)) :
    let R₀ := MvPolynomial (Fin n × Fin m) R
    let X_A : Matrix (Fin n) (Fin m) (MvPolynomial (VarLX n m) R₀) :=
      (Matrix.mvPolynomialX (Fin n) (Fin m) R).map MvPolynomial.C
    let M_L : Matrix (Fin n) (Fin n) (MvPolynomial (VarLX n m) R₀) :=
      elemProdLeft (orderedPairs n) (fun p ↦ MvPolynomial.X (Sum.inl p))
    ∃ (A : Finset (StdBitableau n m)) (cA : StdBitableau n m → R)
      (eA : StdBitableau n m → List ℕ) (rem : List (LeftRemTerm R n m)),
      A.Nonempty ∧
      (∀ k ∈ A, cA k ≠ 0 ∧ r ≤ k.1.rowLen 0 ∧ k.1.card ≤ f.totalDegree ∧
        (eA k).length = (orderedPairs n).length ∧ (∀ x ∈ eA k, x ≤ f.totalDegree) ∧
        k.2.1.right.IsConjSemistandard) ∧
      (∀ k₁ ∈ A, ∀ k₂ ∈ A, eA k₁ = eA k₂ →
        ∀ hσ : k₁.1 = k₂.1, (hσ ▸ k₁.2.1.right) = k₂.2.1.right → k₁ = k₂) ∧
      (∀ t ∈ rem, r ≤ t.shape.rowLen 0 ∧ t.shape.card ≤ f.totalDegree ∧
        t.eVec.length = (orderedPairs n).length ∧ (∀ x ∈ t.eVec, x ≤ f.totalDegree) ∧
        (∀ a, StrictMono (t.leftTab.row a)) ∧ (∀ a, StrictMono (t.rightTab.row a)) ∧
        ∃ k ∈ A, t.shape = k.1 ∧ listLexLt t.eVec (eA k)) ∧
      MvPolynomial.aeval (fun ij : Fin n × Fin m ↦ (M_L * X_A) ij.1 ij.2) f =
        (∑ k ∈ A, MvPolynomial.monomial (pairExp ((orderedPairs n).map Sum.inl) (eA k))
          (MvPolynomial.C (cA k) *
            bideterminant R (antiCanonicalTableau k.1 n
              (rowLen_zero_le_of_isConjSemistandard k.2.2.1)) k.2.1.right)) +
        (rem.map fun t ↦ MvPolynomial.monomial (pairExp ((orderedPairs n).map Sum.inl) t.eVec)
          (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab)).sum := by
  classical
  intro R₀ X_A M_L
  obtain ⟨B, c, hB_ne, hB_prop, hf_eq⟩ :=
    exists_stdBide_repr_of_mem_determinantalIdeal R hf0 hfI
  let eA : StdBitableau n m → List ℕ := fun b ↦ subCountList (orderedPairs n) b.2.1.left
  have hexp := fun (b : StdBitableau n m) ↦ iterElem_left_expand (R₀ := R₀) (orderedPairs n) []
    rfl b.2.1.left b.2.1.right X_A b.2.2.1 (fun _ h ↦ absurd h (List.not_mem_nil))
  choose ε L hε hL hbid using hexp
  let cA : StdBitableau n m → R := fun b ↦ (ε b : R) * c b
  let remB (b : StdBitableau n m) : List (LeftRemTerm R n m) :=
    (L b).map fun t ↦ ⟨(t.sign : R) * c b, b.1, t.hs, t.tab, b.2.1.right⟩
  let rem : List (LeftRemTerm R n m) := B.toList.flatMap remB
  refine ⟨B, cA, eA, rem, hB_ne, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨hcb, hbr, hbd⟩ := hB_prop b hb
    refine ⟨?_, hbr, hbd, length_subCountList _ _, fun x hx ↦ ?_, b.2.2.2⟩
    · rcases hε b with h1 | h1 <;> simp [cA, h1, hcb]
    · suffices ∀ (ps : List (Fin n × Fin n)) (S : Tableau b.1 n),
          ∀ x ∈ subCountList ps S, x ≤ b.1.card from
        (this (orderedPairs n) b.2.1.left x hx).trans hbd
      intro ps S x hx
      induction ps generalizing S with
      | nil => simp [subCountList_nil] at hx
      | cons p ps ih =>
        simp only [subCountList_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact subCount_le_card p.1 p.2 S
        · exact ih (subOp p.1 p.2 S) hx
  · intro k₁ _ k₂ _ he hσ hT
    rcases k₁ with ⟨σ₁, ⟨⟨S₁, T₁⟩, hst₁⟩⟩
    rcases k₂ with ⟨σ₂, ⟨⟨S₂, T₂⟩, hst₂⟩⟩
    dsimp only at hσ
    subst hσ
    dsimp only [eA] at he hT
    subst hT
    have hSl : S₁ = S₂ := lemma_32_determined_by_hSeq hst₁.1 hst₂.1 he
    congr 1
    exact Subtype.ext (Bitableau.ext hSl rfl)
  · intro t ht
    simp only [rem, List.mem_flatMap, remB, List.mem_map] at ht
    obtain ⟨b, hb_mem, t', ht', rfl⟩ := ht
    have hb := Finset.mem_toList.1 hb_mem
    obtain ⟨_, hbr, hbd⟩ := hB_prop b hb
    obtain ⟨hlen, hbnd, _, hst, hlex⟩ := hL b t' ht'
    refine ⟨hbr, hbd, hlen, fun x hx ↦ (hbnd x hx).trans hbd, hst, b.2.2.2.1, b, hb, rfl, hlex⟩
  · conv_lhs => rw [hf_eq, map_sum]
    have hterm : ∀ b ∈ B,
        (MvPolynomial.aeval fun ij ↦ (M_L * X_A) ij.1 ij.2)
          (c b • bideterminant R b.2.1.left b.2.1.right) =
        MvPolynomial.monomial (pairExp ((orderedPairs n).map Sum.inl) (eA b))
          (MvPolynomial.C (cA b) * bideterminant R (antiCanonicalTableau b.1 n
            (rowLen_zero_le_of_isConjSemistandard b.2.2.1)) b.2.1.right) +
        ((remB b).map fun t ↦ MvPolynomial.monomial (pairExp ((orderedPairs n).map Sum.inl) t.eVec)
          (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab)).sum := by
      intro b hb
      rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R R₀ _,
        MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      have hbid_ae : (MvPolynomial.aeval fun ij : Fin n × Fin m ↦ (M_L * X_A) ij.1 ij.2)
          (bideterminant R b.2.1.left b.2.1.right) =
          bideProd (M_L * X_A) b.2.1.left b.2.1.right := by
        rw [aeval_bideterminant]; rfl
      rw [hbid_ae]
      change MvPolynomial.C (MvPolynomial.C (c b)) * bideProd (M_L * X_A) b.2.1.left b.2.1.right =
        _
      rw [hbid b, mul_add]
      have hbideC : ∀ (S : Tableau b.1 n) (T : Tableau b.1 m),
          bideProd X_A S T = MvPolynomial.C (bideterminant R S T) := by
        intro S T
        simp only [bideProd_eq, bideterminant_eq, map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Matrix.mvPolynomialMinor_eq_det_submatrix, RingHom.map_det]
        congr 1
      have hmul_mon : ∀ (a : R) (k : ℤ) (e : VarLX n m →₀ ℕ) (S : Tableau b.1 n)
          (T : Tableau b.1 m),
          MvPolynomial.C (MvPolynomial.C a) *
            (MvPolynomial.monomial e ((k : R₀)) * bideProd X_A S T) =
          MvPolynomial.monomial e (MvPolynomial.C ((k : R) * a) * bideterminant R S T) := by
        intro a k e S T
        rw [hbideC S T, ← mul_assoc, MvPolynomial.C_mul_monomial,
          mul_comm _ (MvPolynomial.C (bideterminant R S T)), MvPolynomial.C_mul_monomial]
        congr 1
        rw [map_mul, map_intCast]
        ring
      rw [lemma_33_full_iterSub_eq_antiCanonical (rowLen_zero_le_of_isConjSemistandard b.2.2.1)
        b.2.2.1, hmul_mon]
      congr 1
      rw [mul_list_sum]
      simp only [remB, List.map_map, Function.comp_def]
      refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
      exact hmul_mon (c b) t.sign (pairExp ((orderedPairs n).map Sum.inl) t.hs) t.tab b.2.1.right
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [finset_sum_eq_toList_map_sum]
    simp only [rem, remB, List.map_flatMap, list_sum_flatMap, List.map_map]

/-! ### Lemma 36: Expansion of `f(M(Λ) X N(Ξ))` -/

/-- A remainder term produced by Lemma 36 (or Corollary 37) in the expansion of `f(M(Λ) X N(Ξ))`. -/
structure TwoSidedRemTerm (R : Type*) [CommRing R] (n m : ℕ) where
  /-- Scalar coefficient of the remainder term. -/
  coeff : R
  /-- Young diagram shape of the remainder bideterminant. -/
  shape : YoungDiagram
  /-- Exponent vector in the left elementary-matrix variables `Λ`. -/
  eVec : List ℕ
  /-- Exponent vector in the right elementary-matrix variables `Ξ`. -/
  fVec : List ℕ
  /-- Left tableau of the remainder bideterminant. -/
  leftTab : Tableau shape n
  /-- Right tableau of the remainder bideterminant. -/
  rightTab : Tableau shape m

/-- **Lemma 36**: for any nonzero `f ∈ I_{n, m, r}^{det}` of degree `d`, `f(M(Λ) X N(Ξ))` expands
into a nonempty sum of leading anti-canonical terms
`c_k Λ^{e_k} Ξ^{f_k} (\bar K_{σ_k} | \bar K_{σ_k})(X)` with distinct triples `(e_k, f_k, σ_k)`,
plus remainder terms with strictly lexicographically smaller `(e_ℓ, f_ℓ) < (e_k, f_k)` and
matching shape `σ_ℓ = σ_k`. -/
theorem lemma_36_two_sided_elem_expansion (R : Type*) [CommRing R] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) R} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r)) :
    let R₀ := MvPolynomial (Fin n × Fin m) R
    let X_A :
        Matrix (Fin n) (Fin m) (MvPolynomial (VarLX n m) R₀) :=
      (Matrix.mvPolynomialX (Fin n) (Fin m) R).map MvPolynomial.C
    let M_L : Matrix (Fin n) (Fin n) (MvPolynomial (VarLX n m) R₀) :=
      elemProdLeft (orderedPairs n) (fun p ↦ MvPolynomial.X (Sum.inl p))
    let M_R : Matrix (Fin m) (Fin m) (MvPolynomial (VarLX n m) R₀) :=
      elemProdRight (orderedPairs m) (fun q ↦ MvPolynomial.X (Sum.inr q))
    ∃ (A : Finset (StdBitableau n m)) (cA : StdBitableau n m → R)
      (eA fA : StdBitableau n m → List ℕ) (rem : List (TwoSidedRemTerm R n m)),
      A.Nonempty ∧
      (∀ k ∈ A, cA k ≠ 0 ∧ r ≤ k.1.rowLen 0 ∧ k.1.card ≤ f.totalDegree ∧
        (eA k).length = (orderedPairs n).length ∧ (∀ x ∈ eA k, x ≤ f.totalDegree) ∧
        (fA k).length = (orderedPairs m).length ∧ (∀ x ∈ fA k, x ≤ f.totalDegree)) ∧
      (∀ k₁ ∈ A, ∀ k₂ ∈ A, (eA k₁, fA k₁, k₁.1) = (eA k₂, fA k₂, k₂.1) → k₁ = k₂) ∧
      (∀ t ∈ rem, r ≤ t.shape.rowLen 0 ∧ t.shape.card ≤ f.totalDegree ∧
        t.eVec.length = (orderedPairs n).length ∧ (∀ x ∈ t.eVec, x ≤ f.totalDegree) ∧
        t.fVec.length = (orderedPairs m).length ∧ (∀ x ∈ t.fVec, x ≤ f.totalDegree) ∧
        (∀ a, StrictMono (t.leftTab.row a)) ∧ (∀ a, StrictMono (t.rightTab.row a)) ∧
        ∃ k ∈ A, t.shape = k.1 ∧ listLexLt (t.eVec ++ t.fVec) (eA k ++ fA k)) ∧
      MvPolynomial.aeval (fun ij : Fin n × Fin m ↦ (M_L * X_A * M_R) ij.1 ij.2) f =
        (∑ k ∈ A, MvPolynomial.monomial
          (pairExp ((orderedPairs n).map Sum.inl) (eA k) +
            pairExp ((orderedPairs m).map Sum.inr) (fA k))
          (MvPolynomial.C (cA k) * bideterminant R
            (antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
            (antiCanonicalTableau k.1 m (rowLen_zero_le_of_isConjSemistandard k.2.2.2)))) +
        (rem.map fun t ↦ MvPolynomial.monomial
          (pairExp ((orderedPairs n).map Sum.inl) t.eVec +
            pairExp ((orderedPairs m).map Sum.inr) t.fVec)
          (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab)).sum := by
  classical
  intro R₀ X_A M_L M_R
  obtain ⟨A, cA₁, eA, rem₁, hA_ne, hA₁, huniq₁, hrem₁, h35⟩ :=
    lemma_35_left_elem_expansion R hf0 hfI
  let subR : MvPolynomial (VarLX n m) R₀ →+* MvPolynomial (VarLX n m) R₀ :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.aeval (R := R)
        (fun ij : Fin n × Fin m ↦ (X_A * M_R) ij.1 ij.2)).toRingHom
      MvPolynomial.X
  have hsubR_comp :
      subR.comp (MvPolynomial.aeval (R := R)
        (fun ij : Fin n × Fin m ↦ (M_L * X_A) ij.1 ij.2)).toRingHom =
      (MvPolynomial.aeval (R := R)
        (fun ij : Fin n × Fin m ↦ (M_L * X_A * M_R) ij.1 ij.2)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, subR]
      rw [IsScalarTower.algebraMap_apply R R₀ (MvPolynomial (VarLX n m) R₀),
        MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.coe_coe,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply R R₀ (MvPolynomial (VarLX n m) R₀),
        MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
    · intro ij
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      have hML : M_L.map subR = M_L := by
        clear h35
        suffices ∀ ps : List (Fin n × Fin n),
            (elemProdLeft ps (fun p ↦ (MvPolynomial.X (Sum.inl p) :
              MvPolynomial (VarLX n m) R₀))).map subR =
            elemProdLeft ps (fun p ↦ MvPolynomial.X (Sum.inl p)) from this (orderedPairs n)
        intro ps
        induction ps with
        | nil =>
          ext i j; by_cases h : i = j <;> simp [elemProdLeft_nil, h]
        | cons p ps ih =>
          simp only [elemProdLeft_cons, Matrix.map_mul, ih]
          congr 1
          ext i j
          simp only [Matrix.map_apply, elemMatrix_eq, Matrix.add_apply, Matrix.one_apply,
            Matrix.single, Matrix.of_apply]
          split_ifs <;> simp [subR]
      have hXA : X_A.map subR = X_A * M_R := by
        apply Matrix.ext
        intro a b
        simp only [Matrix.map_apply, X_A, subR, MvPolynomial.eval₂Hom_C]
        change (MvPolynomial.aeval (R := R) _) (MvPolynomial.X (a, b)) = _
        rw [MvPolynomial.aeval_X]
      have hmat : (M_L * X_A).map subR = M_L * X_A * M_R := by
        rw [Matrix.map_mul, hML, hXA, Matrix.mul_assoc]
      exact (congrFun (congrFun hmat ij.1) ij.2).symm ▸ rfl
  have hsubR_f :
      (MvPolynomial.aeval fun ij : Fin n × Fin m ↦ (M_L * X_A * M_R) ij.1 ij.2) f =
        subR ((MvPolynomial.aeval fun ij : Fin n × Fin m ↦ (M_L * X_A) ij.1 ij.2) f) := by
    exact (congrFun (congrArg DFunLike.coe hsubR_comp) f).symm
  let fA : StdBitableau n m → List ℕ := fun k ↦ subCountList (orderedPairs m) k.2.1.right
  have hexpA := fun (k : StdBitableau n m) (hk : k ∈ A) ↦
    iterElem_right_expand (R₀ := R₀) (orderedPairs m) [] rfl
      (antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
      k.2.1.right X_A (hA₁ k hk).2.2.2.2.2 (fun _ h ↦ absurd h (List.not_mem_nil))
  have hexpR := fun (t : LeftRemTerm R n m) (ht : t ∈ rem₁) ↦
    bideProd_elemProdRight_expand (R₀ := R₀) (orderedPairs m) (nodup_orderedPairs m)
      (fun _ h ↦ mem_orderedPairs.1 h) t.leftTab t.rightTab X_A (hrem₁ t ht).2.2.2.2.2.1
  have hk_ex : ∀ k ∈ A, ∃ (ε : ℤ) (L : List (ExpPiece k.1 m)),
      (ε = 1 ∨ ε = -1) ∧
      (∀ t ∈ L, t.hs.length = (orderedPairs m).length ∧ (∀ x ∈ t.hs, x ≤ k.1.card) ∧
        (t.sign = 1 ∨ t.sign = -1) ∧ (∀ a, StrictMono (t.tab.row a)) ∧
        listLexLt t.hs (fA k)) ∧
      bideProd (X_A * M_R)
          (antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
          k.2.1.right =
        MvPolynomial.monomial (pairExp ((orderedPairs m).map Sum.inr) (fA k)) (ε : R₀) *
          bideProd X_A
            (antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
            (antiCanonicalTableau k.1 m (rowLen_zero_le_of_isConjSemistandard k.2.2.2)) +
        (L.map fun t ↦ MvPolynomial.monomial (pairExp ((orderedPairs m).map Sum.inr) t.hs)
          (t.sign : R₀) * bideProd X_A
            (antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
            t.tab).sum := by
    intro k hk
    obtain ⟨ε, L, hε, hL, hbid⟩ := hexpA k hk
    rw [lemma_33_full_iterSub_eq_antiCanonical (rowLen_zero_le_of_isConjSemistandard k.2.2.2)
      (hA₁ k hk).2.2.2.2.2] at hbid
    exact ⟨ε, L, hε, hL, hbid⟩
  choose! εA LA hεA hLA hbidA using hk_ex
  choose! LR hLR hbidR using hexpR
  let cA : StdBitableau n m → R := fun k ↦ (εA k : R) * cA₁ k
  let remA : List (TwoSidedRemTerm R n m) :=
    A.toList.flatMap fun k ↦ (LA k).map fun t ↦
      ⟨(t.sign : R) * cA₁ k, k.1, eA k, t.hs,
        antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1), t.tab⟩
  let remR : List (TwoSidedRemTerm R n m) :=
    rem₁.flatMap fun s ↦ (LR s).map fun t ↦
      ⟨(t.sign : R) * s.coeff, s.shape, s.eVec, t.hs, s.leftTab, t.tab⟩
  refine ⟨A, cA, eA, fA, remA ++ remR, hA_ne, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hc, hr, hd, hel, heb, _⟩ := hA₁ k hk
    refine ⟨?_, hr, hd, hel, heb, length_subCountList _ _, fun x hx ↦ ?_⟩
    · rcases hεA k hk with h1 | h1 <;> simp [cA, h1, hc]
    · suffices ∀ (ps : List (Fin m × Fin m)) (T : Tableau k.1 m),
          ∀ x ∈ subCountList ps T, x ≤ k.1.card from
        (this (orderedPairs m) k.2.1.right x hx).trans hd
      intro ps T x hx
      induction ps generalizing T with
      | nil => simp [subCountList_nil] at hx
      | cons q qs ih =>
        simp only [subCountList_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact subCount_le_card q.1 q.2 T
        · exact ih (subOp q.1 q.2 T) hx
  · intro k₁ hk₁ k₂ hk₂ heq
    have he := congrArg Prod.fst heq
    have hf := congrArg (fun x ↦ x.2.1) heq
    have hs := congrArg (fun x ↦ x.2.2) heq
    dsimp only at he hf hs
    have hT₁ := (hA₁ k₁ hk₁).2.2.2.2.2
    have hT₂ := (hA₁ k₂ hk₂).2.2.2.2.2
    rcases k₁ with ⟨σ₁, ⟨⟨S₁, T₁⟩, hst₁⟩⟩
    rcases k₂ with ⟨σ₂, ⟨⟨S₂, T₂⟩, hst₂⟩⟩
    dsimp only at hs
    subst hs
    dsimp only [fA] at hf
    have hTr : T₁ = T₂ := lemma_32_determined_by_hSeq hT₁ hT₂ hf
    exact huniq₁ _ hk₁ _ hk₂ he rfl hTr
  · intro t ht
    rcases List.mem_append.1 ht with ha | hr
    · simp only [remA, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨k, hk_mem, t', ht', rfl⟩ := ha
      have hk := Finset.mem_toList.1 hk_mem
      obtain ⟨_, hkr, hkd, hkel, hkeb, _⟩ := hA₁ k hk
      obtain ⟨hfl, hfb, _, hTm, hlex⟩ := hLA k hk t' ht'
      have hSm := (isConjSemistandard_antiCanonicalTableau k.1 n
        (rowLen_zero_le_of_isConjSemistandard k.2.2.1)).1
      refine ⟨hkr, hkd, hkel, hkeb, hfl, fun x hx ↦ (hfb x hx).trans hkd, hSm, hTm,
        k, hk, rfl, listLexLt_append_right hlex⟩
    · simp only [remR, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨s, hs_mem, t', ht', rfl⟩ := hr
      obtain ⟨hsr, hsd, hsel, hseb, hSm, _, k, hk, hsh, hlex⟩ := hrem₁ s hs_mem
      obtain ⟨hfl, hfb, _, hTm⟩ := hLR s hs_mem t' ht'
      refine ⟨hsr, hsd, hsel, hseb, hfl, fun x hx ↦ (hfb x hx).trans hsd, hSm, hTm,
        k, hk, hsh, ?_⟩
      refine listLexLt_append_left ?_ hlex
      exact hsel.trans (hA₁ k hk).2.2.2.1.symm
  · have hbideC : ∀ {σ : YoungDiagram} (S : Tableau σ n) (T : Tableau σ m),
        bideProd X_A S T = MvPolynomial.C (bideterminant R S T) := by
      intro σ S T
      simp only [bideProd_eq, bideterminant_eq, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Matrix.mvPolynomialMinor_eq_det_submatrix, RingHom.map_det]
      congr 1
    have hsubR_mon : ∀ {σ : YoungDiagram} (eL : VarLX n m →₀ ℕ) (a : R)
        (S : Tableau σ n) (T : Tableau σ m),
        subR (MvPolynomial.monomial eL (MvPolynomial.C a * bideterminant R S T)) =
          MvPolynomial.monomial eL 1 *
            ((MvPolynomial.C : R₀ →+* MvPolynomial (VarLX n m) R₀) (MvPolynomial.C a) *
              bideProd (X_A * M_R) S T) := by
      intro σ eL a S T
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
        map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply R R₀ (MvPolynomial (VarLX n m) R₀),
        MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      have hbid_eval :
          (MvPolynomial.aeval (R := R)
            (fun ij : Fin n × Fin m ↦ (X_A * M_R) ij.1 ij.2)) (bideterminant R S T) =
          bideProd (X_A * M_R) S T := aeval_bideterminant (X_A * M_R) S T
      rw [hbid_eval]
      have hprod_eq : subR (eL.prod fun v k ↦ MvPolynomial.X v ^ k) =
          MvPolynomial.monomial eL (1 : R₀) := by
        rw [Finsupp.prod, map_prod]
        have hx_eq : ∀ v ∈ eL.support,
            subR (MvPolynomial.X v ^ eL v) = MvPolynomial.X v ^ eL v := by
          intro v _; simp [subR]
        rw [Finset.prod_congr rfl hx_eq, ← Finsupp.prod, MvPolynomial.monomial_eq,
          map_one, one_mul]
      change MvPolynomial.C (MvPolynomial.C a) * bideProd (X_A * M_R) S T *
        subR (eL.prod fun v k ↦ MvPolynomial.X v ^ k) = _
      rw [hprod_eq, mul_comm]
    have hmerge : ∀ {σ : YoungDiagram} (a : R) (cZ : ℤ) (e₁ e₂ : VarLX n m →₀ ℕ)
        (S : Tableau σ n) (T : Tableau σ m),
        MvPolynomial.monomial e₁ (1 : R₀) *
          ((MvPolynomial.C : R₀ →+* MvPolynomial (VarLX n m) R₀) (MvPolynomial.C a) *
            (MvPolynomial.monomial e₂ (cZ : R₀) * bideProd X_A S T)) =
        MvPolynomial.monomial (e₁ + e₂) (MvPolynomial.C ((cZ : R) * a) * bideterminant R S T) := by
      intro σ a cZ e₁ e₂ S T
      rw [hbideC S T]
      have h1 : MvPolynomial.monomial e₂ (cZ : R₀) *
            (MvPolynomial.C : R₀ →+* MvPolynomial (VarLX n m) R₀) (bideterminant R S T) =
          MvPolynomial.monomial e₂ ((cZ : R₀) * bideterminant R S T) := by
        rw [mul_comm, MvPolynomial.C_mul_monomial, mul_comm]
      rw [h1, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 1
      rw [map_mul, map_intCast]
      ring
    rw [hsubR_f, h35, map_add, map_sum]
    have hsubA :
        ∑ k ∈ A, subR (MvPolynomial.monomial (pairExp ((orderedPairs n).map Sum.inl) (eA k))
          (MvPolynomial.C (cA₁ k) * bideterminant R (antiCanonicalTableau k.1 n
            (rowLen_zero_le_of_isConjSemistandard k.2.2.1)) k.2.1.right)) =
        (∑ k ∈ A, MvPolynomial.monomial
          (pairExp ((orderedPairs n).map Sum.inl) (eA k) +
            pairExp ((orderedPairs m).map Sum.inr) (fA k))
          (MvPolynomial.C (cA k) * bideterminant R
            (antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
            (antiCanonicalTableau k.1 m (rowLen_zero_le_of_isConjSemistandard k.2.2.2)))) +
        (remA.map fun t ↦ MvPolynomial.monomial
          (pairExp ((orderedPairs n).map Sum.inl) t.eVec +
            pairExp ((orderedPairs m).map Sum.inr) t.fVec)
          (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab)).sum := by
      have hterm : ∀ k ∈ A,
          subR (MvPolynomial.monomial (pairExp ((orderedPairs n).map Sum.inl) (eA k))
            (MvPolynomial.C (cA₁ k) * bideterminant R (antiCanonicalTableau k.1 n
              (rowLen_zero_le_of_isConjSemistandard k.2.2.1)) k.2.1.right)) =
          MvPolynomial.monomial
            (pairExp ((orderedPairs n).map Sum.inl) (eA k) +
              pairExp ((orderedPairs m).map Sum.inr) (fA k))
            (MvPolynomial.C (cA k) * bideterminant R
              (antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
              (antiCanonicalTableau k.1 m (rowLen_zero_le_of_isConjSemistandard k.2.2.2))) +
          ((LA k).map fun t ↦ MvPolynomial.monomial
            (pairExp ((orderedPairs n).map Sum.inl) (eA k) +
              pairExp ((orderedPairs m).map Sum.inr) t.hs)
            (MvPolynomial.C ((t.sign : R) * cA₁ k) * bideterminant R
              (antiCanonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
              t.tab)).sum := by
        intro k hk
        rw [hsubR_mon, hbidA k hk, mul_add, mul_add]
        congr 1
        · exact hmerge _ _ _ _ _ _
        · rw [mul_list_sum, mul_list_sum]
          simp only [List.map_map, Function.comp_def]
          refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
          exact hmerge _ _ _ _ _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [finset_sum_eq_toList_map_sum]
      simp only [remA, List.map_flatMap, list_sum_flatMap, List.map_map]
      rfl
    have hsubR_rem :
        subR ((rem₁.map fun t ↦ MvPolynomial.monomial (pairExp ((orderedPairs n).map Sum.inl)
          t.eVec) (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab)).sum) =
        (remR.map fun t ↦ MvPolynomial.monomial
          (pairExp ((orderedPairs n).map Sum.inl) t.eVec +
            pairExp ((orderedPairs m).map Sum.inr) t.fVec)
          (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab)).sum := by
      have map_list_sum : ∀ l : List (MvPolynomial (VarLX n m) R₀), subR l.sum = (l.map subR).sum :=
        fun l ↦ by induction l with | nil => simp | cons a as ih => simp [ih]
      rw [map_list_sum, List.map_map]
      simp only [remR, List.map_flatMap, list_sum_flatMap]
      have hlist : ∀ l : List (LeftRemTerm R n m),
          (∀ s ∈ l, s ∈ rem₁) →
          ((l.map (subR ∘ fun t ↦ MvPolynomial.monomial (pairExp ((orderedPairs n).map Sum.inl)
            t.eVec) (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab))).sum) =
          (l.map fun s ↦ ((LR s).map fun t ↦ MvPolynomial.monomial
            (pairExp ((orderedPairs n).map Sum.inl) s.eVec +
              pairExp ((orderedPairs m).map Sum.inr) t.hs)
            (MvPolynomial.C ((t.sign : R) * s.coeff) *
              bideterminant R s.leftTab t.tab)).sum).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons s ss ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          congr 1
          · have hs := hl s List.mem_cons_self
            rw [hsubR_mon, hbidR s hs, mul_list_sum, mul_list_sum]
            simp only [List.map_map, Function.comp_def]
            refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
            exact hmerge _ _ _ _ _ _
          · exact ih fun s' hs' ↦ hl s' (List.mem_cons_of_mem s hs')
      simpa [List.map_map, Function.comp_def] using hlist rem₁ fun _ h ↦ h
    rw [hsubA, hsubR_rem, List.map_append, List.sum_append]
    abel

/-! ### Anti-diagonal conjugation and Corollary 37 -/

/-- Reversal permutation `i ↦ k - 1 - i` on `Fin k`. -/
@[expose] def revPerm (k : ℕ) : Equiv.Perm (Fin k) where
  toFun i := ⟨k - 1 - i.val, by omega⟩
  invFun i := ⟨k - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by have := i.isLt; simp; omega)
  right_inv i := Fin.ext (by have := i.isLt; simp; omega)

@[simp] theorem revPerm_apply (k : ℕ) (i : Fin k) :
    (revPerm k i).val = k - 1 - i.val := rfl

@[simp] theorem revPerm_revPerm (k : ℕ) (i : Fin k) :
    revPerm k (revPerm k i) = i := (revPerm k).left_inv i

/-- The `k × k` anti-diagonal permutation matrix `J_k` with `1`'s along the anti-diagonal. -/
@[expose] def antiDiagMatrix (A : Type*) [CommRing A] (k : ℕ) : Matrix (Fin k) (Fin k) A :=
  Matrix.of fun i j ↦ if revPerm k i = j then 1 else 0

theorem antiDiagMatrix_apply {A : Type*} [CommRing A] (k : ℕ) (i j : Fin k) :
    antiDiagMatrix A k i j = if revPerm k i = j then 1 else 0 := rfl

theorem antiDiagMatrix_mul_antiDiagMatrix {A : Type*} [CommRing A] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) A) (i : Fin n) (j : Fin m) :
    (antiDiagMatrix A n * M * antiDiagMatrix A m) i j = M (revPerm n i) (revPerm m j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (revPerm m j)]
  · simp only [antiDiagMatrix, Matrix.of_apply, revPerm_revPerm, ↓reduceIte, mul_one,
      Matrix.mul_apply]
    rw [Finset.sum_eq_single (revPerm n i)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro b _ hb
    have hne : revPerm m b ≠ j :=
      fun h ↦ hb ((revPerm m).injective (h ▸ (revPerm_revPerm m j).symm))
    simp [antiDiagMatrix, hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Conjugating a tableau `S` by reversing entry indices (`revPerm n`) and reversing column order
within each row (`revPerm (σ.rowLen i)`). -/
@[expose] def revColTableau {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) : Tableau σ n where
  row i j := revPerm n (S.row i (revPerm (σ.rowLen i) j))

theorem strictMono_revColTableau {σ : YoungDiagram} {n : ℕ} {S : Tableau σ n}
    (hS : ∀ a, StrictMono (S.row a)) (a : ℕ) : StrictMono ((revColTableau S).row a) := by
  intro j₁ j₂ hj
  have hrev_j : revPerm (σ.rowLen a) j₂ < revPerm (σ.rowLen a) j₁ := by
    simp only [Fin.lt_def, revPerm_apply]
    have := j₁.isLt; have := j₂.isLt; have := Fin.lt_def.1 hj; omega
  have hs := hS a hrev_j
  simp only [revColTableau, Fin.lt_def, revPerm_apply] at hs ⊢
  have h1 := (S.row a (revPerm (σ.rowLen a) j₁)).isLt
  have h2 := (S.row a (revPerm (σ.rowLen a) j₂)).isLt
  have hslt := Fin.lt_def.1 hs
  omega

theorem revColTableau_antiCanonical {σ : YoungDiagram} {n : ℕ} (hn : σ.rowLen 0 ≤ n) :
    revColTableau (antiCanonicalTableau σ n hn) = canonicalTableau σ n hn := by
  apply Tableau.ext_of_lt_colLen
  intro i _ j
  apply Fin.ext
  have hle : σ.rowLen i ≤ n := (σ.rowLen_anti 0 i (Nat.zero_le i)).trans hn
  have hj := j.isLt
  simp only [revColTableau, antiCanonicalTableau_row, canonicalTableau_row, revPerm_apply]
  omega

theorem bideProd_antiDiag {A : Type*} [CommRing A] {σ : YoungDiagram} {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) A) (S : Tableau σ n) (T : Tableau σ m) :
    bideProd (antiDiagMatrix A n * M * antiDiagMatrix A m) S T =
      bideProd M (revColTableau S) (revColTableau T) := by
  rw [bideProd_eq, bideProd_eq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsub : (antiDiagMatrix A n * M * antiDiagMatrix A m).submatrix (S.row i) (T.row i) =
      (M.submatrix ((revColTableau S).row i) ((revColTableau T).row i)).submatrix
        (revPerm (σ.rowLen i)) (revPerm (σ.rowLen i)) := by
    ext a b
    simp [Matrix.submatrix_apply, antiDiagMatrix_mul_antiDiagMatrix, revColTableau]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- **Corollary 37**: expanding `f(M(Λ) J_n X J_m N(Ξ))` converts the anti-canonical terms of
Lemma 36 into canonical standard bideterminants `(K_σ | K_σ)(X)`. -/
theorem corollary_37_canonical_expansion (R : Type*) [CommRing R] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) R} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r)) :
    let R₀ := MvPolynomial (Fin n × Fin m) R
    let X_A : Matrix (Fin n) (Fin m) (MvPolynomial (VarLX n m) R₀) :=
      (Matrix.mvPolynomialX (Fin n) (Fin m) R).map MvPolynomial.C
    let M_L :
        Matrix (Fin n) (Fin n) (MvPolynomial (VarLX n m) R₀) :=
      elemProdLeft (orderedPairs n) (fun p ↦ MvPolynomial.X (Sum.inl p))
    let M_R : Matrix (Fin m) (Fin m) (MvPolynomial (VarLX n m) R₀) :=
      elemProdRight (orderedPairs m) (fun q ↦ MvPolynomial.X (Sum.inr q))
    let J_n := antiDiagMatrix (MvPolynomial (VarLX n m) R₀) n
    let J_m := antiDiagMatrix (MvPolynomial (VarLX n m) R₀) m
    ∃ (A : Finset (StdBitableau n m)) (cA : StdBitableau n m → R)
      (eA fA : StdBitableau n m → List ℕ) (rem : List (TwoSidedRemTerm R n m)),
      A.Nonempty ∧
      (∀ k ∈ A, cA k ≠ 0 ∧ r ≤ k.1.rowLen 0 ∧ k.1.card ≤ f.totalDegree ∧
        (eA k).length = (orderedPairs n).length ∧ (∀ x ∈ eA k, x ≤ f.totalDegree) ∧
        (fA k).length = (orderedPairs m).length ∧ (∀ x ∈ fA k, x ≤ f.totalDegree)) ∧
      (∀ k₁ ∈ A, ∀ k₂ ∈ A, (eA k₁, fA k₁, k₁.1) = (eA k₂, fA k₂, k₂.1) → k₁ = k₂) ∧
      (∀ t ∈ rem, r ≤ t.shape.rowLen 0 ∧ t.shape.card ≤ f.totalDegree ∧
        t.eVec.length = (orderedPairs n).length ∧ (∀ x ∈ t.eVec, x ≤ f.totalDegree) ∧
        t.fVec.length = (orderedPairs m).length ∧ (∀ x ∈ t.fVec, x ≤ f.totalDegree) ∧
        (∀ a, StrictMono (t.leftTab.row a)) ∧ (∀ a, StrictMono (t.rightTab.row a)) ∧
        ∃ k ∈ A, t.shape = k.1 ∧ listLexLt (t.eVec ++ t.fVec) (eA k ++ fA k)) ∧
      MvPolynomial.aeval (fun ij : Fin n × Fin m ↦ (M_L * J_n * X_A * J_m * M_R) ij.1 ij.2) f =
        (∑ k ∈ A, MvPolynomial.monomial
          (pairExp ((orderedPairs n).map Sum.inl) (eA k) +
            pairExp ((orderedPairs m).map Sum.inr) (fA k))
          (MvPolynomial.C (cA k) * bideterminant R
            (canonicalTableau k.1 n (rowLen_zero_le_of_isConjSemistandard k.2.2.1))
            (canonicalTableau k.1 m (rowLen_zero_le_of_isConjSemistandard k.2.2.2)))) +
        (rem.map fun t ↦ MvPolynomial.monomial
          (pairExp ((orderedPairs n).map Sum.inl) t.eVec +
            pairExp ((orderedPairs m).map Sum.inr) t.fVec)
          (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab)).sum := by
  classical
  intro R₀ X_A M_L M_R J_n J_m
  obtain ⟨A, cA, eA, fA, rem₀, hA_ne, hA, huniq, hrem₀, h36⟩ :=
    lemma_36_two_sided_elem_expansion R hf0 hfI
  let φX : R₀ →ₐ[R] R₀ :=
    MvPolynomial.aeval fun ij : Fin n × Fin m ↦
      ((antiDiagMatrix R₀ n * Matrix.mvPolynomialX (Fin n) (Fin m) R *
        antiDiagMatrix R₀ m)) ij.1 ij.2
  have hbid_X : ∀ {σ' : YoungDiagram} (S' : Tableau σ' n) (T' : Tableau σ' m),
      bideterminant R S' T' = bideProd (Matrix.mvPolynomialX (Fin n) (Fin m) R) S' T' := by
    intro σ' S' T'
    simp only [bideterminant_eq, bideProd_eq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
  have hφX_bide : ∀ {σ : YoungDiagram} (S : Tableau σ n) (T : Tableau σ m),
      φX (bideterminant R S T) = bideterminant R (revColTableau S) (revColTableau T) := by
    intro σ S T
    change (MvPolynomial.aeval _) (bideterminant R S T) = _
    rw [aeval_bideterminant]
    change bideProd (antiDiagMatrix R₀ n * Matrix.mvPolynomialX (Fin n) (Fin m) R *
      antiDiagMatrix R₀ m) S T = _
    rw [bideProd_antiDiag, ← hbid_X]
  let Φ : MvPolynomial (VarLX n m) R₀ →+* MvPolynomial (VarLX n m) R₀ :=
    MvPolynomial.map φX.toRingHom
  have hΦ_comp :
      Φ.comp (MvPolynomial.aeval (R := R)
        (fun ij : Fin n × Fin m ↦ (M_L * X_A * M_R) ij.1 ij.2)).toRingHom =
      (MvPolynomial.aeval (R := R)
        (fun ij : Fin n × Fin m ↦ (M_L * J_n * X_A * J_m * M_R) ij.1 ij.2)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r₀
      simp [Φ]
    · intro ij
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      have hmat : (M_L * X_A * M_R).map Φ = M_L * J_n * X_A * J_m * M_R := by
        rw [Matrix.map_mul, Matrix.map_mul]
        have hML : M_L.map Φ = M_L := by
          clear h36
          suffices ∀ ps : List (Fin n × Fin n),
              (elemProdLeft ps (fun p ↦ (MvPolynomial.X (Sum.inl p) :
                MvPolynomial (VarLX n m) R₀))).map Φ =
              elemProdLeft ps (fun p ↦ MvPolynomial.X (Sum.inl p)) from this (orderedPairs n)
          intro ps
          induction ps with
          | nil =>
            ext i j; by_cases h : i = j <;> simp [elemProdLeft_nil, h]
          | cons p ps ih =>
            simp only [elemProdLeft_cons, Matrix.map_mul, ih]
            congr 1
            ext i j
            simp only [Matrix.map_apply, elemMatrix_eq, Matrix.add_apply, Matrix.one_apply,
              Matrix.single, Matrix.of_apply]
            split_ifs <;> simp [Φ]
        have hMR : M_R.map Φ = M_R := by
          clear h36
          suffices ∀ qs : List (Fin m × Fin m),
              (elemProdRight qs (fun q ↦ (MvPolynomial.X (Sum.inr q) :
                MvPolynomial (VarLX n m) R₀))).map Φ =
              elemProdRight qs (fun q ↦ MvPolynomial.X (Sum.inr q)) from this (orderedPairs m)
          intro qs
          induction qs with
          | nil =>
            ext i j; by_cases h : i = j <;> simp [elemProdRight_nil, h]
          | cons q qs ih =>
            simp only [elemProdRight_cons, Matrix.map_mul, ih]
            congr 1
            ext i j
            simp only [Matrix.map_apply, Matrix.transpose_apply, elemMatrix_eq, Matrix.add_apply,
              Matrix.one_apply, Matrix.single, Matrix.of_apply]
            split_ifs <;> simp [Φ]
        have hXA : X_A.map Φ = J_n * X_A * J_m := by
          apply Matrix.ext
          intro a b
          rw [antiDiagMatrix_mul_antiDiagMatrix]
          change Φ (MvPolynomial.C (MvPolynomial.X (a, b))) =
            MvPolynomial.C (MvPolynomial.X (revPerm n a, revPerm m b))
          rw [MvPolynomial.map_C]
          change MvPolynomial.C (φX (MvPolynomial.X (a, b))) =
            MvPolynomial.C (MvPolynomial.X (revPerm n a, revPerm m b))
          dsimp only [φX]
          rw [MvPolynomial.aeval_X, antiDiagMatrix_mul_antiDiagMatrix]
          rfl
        rw [hML, hMR, hXA]
        simp only [Matrix.mul_assoc]
      exact (congrFun (congrFun hmat ij.1) ij.2).symm ▸ rfl
  let rem : List (TwoSidedRemTerm R n m) :=
    rem₀.map fun t ↦ ⟨t.coeff, t.shape, t.eVec, t.fVec,
      revColTableau t.leftTab, revColTableau t.rightTab⟩
  refine ⟨A, cA, eA, fA, rem, hA_ne, hA, huniq, ?_, ?_⟩
  · intro t ht
    simp only [rem, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    obtain ⟨hr, hd, hel, heb, hfl, hfb, hSm, hTm, hex⟩ := hrem₀ t' ht'
    exact ⟨hr, hd, hel, heb, hfl, hfb, strictMono_revColTableau hSm, strictMono_revColTableau hTm,
      hex⟩
  · have hΦ_f :
        (MvPolynomial.aeval fun ij : Fin n × Fin m ↦ (M_L * J_n * X_A * J_m * M_R) ij.1 ij.2) f =
          Φ ((MvPolynomial.aeval fun ij : Fin n × Fin m ↦ (M_L * X_A * M_R) ij.1 ij.2) f) :=
      (congrFun (congrArg DFunLike.coe hΦ_comp) f).symm
    rw [hΦ_f, h36, map_add, map_sum]
    have hΦ_term : ∀ {σ : YoungDiagram} (e : VarLX n m →₀ ℕ) (a : R)
        (S : Tableau σ n) (T : Tableau σ m),
        Φ (MvPolynomial.monomial e (MvPolynomial.C a * bideterminant R S T)) =
          MvPolynomial.monomial e (MvPolynomial.C a *
            bideterminant R (revColTableau S) (revColTableau T)) := by
      intro σ e a S T
      simp only [Φ, MvPolynomial.map_monomial, map_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφX_bide]
      dsimp only [φX]
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hΦ_term,
        revColTableau_antiCanonical (rowLen_zero_le_of_isConjSemistandard k.2.2.1),
        revColTableau_antiCanonical (rowLen_zero_le_of_isConjSemistandard k.2.2.2)]
    · have hmap_sum : ∀ l : List (MvPolynomial (VarLX n m) R₀),
          Φ l.sum = (l.map Φ).sum :=
        fun l ↦ by induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hmap_sum, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
      exact hΦ_term _ _ _ _

attribute [nolint defsWithUnderscore]
  LeftRemTerm.coeff LeftRemTerm.eVec LeftRemTerm.leftTab LeftRemTerm.rightTab LeftRemTerm.shape
  TwoSidedRemTerm.coeff TwoSidedRemTerm.eVec TwoSidedRemTerm.fVec TwoSidedRemTerm.leftTab
  TwoSidedRemTerm.rightTab TwoSidedRemTerm.shape VarLX antiDiagMatrix listLexLt revColTableau
  revPerm

end Papers.lipics_itcs_2026_49
