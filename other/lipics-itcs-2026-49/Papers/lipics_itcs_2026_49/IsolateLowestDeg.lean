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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.lipics_itcs_2026_49.IdealExpansion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lowest `v`-Degree Isolation of Canonical Bideterminants (Lemma 40)

This file formalizes Lemma 40 of Section 3.1:
* `VarQuad`: combined auxiliary variables `(Λ, Ξ, Y, Z)`.
* `weightedDiagLeft`, `weightedDiagRight`: weighted diagonal matrices `\widetilde D(Y, v)` and
  `\widetilde D'(Z, v)`.
* `lemma_40_lowest_v_degree`: substituting `(Λ, Ξ, Y, Z, v)` into Corollary 37 isolates a lowest
  `v`-degree slice `coeff_{v^{d_min}}(g) ≠ 0` whose every `(Λ, Ξ, Y, Z)`-monomial has
  `R[X]`-coefficient `c • (K_σ | K_σ)(X)` (`c ≠ 0`, `σ₁ ≥ r`, `|σ| ≤ d`), with `σ` uniquely
  determined by the `(Y, Z)`-exponents.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial Matrix Polynomial

/-! ### Variable space, lexicographic maximality, and degree helpers -/

/-- Combined auxiliary variables `(Λ, Ξ, Y, Z)` (or `(U, V, Y, Z)`):
* `Sum.inl (Sum.inl p)`: left unitriangular variables `n × n`.
* `Sum.inl (Sum.inr q)`: right unitriangular variables `m × m`.
* `Sum.inr (Sum.inl i)`: left diagonal variables `Y : Fin n`.
* `Sum.inr (Sum.inr j)`: right diagonal variables `Z : Fin m`. -/
abbrev VarQuad (n m : ℕ) : Type := VarLX n m ⊕ (Fin n ⊕ Fin m)

/-- Equivalent `Fin` indexing for `VarQuad n m` of cardinality `n * n + m * m + (n + m)`. -/
noncomputable def varQuadEquivFin (n m : ℕ) :
    VarQuad n m ≃ Fin (n * n + m * m + (n + m)) :=
  Fintype.equivFinOfCardEq (by simp)

theorem listLexLt_trichotomy : ∀ {a b : List ℕ},
    a.length = b.length → listLexLt a b ∨ a = b ∨ listLexLt b a
  | [], [], _ => Or.inr (Or.inl rfl)
  | x :: xs, y :: ys, h => by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact Or.inl (Or.inl hxy)
    · rcases listLexLt_trichotomy (Nat.succ.inj h) with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hgt⟩))
    · exact Or.inr (Or.inr (Or.inl hyx))

theorem exists_max_listLexLt {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → List ℕ) {L : ℕ} (hlen : ∀ a ∈ S, (f a).length = L) :
    ∃ a₀ ∈ S, ∀ a ∈ S, a ≠ a₀ → ¬ listLexLt (f a₀) (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert x S hx ih =>
    by_cases hSe : S.Nonempty
    · have hlenS : ∀ a ∈ S, (f a).length = L := fun a ha ↦ hlen a (Finset.mem_insert_of_mem ha)
      obtain ⟨a₀, ha₀, hmax⟩ := ih hSe hlenS
      have hl_eq : (f a₀).length = (f x).length :=
        (hlenS a₀ ha₀).trans (hlen x (Finset.mem_insert_self x S)).symm
      rcases listLexLt_trichotomy hl_eq with hlt | heq | hgt
      · refine ⟨x, Finset.mem_insert_self x S, fun a ha hne ↦ ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | haS
        · exact absurd rfl hne
        · intro hcon
          rcases eq_or_ne a a₀ with rfl | ha₀ne
          · exact listLexLt_irrefl _ (listLexLt_trans hlt hcon)
          · exact hmax a haS ha₀ne (listLexLt_trans hlt hcon)
      · refine ⟨a₀, Finset.mem_insert_of_mem ha₀, fun a ha hne ↦ ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | haS
        · rw [heq]; exact listLexLt_irrefl _
        · exact hmax a haS hne
      · refine ⟨a₀, Finset.mem_insert_of_mem ha₀, fun a ha hne ↦ ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | haS
        · intro hcon; exact listLexLt_irrefl _ (listLexLt_trans hcon hgt)
        · exact hmax a haS hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hSe
      subst hSe
      refine ⟨x, Finset.mem_insert_self x ∅, fun a ha hne ↦ ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | h0
      · exact absurd rfl hne
      · exact absurd h0 (Finset.notMem_empty _)

private lemma pairExp_eq_iff {ι : Type*} :
    ∀ {ps : List ι}, ps.Nodup → ∀ {h₁ h₂ : List ℕ},
      h₁.length = ps.length → h₂.length = ps.length →
      (∀ x ∈ ps, pairExp ps h₁ x = pairExp ps h₂ x) → h₁ = h₂
  | [], _, [], [], _, _, _ => rfl
  | p :: ps, hnd, k₁ :: ks₁, k₂ :: ks₂, hl₁, hl₂, heq => by
    obtain ⟨hp_notin, hnd'⟩ := List.nodup_cons.1 hnd
    have hp := heq p List.mem_cons_self
    simp only [pairExp_cons, Finsupp.add_apply, Finsupp.single_eq_same,
      pairExp_apply_of_not_mem hp_notin, add_zero] at hp
    subst hp
    congr 1
    refine pairExp_eq_iff hnd' (Nat.succ.inj hl₁) (Nat.succ.inj hl₂) fun x hx ↦ ?_
    have hne : p ≠ x := fun h ↦ hp_notin (h ▸ hx)
    have hpx := heq x (List.mem_cons_of_mem p hx)
    simpa [pairExp_cons, hne] using hpx

private lemma polynomial_natDegree_aeval_le {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {σ : Type*} (φ : σ → Polynomial A) {k : ℕ} (hk : ∀ s, (φ s).natDegree ≤ k)
    (p : MvPolynomial σ R) :
    (MvPolynomial.aeval (R := R) φ p).natDegree ≤ p.totalDegree * k := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he ↦ ?_)
  dsimp only [Function.comp_def]
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (algebraMap R (Polynomial A) (p.coeff e)).natDegree = 0 := by
    rw [IsScalarTower.algebraMap_apply R A (Polynomial A), Polynomial.algebraMap_eq,
      Polynomial.natDegree_C]
  rw [h1, zero_add, Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simp only [map_pow, MvPolynomial.aeval_X]
  have hdeg_e : e.sum (fun _ c ↦ c) ≤ p.totalDegree := MvPolynomial.le_totalDegree he
  calc ∑ s ∈ e.support, (φ s ^ e s).natDegree
      ≤ ∑ s ∈ e.support, e s * k := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        calc (φ s ^ e s).natDegree ≤ e s * (φ s).natDegree := Polynomial.natDegree_pow_le
          _ ≤ e s * k := Nat.mul_le_mul_left _ (hk s)
    _ = e.sum (fun _ c ↦ c) * k := by
        rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * k := Nat.mul_le_mul_right k hdeg_e

private lemma coeff_poly_C_mul_X_pow {A : Type*} [CommSemiring A] (a : A) (d n : ℕ) :
    (Polynomial.C a * (Polynomial.X : Polynomial A) ^ d).coeff n =
      if d = n then a else 0 := by
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : d = n
  · subst h; simp
  · simp [h, ne_comm.1 h]

private lemma finset_sum_coeff_poly {α A : Type*} [Semiring A] (s : Finset α)
    (f : α → Polynomial A) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma list_sum_coeff_poly {A : Type*} [Semiring A] (l : List (Polynomial A)) (n : ℕ) :
    l.sum.coeff n = (l.map fun p ↦ p.coeff n).sum := by
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih]

private lemma list_sum_coeff_mv {σ A : Type*} [CommSemiring A] (l : List (MvPolynomial σ A))
    (e : σ →₀ ℕ) : l.sum.coeff e = (l.map fun p ↦ p.coeff e).sum := by
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih]

private lemma map_list_sum_ringHom {α β : Type*} [NonAssocSemiring α] [NonAssocSemiring β]
    (φ : α →+* β) (l : List α) : φ l.sum = (l.map φ).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma canonicalTableau_entrySum_eq_of_eq {σ₁ σ₂ : YoungDiagram} (h : σ₁ = σ₂)
    {n : ℕ} (h1 : σ₁.rowLen 0 ≤ n) (h2 : σ₂.rowLen 0 ≤ n) :
    (canonicalTableau σ₁ n h1).entrySum = (canonicalTableau σ₂ n h2).entrySum := by
  subst h; rfl

private lemma bideterminant_canonical_eq_of_eq (R : Type*) [CommRing R] {σ₁ σ₂ : YoungDiagram}
    (h : σ₁ = σ₂) {n m : ℕ} (hn1 : σ₁.rowLen 0 ≤ n) (hm1 : σ₁.rowLen 0 ≤ m)
    (hn2 : σ₂.rowLen 0 ≤ n) (hm2 : σ₂.rowLen 0 ≤ m) :
    bideterminant R (canonicalTableau σ₁ n hn1) (canonicalTableau σ₁ m hm1) =
      bideterminant R (canonicalTableau σ₂ n hn2) (canonicalTableau σ₂ m hm2) := by
  subst h; rfl

/-! ### Lemma 40: Lowest `v`-degree slice consists of canonical bideterminants -/

/-- Weighted diagonal matrix `\widetilde D(Y, v)` with `(i, i)` entry `Y_i v^{i + 1}`. -/
@[expose] noncomputable def weightedDiagLeft (R : Type*) [CommRing R] (n m : ℕ) :
    Matrix (Fin n) (Fin n)
      (Polynomial (MvPolynomial (VarQuad n m) (MvPolynomial (Fin n × Fin m) R))) :=
  Matrix.diagonal fun i : Fin n ↦
    Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl i))) * Polynomial.X ^ (i.val + 1)

theorem weightedDiagLeft_eq (R : Type*) [CommRing R] (n m : ℕ) :
    weightedDiagLeft R n m = Matrix.diagonal fun i : Fin n ↦
      Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl i))) * Polynomial.X ^ (i.val + 1) := rfl

/-- Weighted diagonal matrix `\widetilde D'(Z, v)` with `(j, j)` entry `Z_j v^{j + 1}`. -/
@[expose] noncomputable def weightedDiagRight (R : Type*) [CommRing R] (n m : ℕ) :
    Matrix (Fin m) (Fin m)
      (Polynomial (MvPolynomial (VarQuad n m) (MvPolynomial (Fin n × Fin m) R))) :=
  Matrix.diagonal fun j : Fin m ↦
    Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr j))) * Polynomial.X ^ (j.val + 1)

theorem weightedDiagRight_eq (R : Type*) [CommRing R] (n m : ℕ) :
    weightedDiagRight R n m = Matrix.diagonal fun j : Fin m ↦
      Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr j))) * Polynomial.X ^ (j.val + 1) := rfl

private noncomputable def quadMonomial {n m : ℕ} (eL : VarLX n m →₀ ℕ)
    (s : Fin n → ℕ) (t : Fin m → ℕ) : VarQuad n m →₀ ℕ :=
  eL.mapDomain Sum.inl +
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ ↦ 0) (Sum.elim s t))

private lemma quadMonomial_inl {n m : ℕ} (eL : VarLX n m →₀ ℕ)
    (s : Fin n → ℕ) (t : Fin m → ℕ) (v : VarLX n m) :
    quadMonomial eL s t (Sum.inl v) = eL v := by
  simp only [quadMonomial, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective
      (Sum.inl_injective : Function.Injective (Sum.inl : VarLX n m → VarQuad n m)),
    Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl]
  exact Nat.add_zero _

private lemma quadMonomial_inr_inl {n m : ℕ} (eL : VarLX n m →₀ ℕ)
    (s : Fin n → ℕ) (t : Fin m → ℕ) (i : Fin n) :
    quadMonomial eL s t (Sum.inr (Sum.inl i)) = s i := by
  classical
  have h0 : eL.mapDomain (Sum.inl : VarLX n m → VarQuad n m) (Sum.inr (Sum.inl i)) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  simp [quadMonomial, h0]

private lemma quadMonomial_inr_inr {n m : ℕ} (eL : VarLX n m →₀ ℕ)
    (s : Fin n → ℕ) (t : Fin m → ℕ) (j : Fin m) :
    quadMonomial eL s t (Sum.inr (Sum.inr j)) = t j := by
  classical
  have h0 : eL.mapDomain (Sum.inl : VarLX n m → VarQuad n m) (Sum.inr (Sum.inr j)) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  simp [quadMonomial, h0]

private lemma prod_monomial_one {σ A ι : Type*} [CommSemiring A] (s : Finset ι)
    (f : ι → σ →₀ ℕ) :
    ∏ x ∈ s, MvPolynomial.monomial (f x) (1 : A) = MvPolynomial.monomial (∑ x ∈ s, f x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
      one_mul]

private lemma monomial_quadMonomial_eq {A : Type*} [CommRing A] {n m : ℕ}
    (eL : VarLX n m →₀ ℕ) (s : Fin n → ℕ) (t : Fin m → ℕ) (a : A) :
    MvPolynomial.monomial (eL.mapDomain (Sum.inl : VarLX n m → VarQuad n m)) (1 : A) *
        ((∏ i : Fin n, MvPolynomial.X (Sum.inr (Sum.inl i)) ^ s i) *
          (∏ j : Fin m, MvPolynomial.X (Sum.inr (Sum.inr j)) ^ t j) *
          MvPolynomial.C a) =
      MvPolynomial.monomial (quadMonomial eL s t) a := by
  have hsum_apply : ∀ {k : ℕ} (U : Finset (Fin k)) (φ : Fin k → VarQuad n m →₀ ℕ)
      (x : VarQuad n m), (∑ u ∈ U, φ u) x = ∑ u ∈ U, φ u x := by
    intro k U φ x
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  have hS : (∏ i : Fin n, (MvPolynomial.X (Sum.inr (Sum.inl i)) : MvPolynomial (VarQuad n m) A) ^
        s i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun _ ↦ 0) (Sum.elim s (fun _ ↦ 0)))) (1 : A) := by
    simp_rw [MvPolynomial.X_pow_eq_monomial]
    rw [prod_monomial_one]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : A)) (Finsupp.ext fun v ↦ ?_)
    rcases v with v | (i | j)
    · rw [hsum_apply (Finset.univ : Finset (Fin n))]
      simp
    · rw [hsum_apply (Finset.univ : Finset (Fin n)), Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        simp [hi']
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · rw [hsum_apply (Finset.univ : Finset (Fin n))]
      simp
  have hT : (∏ j : Fin m, (MvPolynomial.X (Sum.inr (Sum.inr j)) : MvPolynomial (VarQuad n m) A) ^
        t j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) t))) (1 : A) := by
    simp_rw [MvPolynomial.X_pow_eq_monomial]
    rw [prod_monomial_one]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : A)) (Finsupp.ext fun v ↦ ?_)
    rcases v with v | (i | j)
    · rw [hsum_apply (Finset.univ : Finset (Fin m))]
      simp
    · rw [hsum_apply (Finset.univ : Finset (Fin m))]
      simp
    · rw [hsum_apply (Finset.univ : Finset (Fin m)), Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [hj']
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [hS, hT, ← mul_assoc, ← mul_assoc, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, one_mul, mul_comm _ (MvPolynomial.C a),
    MvPolynomial.C_mul_monomial, mul_one]
  refine congrArg (fun d ↦ MvPolynomial.monomial d a) (Finsupp.ext fun v ↦ ?_)
  rcases v with v | (i | j) <;> simp [quadMonomial]

/-- **Lemma 40**: let `f(X) ∈ I_{n, m, r}^{det}` be a nonzero polynomial of degree `d` over an
integral domain `R`. Substituting `X ↦ M(Λ) J_n D_tilde(Y, v) X D_tilde'(Z, v) J_m N(Ξ)` yields a
polynomial `g(v) ∈ (R[X][Λ, Ξ, Y, Z])[v]` of `v`-degree at most `d * (n + m)` whose minimum
nonzero `v`-degree `d_min` satisfies `coeff_{v^j}(g) = 0` for all `j < d_min`,
`coeff_{v^{d_min}}(g) ≠ 0`, and every monomial `μ` in the `(Λ, Ξ, Y, Z)`-support of
`coeff_{v^{d_min}}(g)` has `R[X]`-coefficient `c • (K_σ | K_σ)(X)` with `c ≠ 0`, `σ₁ ≥ r`, and
`|σ| ≤ d` (with `σ` uniquely determined by the `(Y, Z)`-part of `μ`). -/
theorem lemma_40_lowest_v_degree (R : Type*) [CommRing R] [IsDomain R] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) R} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal R (Fin n) (Fin m) (Fin r)) :
    let R₀ := MvPolynomial (Fin n × Fin m) R
    let P := Polynomial (MvPolynomial (VarQuad n m) R₀)
    let X_q : Matrix (Fin n) (Fin m) P :=
      (Matrix.mvPolynomialX (Fin n) (Fin m) R).map (Polynomial.C ∘ MvPolynomial.C)
    let M_L : Matrix (Fin n) (Fin n) P :=
      elemProdLeft (orderedPairs n) (fun p ↦ Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl p))))
    let M_R : Matrix (Fin m) (Fin m) P :=
      elemProdRight (orderedPairs m) (fun q ↦ Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr q))))
    let J_n := antiDiagMatrix P n
    let J_m := antiDiagMatrix P m
    let D_tilde := weightedDiagLeft R n m
    let D_tilde' := weightedDiagRight R n m
    let g : P := MvPolynomial.aeval (R := R)
      (fun ij : Fin n × Fin m ↦ (M_L * J_n * D_tilde * X_q * D_tilde' * J_m * M_R) ij.1 ij.2) f
    g.natDegree ≤ f.totalDegree * (n + m) ∧
    ∃ d_min : ℕ, d_min ≤ f.totalDegree * (n + m) ∧
      (∀ j < d_min, g.coeff j = 0) ∧
      g.coeff d_min ≠ 0 ∧
      ∀ μ ∈ (g.coeff d_min).support,
        ∃ (c : R) (σ : YoungDiagram) (hn : σ.rowLen 0 ≤ n) (hm : σ.rowLen 0 ≤ m),
          c ≠ 0 ∧ r ≤ σ.rowLen 0 ∧ σ.card ≤ f.totalDegree ∧
          (∀ i : Fin n, μ (Sum.inr (Sum.inl i)) = (canonicalTableau σ n hn).content i) ∧
          (∀ j : Fin m, μ (Sum.inr (Sum.inr j)) = (canonicalTableau σ m hm).content j) ∧
          (g.coeff d_min).coeff μ =
            MvPolynomial.C c *
              bideterminant R (canonicalTableau σ n hn) (canonicalTableau σ m hm) := by
  classical
  intro R₀ P X_q M_L M_R J_n J_m D_tilde D_tilde' g
  have hg_deg : g.natDegree ≤ f.totalDegree * (n + m) := by
    have hentry : ∀ ij : Fin n × Fin m,
        ((M_L * J_n * D_tilde * X_q * D_tilde' * J_m * M_R) ij.1 ij.2).natDegree ≤ n + m := by
      intro ⟨i, j⟩
      have hM_L : ∀ a b : Fin n, (M_L a b).natDegree ≤ 0 := by
        intro a b
        suffices ∀ ps : List (Fin n × Fin n),
            ∀ u v : Fin n, ((elemProdLeft ps (fun p ↦ (Polynomial.C (MvPolynomial.X (Sum.inl
              (Sum.inl p))) : P))) u v).natDegree ≤ 0 from this (orderedPairs n) a b
        intro ps u v
        induction ps generalizing u v with
        | nil => by_cases huv : u = v <;> simp [elemProdLeft_nil, huv]
        | cons p ps ih =>
          rw [elemProdLeft_cons, elemMatrix_mul_apply]
          split_ifs
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le (ih _ _) ?_)
            refine (Polynomial.natDegree_mul_le).trans ?_
            simp [ih]
          · exact ih _ _
      have hJ_n : ∀ a b : Fin n, (J_n a b).natDegree ≤ 0 := fun a b ↦ by
        simp only [J_n, antiDiagMatrix_apply]
        split_ifs <;> simp
      have hD : ∀ a b : Fin n, (D_tilde a b).natDegree ≤ n := by
        intro a b
        by_cases hab : a = b
        · subst hab
          simp only [D_tilde, weightedDiagLeft_eq, Matrix.diagonal_apply_eq]
          refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans a.isLt
        · simp [D_tilde, weightedDiagLeft_eq, Matrix.diagonal_apply_ne _ hab]
      have hX : ∀ a b, (X_q a b).natDegree ≤ 0 := fun a b ↦ by simp [X_q]
      have hD' : ∀ a b : Fin m, (D_tilde' a b).natDegree ≤ m := by
        intro a b
        by_cases hab : a = b
        · subst hab
          simp only [D_tilde', weightedDiagRight_eq, Matrix.diagonal_apply_eq]
          refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans a.isLt
        · simp [D_tilde', weightedDiagRight_eq, Matrix.diagonal_apply_ne _ hab]
      have hJ_m : ∀ a b : Fin m, (J_m a b).natDegree ≤ 0 := fun a b ↦ by
        simp only [J_m, antiDiagMatrix_apply]
        split_ifs <;> simp
      have hM_R : ∀ a b : Fin m, (M_R a b).natDegree ≤ 0 := by
        intro a b
        suffices ∀ qs : List (Fin m × Fin m),
            ∀ u v : Fin m, ((elemProdRight qs (fun q ↦ (Polynomial.C (MvPolynomial.X (Sum.inl
              (Sum.inr q))) : P))) u v).natDegree ≤ 0 from this (orderedPairs m) a b
        intro qs u v
        induction qs generalizing u v with
        | nil => by_cases huv : u = v <;> simp [elemProdRight_nil, huv]
        | cons q qs ih =>
          rw [elemProdRight_cons, mul_elemMatrix_transpose_apply]
          split_ifs
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le (ih _ _) ?_)
            refine (Polynomial.natDegree_mul_le).trans ?_
            simp [ih]
          · exact ih _ _
      have hmatMul : ∀ {p₁ p₂ p₃ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) P)
          (B : Matrix (Fin p₂) (Fin p₃) P) {da db : ℕ},
          (∀ a b, (A a b).natDegree ≤ da) → (∀ a b, (B a b).natDegree ≤ db) →
          ∀ a b, ((A * B) a b).natDegree ≤ da + db := by
        intro p₁ p₂ p₃ A B da db hA hB a b
        rw [Matrix.mul_apply]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
        exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA a k) (hB k b))
      have h1 := hmatMul M_L J_n hM_L hJ_n
      have h2 := hmatMul (M_L * J_n) D_tilde h1 hD
      have h3 := hmatMul (M_L * J_n * D_tilde) X_q h2 hX
      have h4 := hmatMul (M_L * J_n * D_tilde * X_q) D_tilde' h3 hD'
      have h5 := hmatMul (M_L * J_n * D_tilde * X_q * D_tilde') J_m h4 hJ_m
      have h6 := hmatMul (M_L * J_n * D_tilde * X_q * D_tilde' * J_m) M_R h5 hM_R
      simpa using h6 i j
    exact polynomial_natDegree_aeval_le _ hentry f
  obtain ⟨A, cA, eA, fA, rem, hA_ne, hA, huniq, hrem, h37⟩ :=
    corollary_37_canonical_expansion R hf0 hfI
  let X_A : Matrix (Fin n) (Fin m) (MvPolynomial (VarLX n m) R₀) :=
    (Matrix.mvPolynomialX (Fin n) (Fin m) R).map MvPolynomial.C
  let M_L₀ : Matrix (Fin n) (Fin n) (MvPolynomial (VarLX n m) R₀) :=
    elemProdLeft (orderedPairs n) (fun p ↦ MvPolynomial.X (Sum.inl p))
  let M_R₀ : Matrix (Fin m) (Fin m) (MvPolynomial (VarLX n m) R₀) :=
    elemProdRight (orderedPairs m) (fun q ↦ MvPolynomial.X (Sum.inr q))
  let J_n₀ := antiDiagMatrix (MvPolynomial (VarLX n m) R₀) n
  let J_m₀ := antiDiagMatrix (MvPolynomial (VarLX n m) R₀) m
  let X_D : Matrix (Fin n) (Fin m) P := D_tilde * X_q * D_tilde'
  let φ₀ : R₀ →+* P :=
    (MvPolynomial.aeval (R := R) (fun ij : Fin n × Fin m ↦ X_D ij.1 ij.2)).toRingHom
  let Φ : MvPolynomial (VarLX n m) R₀ →+* P :=
    MvPolynomial.eval₂Hom φ₀ (fun v ↦ Polynomial.C (MvPolynomial.X (Sum.inl v)))
  have hΦ_comp :
      Φ.comp (MvPolynomial.aeval (R := R)
        (fun ij : Fin n × Fin m ↦ (M_L₀ * J_n₀ * X_A * J_m₀ * M_R₀) ij.1 ij.2)).toRingHom =
      (MvPolynomial.aeval (R := R)
        (fun ij : Fin n × Fin m ↦ (M_L * J_n * X_D * J_m * M_R) ij.1 ij.2)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, Φ, φ₀]
      rw [IsScalarTower.algebraMap_apply R R₀ (MvPolynomial (VarLX n m) R₀),
        MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.coe_coe,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
    · intro ij
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      have hML : M_L₀.map Φ = M_L := by
        clear h37
        suffices ∀ ps : List (Fin n × Fin n),
            (elemProdLeft ps (fun p ↦ (MvPolynomial.X (Sum.inl p) :
              MvPolynomial (VarLX n m) R₀))).map Φ =
            elemProdLeft ps (fun p ↦
              (Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl p))) : P)) from
          this (orderedPairs n)
        intro ps
        induction ps with
        | nil =>
          apply Matrix.ext; intro i j
          by_cases h : i = j <;> simp [elemProdLeft_nil, h]
        | cons p ps ih =>
          simp only [elemProdLeft_cons, Matrix.map_mul, ih]
          congr 1
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, elemMatrix_eq, Matrix.add_apply, Matrix.one_apply,
            Matrix.single, Matrix.of_apply]
          split_ifs <;> simp [Φ]
      have hMR : M_R₀.map Φ = M_R := by
        clear h37
        suffices ∀ qs : List (Fin m × Fin m),
            (elemProdRight qs (fun q ↦ (MvPolynomial.X (Sum.inr q) :
              MvPolynomial (VarLX n m) R₀))).map Φ =
            elemProdRight qs (fun q ↦
              (Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr q))) : P)) from
          this (orderedPairs m)
        intro qs
        induction qs with
        | nil =>
          apply Matrix.ext; intro i j
          by_cases h : i = j <;> simp [elemProdRight_nil, h]
        | cons q qs ih =>
          simp only [elemProdRight_cons, Matrix.map_mul, ih]
          congr 1
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, Matrix.transpose_apply, elemMatrix_eq, Matrix.add_apply,
            Matrix.one_apply, Matrix.single, Matrix.of_apply]
          split_ifs <;> simp [Φ]
      have hJn : J_n₀.map Φ = J_n := by
        apply Matrix.ext; intro i j
        simp only [Matrix.map_apply, J_n₀, J_n, antiDiagMatrix_apply]
        split_ifs <;> simp
      have hJm : J_m₀.map Φ = J_m := by
        apply Matrix.ext; intro i j
        simp only [Matrix.map_apply, J_m₀, J_m, antiDiagMatrix_apply]
        split_ifs <;> simp
      have hXA : X_A.map Φ = X_D := by
        apply Matrix.ext; intro i j
        simp only [Matrix.map_apply, X_A, Φ, MvPolynomial.eval₂Hom_C, RingHom.coe_coe, φ₀,
          AlgHom.toRingHom_eq_coe, Matrix.mvPolynomialX, Matrix.of_apply]
        rw [MvPolynomial.aeval_X]
      have hmat : (M_L₀ * J_n₀ * X_A * J_m₀ * M_R₀).map Φ = M_L * J_n * X_D * J_m * M_R := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
          hML, hJn, hXA, hJm, hMR]
      exact (congrFun (congrFun hmat ij.1) ij.2).symm ▸ rfl
  have hg_eq : g = Φ ((MvPolynomial.aeval (R := R)
      (fun ij : Fin n × Fin m ↦ (M_L₀ * J_n₀ * X_A * J_m₀ * M_R₀) ij.1 ij.2)) f) := by
    have hcomp := (congrFun (congrArg DFunLike.coe hΦ_comp) f).symm
    simpa [g, X_D, Matrix.mul_assoc] using hcomp
  have hΦ_term : ∀ {σ : YoungDiagram} (eL : VarLX n m →₀ ℕ) (a : R)
      (S : Tableau σ n) (T : Tableau σ m),
      Φ (MvPolynomial.monomial eL (MvPolynomial.C a * bideterminant R S T)) =
        Polynomial.C (MvPolynomial.monomial (quadMonomial eL S.content T.content)
          (MvPolynomial.C a * bideterminant R S T)) *
          Polynomial.X ^ (S.entrySum + T.entrySum) := by
    intro σ eL a S T
    have hφ_bide : φ₀ (bideterminant R S T) =
        Polynomial.C ((∏ i : Fin n, (MvPolynomial.X (Sum.inr (Sum.inl i)) :
            MvPolynomial (VarQuad n m) R₀) ^ S.content i) *
          (∏ j : Fin m, (MvPolynomial.X (Sum.inr (Sum.inr j)) :
            MvPolynomial (VarQuad n m) R₀) ^ T.content j) *
          MvPolynomial.C (bideterminant R S T)) * Polynomial.X ^ (S.entrySum + T.entrySum) := by
      simp only [φ₀, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [aeval_bideterminant]
      have h39 := lemma_39_weightedDiag_bideterminant
        (fun i : Fin n ↦ (Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl i))) : P))
        (fun j : Fin m ↦ (Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr j))) : P))
        (Polynomial.X : P) X_q S T
      dsimp only [X_D, D_tilde, D_tilde']
      rw [weightedDiagLeft_eq, weightedDiagRight_eq]
      rw [h39]
      have hbid_q :
          (∏ i ∈ Finset.range (σ.colLen 0), (X_q.submatrix (S.row i) (T.row i)).det) =
          Polynomial.C (MvPolynomial.C (bideterminant R S T)) := by
        rw [bideterminant_eq, map_prod, map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Matrix.mvPolynomialMinor_eq_det_submatrix, RingHom.map_det, RingHom.map_det]
        congr 1
      rw [hbid_q]
      simp only [← map_pow, ← map_prod]
      rw [mul_assoc, mul_comm (Polynomial.X ^ (S.entrySum + T.entrySum)), ← mul_assoc,
        ← map_mul, ← map_mul]
    have heL_prod :
        eL.prod (fun v k ↦ (Polynomial.C (MvPolynomial.X (Sum.inl v)) : P) ^ k) =
          Polynomial.C (MvPolynomial.monomial (eL.mapDomain Sum.inl) (1 : R₀)) := by
      have hmap_prod :
          ((eL.mapDomain Sum.inl).prod fun w k ↦
            (MvPolynomial.X w : MvPolynomial (VarQuad n m) R₀) ^ k) =
          MvPolynomial.monomial (eL.mapDomain Sum.inl) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul]
      rw [← hmap_prod, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _)
        (fun _ _ _ ↦ pow_add _ _ _)]
      rw [Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun v _ ↦ by simp
    have hφ_ca : φ₀ (MvPolynomial.C a) =
        Polynomial.C ((MvPolynomial.C : R₀ →+* MvPolynomial (VarQuad n m) R₀)
          (MvPolynomial.C a)) := by
      dsimp only [φ₀]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply R (MvPolynomial (VarQuad n m) R₀) P,
        Polynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply R R₀ (MvPolynomial (VarQuad n m) R₀),
        MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.eval₂Hom_monomial, map_mul, hφ_ca, hφ_bide, heL_prod]
    have hlhs :
        (Polynomial.C (MvPolynomial.C (MvPolynomial.C a)) *
          (Polynomial.C ((∏ i : Fin n, MvPolynomial.X (Sum.inr (Sum.inl i)) ^ S.content i) *
            (∏ j : Fin m, MvPolynomial.X (Sum.inr (Sum.inr j)) ^ T.content j) *
            MvPolynomial.C (bideterminant R S T)) * Polynomial.X ^ (S.entrySum + T.entrySum))) *
          Polynomial.C (MvPolynomial.monomial (eL.mapDomain Sum.inl) (1 : R₀)) =
        Polynomial.C (MvPolynomial.monomial (eL.mapDomain Sum.inl) (1 : R₀) *
          ((∏ i : Fin n, MvPolynomial.X (Sum.inr (Sum.inl i)) ^ S.content i) *
            (∏ j : Fin m, MvPolynomial.X (Sum.inr (Sum.inr j)) ^ T.content j) *
            MvPolynomial.C (MvPolynomial.C a * bideterminant R S T))) *
          Polynomial.X ^ (S.entrySum + T.entrySum) := by
      simp only [map_mul]
      ring
    rw [hlhs, monomial_quadMonomial_eq]
  let hnK : ∀ k : StdBitableau n m, k.1.rowLen 0 ≤ n :=
    fun k ↦ rowLen_zero_le_of_isConjSemistandard k.2.2.1
  let hmK : ∀ k : StdBitableau n m, k.1.rowLen 0 ≤ m :=
    fun k ↦ rowLen_zero_le_of_isConjSemistandard k.2.2.2
  let vdegK : StdBitableau n m → ℕ := fun k ↦
    (canonicalTableau k.1 n (hnK k)).entrySum + (canonicalTableau k.1 m (hmK k)).entrySum
  let mOfK : StdBitableau n m → (VarQuad n m →₀ ℕ) := fun k ↦
    quadMonomial
      (pairExp ((orderedPairs n).map Sum.inl) (eA k) +
        pairExp ((orderedPairs m).map Sum.inr) (fA k))
      (canonicalTableau k.1 n (hnK k)).content (canonicalTableau k.1 m (hmK k)).content
  let vdegRem : TwoSidedRemTerm R n m → ℕ := fun t ↦ t.leftTab.entrySum + t.rightTab.entrySum
  let mOfRem : TwoSidedRemTerm R n m → (VarQuad n m →₀ ℕ) := fun t ↦
    quadMonomial
      (pairExp ((orderedPairs n).map Sum.inl) t.eVec +
        pairExp ((orderedPairs m).map Sum.inr) t.fVec)
      t.leftTab.content t.rightTab.content
  have hg_sum : g =
      (∑ k ∈ A, Polynomial.C (MvPolynomial.monomial (mOfK k)
        (MvPolynomial.C (cA k) *
          bideterminant R (canonicalTableau k.1 n (hnK k)) (canonicalTableau k.1 m (hmK k)))) *
        Polynomial.X ^ (vdegK k)) +
      (rem.map fun t ↦ Polynomial.C (MvPolynomial.monomial (mOfRem t)
        (MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab)) *
        Polynomial.X ^ (vdegRem t)).sum := by
    rw [hg_eq, h37, map_add, map_sum, map_list_sum_ringHom, List.map_map]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ hΦ_term _ _ _ _
    · refine congrArg List.sum (List.map_congr_left fun t _ ↦ hΦ_term _ _ _ _)
  have hg_coeff : ∀ j μ,
      (g.coeff j).coeff μ =
        (∑ k ∈ A, if vdegK k = j ∧ mOfK k = μ then
          MvPolynomial.C (cA k) *
            bideterminant R (canonicalTableau k.1 n (hnK k)) (canonicalTableau k.1 m (hmK k))
          else 0) +
        (rem.map fun t ↦ if vdegRem t = j ∧ mOfRem t = μ then
          MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab else 0).sum := by
    intro j μ
    rw [hg_sum, Polynomial.coeff_add, finset_sum_coeff_poly, list_sum_coeff_poly,
      List.map_map, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_sum, list_sum_coeff_mv, List.map_map]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_poly_C_mul_X_pow]
      split_ifs with hv hcond hcond
      · simp [hcond]
      · rw [MvPolynomial.coeff_monomial]; exact ite_eq_right_iff.2 fun h ↦ absurd ⟨hv, h⟩ hcond
      · exact absurd hcond.1 hv
      · simp
    · refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
      dsimp only [Function.comp_def]
      rw [coeff_poly_C_mul_X_pow]
      split_ifs with hv hcond hcond
      · simp [hcond]
      · rw [MvPolynomial.coeff_monomial]; exact ite_eq_right_iff.2 fun h ↦ absurd ⟨hv, h⟩ hcond
      · exact absurd hcond.1 hv
      · simp
  let d_min := (A.image vdegK).min' (hA_ne.image vdegK)
  have hd_min_le_A : ∀ k ∈ A, d_min ≤ vdegK k :=
    fun k hk ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)
  obtain ⟨k_ex, hk_ex, hk_ex_eq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hA_ne.image vdegK))
  have hd_min_bnd : d_min ≤ f.totalDegree * (n + m) := by
    dsimp only [d_min]
    rw [← hk_ex_eq]
    have hcard := (hA k_ex hk_ex).2.2.1
    have hs1 := (entrySum_le_card_mul (canonicalTableau k_ex.1 n (hnK k_ex))).trans
      (Nat.mul_le_mul_right n hcard)
    have hs2 := (entrySum_le_card_mul (canonicalTableau k_ex.1 m (hmK k_ex))).trans
      (Nat.mul_le_mul_right m hcard)
    calc vdegK k_ex ≤ f.totalDegree * n + f.totalDegree * m := Nat.add_le_add hs1 hs2
      _ = f.totalDegree * (n + m) := by ring
  let A_min := A.filter fun k ↦ vdegK k = d_min
  have hA_min_ne : A_min.Nonempty := ⟨k_ex, Finset.mem_filter.2 ⟨hk_ex, hk_ex_eq⟩⟩
  have hlen_ef : ∀ k ∈ A_min, (eA k ++ fA k).length =
      (orderedPairs n).length + (orderedPairs m).length := fun k hk ↦ by
    have hkA := (Finset.mem_filter.1 hk).1
    rw [List.length_append, (hA k hkA).2.2.2.1, (hA k hkA).2.2.2.2.2.1]
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := exists_max_listLexLt A_min hA_min_ne
    (fun k ↦ eA k ++ fA k) hlen_ef
  have hk₀A : k₀ ∈ A := (Finset.mem_filter.1 hk₀_mem).1
  have hk₀_vdeg : vdegK k₀ = d_min := (Finset.mem_filter.1 hk₀_mem).2
  have hrem_vdeg : ∀ t ∈ rem, d_min ≤ vdegRem t := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, hSl, hTr, k', hk', hsh, _⟩ := hrem t ht
    have hhn : t.shape.rowLen 0 ≤ n := hsh ▸ hnK k'
    have hhm : t.shape.rowLen 0 ≤ m := hsh ▸ hmK k'
    have hL : (canonicalTableau k'.1 n (hnK k')).entrySum ≤ t.leftTab.entrySum := by
      rw [canonicalTableau_entrySum_eq_of_eq hsh.symm (hnK k') hhn]
      exact entrySum_canonicalTableau_le hhn hSl
    have hR : (canonicalTableau k'.1 m (hmK k')).entrySum ≤ t.rightTab.entrySum := by
      rw [canonicalTableau_entrySum_eq_of_eq hsh.symm (hmK k') hhm]
      exact entrySum_canonicalTableau_le hhm hTr
    exact (hd_min_le_A k' hk').trans (Nat.add_le_add hL hR)
  have hj_lt : ∀ j < d_min, g.coeff j = 0 := by
    intro j hj
    ext μ
    rw [hg_coeff j μ, AddMonoidAlgebra.coeff_zero]
    have h1 : (∑ k ∈ A, if vdegK k = j ∧ mOfK k = μ then
        MvPolynomial.C (cA k) *
          bideterminant R (canonicalTableau k.1 n (hnK k)) (canonicalTableau k.1 m (hmK k))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : vdegK k ≠ j := ne_of_gt (lt_of_lt_of_le hj (hd_min_le_A k hk))
      simp [hne]
    have h2 : (rem.map fun t ↦ if vdegRem t = j ∧ mOfRem t = μ then
        MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have hne : vdegRem t ≠ j := ne_of_gt (lt_of_lt_of_le hj (hrem_vdeg t ht))
      simp [hne]
    rw [h1, h2, add_zero]
    rfl
  have hm_eq_ef : ∀ {e₁ e₂ f₁ f₂ : List ℕ},
      e₁.length = (orderedPairs n).length → e₂.length = (orderedPairs n).length →
      f₁.length = (orderedPairs m).length → f₂.length = (orderedPairs m).length →
      pairExp ((orderedPairs n).map Sum.inl) e₁ + pairExp ((orderedPairs m).map Sum.inr) f₁ =
        pairExp ((orderedPairs n).map Sum.inl) e₂ + pairExp ((orderedPairs m).map Sum.inr) f₂ →
      e₁ = e₂ ∧ f₁ = f₂ := by
    intro e₁ e₂ f₁ f₂ he₁ he₂ hf₁ hf₂ heq
    constructor
    · refine pairExp_eq_iff (nodup_orderedPairs n) he₁ he₂ fun p hp ↦ ?_
      have h := congrArg (fun d : VarLX n m →₀ ℕ ↦ d (Sum.inl p)) heq
      have hpe : ∀ ps : List (Fin m × Fin m), ∀ fs : List ℕ,
          pairExp (ps.map Sum.inr) fs (Sum.inl p) = 0 := fun ps fs ↦
        pairExp_apply_of_not_mem (by simp)
      simp only [Finsupp.add_apply, hpe, add_zero] at h
      have hpinl : ∀ fs : List ℕ,
          pairExp ((orderedPairs n).map (Sum.inl : Fin n × Fin n → VarLX n m)) fs
            (Sum.inl p : VarLX n m) = pairExp (orderedPairs n) fs p := by
        intro fs
        induction orderedPairs n generalizing fs with
        | nil => simp [pairExp_nil_left]
        | cons a as ih =>
          cases fs with
          | nil => simp [pairExp_nil_right]
          | cons k ks =>
            rw [List.map_cons, pairExp_cons, pairExp_cons, Finsupp.add_apply, Finsupp.add_apply,
              ih ks]
            congr 1
            simp only [Finsupp.single_apply, Sum.inl.injEq]
      rwa [hpinl, hpinl] at h
    · refine pairExp_eq_iff (nodup_orderedPairs m) hf₁ hf₂ fun q hq ↦ ?_
      have h := congrArg (fun d : VarLX n m →₀ ℕ ↦ d (Sum.inr q)) heq
      have hpe : ∀ ps : List (Fin n × Fin n), ∀ es : List ℕ,
          pairExp (ps.map Sum.inl) es (Sum.inr q) = 0 := fun ps es ↦
        pairExp_apply_of_not_mem (by simp)
      simp only [Finsupp.add_apply, hpe, zero_add] at h
      have hqinr : ∀ fs : List ℕ,
          pairExp ((orderedPairs m).map (Sum.inr : Fin m × Fin m → VarLX n m)) fs
            (Sum.inr q : VarLX n m) = pairExp (orderedPairs m) fs q := by
        intro fs
        induction orderedPairs m generalizing fs with
        | nil => simp [pairExp_nil_left]
        | cons a as ih =>
          cases fs with
          | nil => simp [pairExp_nil_right]
          | cons k ks =>
            rw [List.map_cons, pairExp_cons, pairExp_cons, Finsupp.add_apply, Finsupp.add_apply,
              ih ks]
            congr 1
            simp only [Finsupp.single_apply, Sum.inr.injEq]
      rwa [hqinr, hqinr] at h
  have hm₀_coeff :
      (g.coeff d_min).coeff (mOfK k₀) =
        MvPolynomial.C (cA k₀) *
          bideterminant R (canonicalTableau k₀.1 n (hnK k₀))
            (canonicalTableau k₀.1 m (hmK k₀)) := by
    rw [hg_coeff d_min (mOfK k₀)]
    have hA_sum :
        (∑ k ∈ A, if vdegK k = d_min ∧ mOfK k = mOfK k₀ then
          MvPolynomial.C (cA k) *
            bideterminant R (canonicalTableau k.1 n (hnK k)) (canonicalTableau k.1 m (hmK k))
          else 0) =
        MvPolynomial.C (cA k₀) *
          bideterminant R (canonicalTableau k₀.1 n (hnK k₀))
            (canonicalTableau k₀.1 m (hmK k₀)) := by
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀_vdeg]
      · intro k hk hne
        refine ite_eq_right_iff.2 fun hcond ↦ ?_
        exfalso
        apply hne
        have hcont : (canonicalTableau k.1 n (hnK k)).content =
            (canonicalTableau k₀.1 n (hnK k₀)).content := by
          funext i
          have hi := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inr (Sum.inl i))) hcond.2
          simpa [mOfK, quadMonomial_inr_inl] using hi
        have hshape : k.1 = k₀.1 := canonicalTableau_content_injective (hnK k) (hnK k₀) hcont
        have hef_eq :
            pairExp ((orderedPairs n).map Sum.inl) (eA k) +
              pairExp ((orderedPairs m).map Sum.inr) (fA k) =
            pairExp ((orderedPairs n).map Sum.inl) (eA k₀) +
              pairExp ((orderedPairs m).map Sum.inr) (fA k₀) := by
          ext v
          have hv := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inl v)) hcond.2
          simpa [mOfK, quadMonomial_inl] using hv
        obtain ⟨he, hf⟩ := hm_eq_ef (hA k hk).2.2.2.1 (hA k₀ hk₀A).2.2.2.1
          (hA k hk).2.2.2.2.2.1 (hA k₀ hk₀A).2.2.2.2.2.1 hef_eq
        exact huniq k hk k₀ hk₀A (Prod.ext he (Prod.ext hf hshape))
      · intro hnot; exact absurd hk₀A hnot
    have hrem_sum :
        (rem.map fun t ↦ if vdegRem t = d_min ∧ mOfRem t = mOfK k₀ then
          MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      refine ite_eq_right_iff.2 fun hcond ↦ ?_
      exfalso
      obtain ⟨_, _, hle, _, hlf, _, hSl, hTr, k', hk', hsh, hlex⟩ := hrem t ht
      have hef_eq :
          pairExp ((orderedPairs n).map Sum.inl) t.eVec +
            pairExp ((orderedPairs m).map Sum.inr) t.fVec =
          pairExp ((orderedPairs n).map Sum.inl) (eA k₀) +
            pairExp ((orderedPairs m).map Sum.inr) (fA k₀) := by
        ext v
        have hv := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inl v)) hcond.2
        simpa [mOfRem, mOfK, quadMonomial_inl] using hv
      obtain ⟨he, hf⟩ := hm_eq_ef hle (hA k₀ hk₀A).2.2.2.1 hlf (hA k₀ hk₀A).2.2.2.2.2.1 hef_eq
      rw [he, hf] at hlex
      have hhn : t.shape.rowLen 0 ≤ n := hsh ▸ hnK k'
      have hhm : t.shape.rowLen 0 ≤ m := hsh ▸ hmK k'
      have hL : (canonicalTableau k'.1 n (hnK k')).entrySum ≤ t.leftTab.entrySum := by
        rw [canonicalTableau_entrySum_eq_of_eq hsh.symm (hnK k') hhn]
        exact entrySum_canonicalTableau_le hhn hSl
      have hR : (canonicalTableau k'.1 m (hmK k')).entrySum ≤ t.rightTab.entrySum := by
        rw [canonicalTableau_entrySum_eq_of_eq hsh.symm (hmK k') hhm]
        exact entrySum_canonicalTableau_le hhm hTr
      have hk'_vdeg : vdegK k' = d_min :=
        le_antisymm (hcond.1 ▸ Nat.add_le_add hL hR) (hd_min_le_A k' hk')
      have hk'_min : k' ∈ A_min := Finset.mem_filter.2 ⟨hk', hk'_vdeg⟩
      by_cases heq_k : k' = k₀
      · subst heq_k; exact listLexLt_irrefl _ hlex
      · exact hk₀_max k' hk'_min heq_k hlex
    rw [hA_sum, hrem_sum, add_zero]
  have hd_min_ne : g.coeff d_min ≠ 0 := by
    intro h0
    have hc0 : (g.coeff d_min).coeff (mOfK k₀) = 0 := by rw [h0]; rfl
    rw [hm₀_coeff] at hc0
    have hca : MvPolynomial.C (cA k₀) ≠ (0 : R₀) :=
      fun h ↦ (hA k₀ hk₀A).1 (MvPolynomial.C_eq_zero.1 h)
    have hbi := bideterminant_canonical_ne_zero R (hnK k₀) (hmK k₀)
    exact mul_ne_zero hca hbi hc0
  refine ⟨hg_deg, d_min, hd_min_bnd, hj_lt, hd_min_ne, fun μ hμ ↦ ?_⟩
  have hsupp_ne : (g.coeff d_min).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.1 hμ
  have hwit : ∃ (σ : YoungDiagram) (hn : σ.rowLen 0 ≤ n) (hm : σ.rowLen 0 ≤ m),
      r ≤ σ.rowLen 0 ∧ σ.card ≤ f.totalDegree ∧
      (∀ i : Fin n, μ (Sum.inr (Sum.inl i)) = (canonicalTableau σ n hn).content i) ∧
      (∀ j : Fin m, μ (Sum.inr (Sum.inr j)) = (canonicalTableau σ m hm).content j) := by
    by_contra hnone
    have hA0 :
        (∑ k ∈ A, if vdegK k = d_min ∧ mOfK k = μ then
          MvPolynomial.C (cA k) *
            bideterminant R (canonicalTableau k.1 n (hnK k)) (canonicalTableau k.1 m (hmK k))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      refine ite_eq_right_iff.2 fun hcond ↦ ?_
      exfalso
      apply hnone
      refine ⟨k.1, hnK k, hmK k, (hA k hk).2.1, (hA k hk).2.2.1, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inr (Sum.inl i))) hcond.2
        simpa [mOfK, quadMonomial_inr_inl] using hi.symm
      · have hj := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inr (Sum.inr j))) hcond.2
        simpa [mOfK, quadMonomial_inr_inr] using hj.symm
    have hrem0 :
        (rem.map fun t ↦ if vdegRem t = d_min ∧ mOfRem t = μ then
          MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      refine ite_eq_right_iff.2 fun hcond ↦ ?_
      exfalso
      obtain ⟨hr, hcard, _, _, _, _, hSl, hTr, k', hk', hsh, _⟩ := hrem t ht
      have hhn : t.shape.rowLen 0 ≤ n := hsh ▸ hnK k'
      have hhm : t.shape.rowLen 0 ≤ m := hsh ▸ hmK k'
      have hL : (canonicalTableau t.shape n hhn).entrySum ≤ t.leftTab.entrySum :=
        entrySum_canonicalTableau_le hhn hSl
      have hR : (canonicalTableau t.shape m hhm).entrySum ≤ t.rightTab.entrySum :=
        entrySum_canonicalTableau_le hhm hTr
      have hkv : d_min ≤ (canonicalTableau t.shape n hhn).entrySum +
          (canonicalTableau t.shape m hhm).entrySum := by
        rw [canonicalTableau_entrySum_eq_of_eq hsh hhn (hnK k'),
          canonicalTableau_entrySum_eq_of_eq hsh hhm (hmK k')]
        exact hd_min_le_A k' hk'
      have hv_eq : t.leftTab.entrySum + t.rightTab.entrySum = d_min := hcond.1
      have hLeq : t.leftTab.entrySum = (canonicalTableau t.shape n hhn).entrySum := by omega
      have hReq : t.rightTab.entrySum = (canonicalTableau t.shape m hhm).entrySum := by omega
      have htL := (entrySum_eq_canonicalTableau_iff hhn hSl).1 hLeq
      have htR := (entrySum_eq_canonicalTableau_iff hhm hTr).1 hReq
      apply hnone
      refine ⟨t.shape, hhn, hhm, hr, hcard, ?_, ?_⟩
      · intro i
        have hi := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inr (Sum.inl i))) hcond.2
        simpa [mOfRem, quadMonomial_inr_inl, htL] using hi.symm
      · intro j
        have hj := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inr (Sum.inr j))) hcond.2
        simpa [mOfRem, quadMonomial_inr_inr, htR] using hj.symm
    apply hsupp_ne
    rw [hg_coeff d_min μ, hA0, hrem0, add_zero]
  obtain ⟨σ, hn, hm, hrσ, hcσ, hμY, hμZ⟩ := hwit
  let bideσ := bideterminant R (canonicalTableau σ n hn) (canonicalTableau σ m hm)
  let cA_sum : R := ∑ k ∈ A, if vdegK k = d_min ∧ mOfK k = μ then cA k else 0
  let cR_sum : R := (rem.map fun t ↦ if vdegRem t = d_min ∧ mOfRem t = μ then t.coeff else 0).sum
  have hA_fac :
      (∑ k ∈ A, if vdegK k = d_min ∧ mOfK k = μ then
        MvPolynomial.C (cA k) *
          bideterminant R (canonicalTableau k.1 n (hnK k)) (canonicalTableau k.1 m (hmK k))
        else 0) = MvPolynomial.C cA_sum * bideσ := by
    simp only [cA_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    split_ifs with hcond
    · have hcont : (canonicalTableau k.1 n (hnK k)).content =
          (canonicalTableau σ n hn).content := by
        funext i
        have hi := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inr (Sum.inl i))) hcond.2
        have hq := quadMonomial_inr_inl
          (pairExp ((orderedPairs n).map Sum.inl) (eA k) +
            pairExp ((orderedPairs m).map Sum.inr) (fA k))
          (canonicalTableau k.1 n (hnK k)).content (canonicalTableau k.1 m (hmK k)).content i
        exact (hq.symm.trans (by simpa [mOfK] using hi)).trans (hμY i)
      have hsh : k.1 = σ := canonicalTableau_content_injective (hnK k) hn hcont
      rw [bideterminant_canonical_eq_of_eq R hsh (hnK k) (hmK k) hn hm]
    · simp
  have hR_fac :
      (rem.map fun t ↦ if vdegRem t = d_min ∧ mOfRem t = μ then
        MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab else 0).sum =
      MvPolynomial.C cR_sum * bideσ := by
    have hmap_sum : ∀ (l : List R),
        MvPolynomial.C l.sum * bideσ = (l.map fun r ↦ MvPolynomial.C r * bideσ).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih => simp [add_mul, ih]
    simp only [cR_sum, hmap_sum, List.map_map, Function.comp_def]
    have hterm : ∀ t ∈ rem,
        (if vdegRem t = d_min ∧ mOfRem t = μ then
          MvPolynomial.C t.coeff * bideterminant R t.leftTab t.rightTab else 0) =
        MvPolynomial.C (if vdegRem t = d_min ∧ mOfRem t = μ then t.coeff else 0) * bideσ := by
      intro t ht
      split_ifs with hcond
      · obtain ⟨_, _, _, _, _, _, hSl, hTr, k', hk', hsh, _⟩ := hrem t ht
        have hhn : t.shape.rowLen 0 ≤ n := hsh ▸ hnK k'
        have hhm : t.shape.rowLen 0 ≤ m := hsh ▸ hmK k'
        have hL : (canonicalTableau t.shape n hhn).entrySum ≤ t.leftTab.entrySum :=
          entrySum_canonicalTableau_le hhn hSl
        have hR : (canonicalTableau t.shape m hhm).entrySum ≤ t.rightTab.entrySum :=
          entrySum_canonicalTableau_le hhm hTr
        have hkv : d_min ≤ (canonicalTableau t.shape n hhn).entrySum +
            (canonicalTableau t.shape m hhm).entrySum := by
          rw [canonicalTableau_entrySum_eq_of_eq hsh hhn (hnK k'),
            canonicalTableau_entrySum_eq_of_eq hsh hhm (hmK k')]
          exact hd_min_le_A k' hk'
        have hv_eq : t.leftTab.entrySum + t.rightTab.entrySum = d_min := hcond.1
        have hLeq : t.leftTab.entrySum = (canonicalTableau t.shape n hhn).entrySum := by omega
        have hReq : t.rightTab.entrySum = (canonicalTableau t.shape m hhm).entrySum := by omega
        have htL := (entrySum_eq_canonicalTableau_iff hhn hSl).1 hLeq
        have htR := (entrySum_eq_canonicalTableau_iff hhm hTr).1 hReq
        have hcont : (canonicalTableau t.shape n hhn).content =
            (canonicalTableau σ n hn).content := by
          funext i
          rw [← htL]
          have hi := congrArg (fun d : VarQuad n m →₀ ℕ ↦ d (Sum.inr (Sum.inl i))) hcond.2
          have hq := quadMonomial_inr_inl
            (pairExp ((orderedPairs n).map Sum.inl) t.eVec +
              pairExp ((orderedPairs m).map Sum.inr) t.fVec)
            t.leftTab.content t.rightTab.content i
          exact (hq.symm.trans (by simpa [mOfRem] using hi)).trans (hμY i)
        have hsh_eq : t.shape = σ := canonicalTableau_content_injective hhn hn hcont
        rw [htL, htR, bideterminant_canonical_eq_of_eq R hsh_eq hhn hhm hn hm]
      · simp
    exact congrArg List.sum (List.map_congr_left hterm)
  have hcoeff_fac : (g.coeff d_min).coeff μ = MvPolynomial.C (cA_sum + cR_sum) * bideσ := by
    rw [hg_coeff d_min μ, hA_fac, hR_fac, ← add_mul, ← map_add]
  have hc_ne : cA_sum + cR_sum ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hcoeff_fac
    exact hsupp_ne hcoeff_fac
  exact ⟨cA_sum + cR_sum, σ, hn, hm, hc_ne, hrσ, hcσ, hμY, hμZ, hcoeff_fac⟩

attribute [nolint defsWithUnderscore]
  VarQuad varQuadEquivFin weightedDiagLeft weightedDiagRight

end Papers.lipics_itcs_2026_49
