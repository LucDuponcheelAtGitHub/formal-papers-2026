module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Symbolic Powers of Cover Ideals of Simple Graphs

This module formalizes the prime decomposition and monomial support characterization of symbolic
powers of vertex cover ideals of finite simple graphs used in Hang–Tam–Vu (*Ordered alternating
paths and the depth of symbolic powers of cover ideals of graphs*, `arXiv:2607.04231v1`), proved in
Lean with standard Lean axioms:

- For any distinct vertices `u ≠ v` over an integral domain `k`, the two-variable coordinate prime
  ideal `(X u, X v)` satisfies `(X u, X v)^{(t)} = (X u, X v)^t`.
- For any finite simple graph `G` over an integral domain `k`, the minimal primes of
  `G.coverIdeal k` are precisely `(X u, X v)` for edges `G.Adj u v`.
- Consequently, `(G.coverIdeal k).minimalSymbolicPow t = ⨅ (u v) (_ : G.Adj u v), (X u, X v)^t`
  is a monomial ideal with support criterion
  `f ∈ (G.coverIdeal k).minimalSymbolicPow t ↔ ∀ m ∈ f.support, ∀ u v, G.Adj u v → t ≤ m u + m v`.

## Main declarations

* `Papers.arxiv_2607_04231.isPrime_span_pair_X`
* `Papers.arxiv_2607_04231.mem_span_pair_X_pow_iff`
* `Papers.arxiv_2607_04231.symbolicPow_span_pair_X`
* `Papers.arxiv_2607_04231.minimalPrimes_coverIdeal`
* `Papers.arxiv_2607_04231.coverIdeal_minimalSymbolicPow_eq_iInf`
* `Papers.arxiv_2607_04231.mem_coverIdeal_minimalSymbolicPow_iff`
* `Papers.arxiv_2607_04231.isMonomialIdeal_coverIdeal_minimalSymbolicPow`

## Source correspondence

Corresponds to Section 2.2 (lines 222–233) of
`Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04231

open scoped BigOperators

private lemma support_monomial_one {V R : Type*} [CommSemiring R] [Nontrivial R] (α : V →₀ ℕ) :
    (MvPolynomial.monomial α (1 : R)).support = {α} := by
  classical
  rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]

private lemma finsupp_finset_sum_apply {ι V : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (w : V) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-! ### Symbolic powers of cover ideals of arbitrary simple graphs -/

section CoverIdealSymbolicPow

private lemma span_pair_X_eq_coordVarIdeal {V k : Type*} [CommSemiring k] (u v : V) :
    Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k)) =
      MvPolynomial.coordVarIdeal k ({u, v} : Set V) := by
  rw [MvPolynomial.coordVarIdeal_def, Set.image_pair]

/-- Over a domain (or reduced semiring without zero divisors), `Ideal.span {X u, X v}` is a prime
ideal of `MvPolynomial V k`. -/
theorem isPrime_span_pair_X {V k : Type*} [CommSemiring k] [Nontrivial k] [NoZeroDivisors k]
    (u v : V) :
    (Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))).IsPrime := by
  rw [span_pair_X_eq_coordVarIdeal]
  exact MvPolynomial.isPrime_coordVarIdeal k ({u, v} : Set V)

private def pairDegUpperSet {V : Type*} (u v : V) (t : ℕ) : UpperSet (V →₀ ℕ) where
  carrier := {m : V →₀ ℕ | t ≤ m u + m v}
  upper' _ _ hle hm := hm.trans (Nat.add_le_add (hle u) (hle v))

private lemma mem_pairDegUpperSet_of_X {V k : Type*} [CommSemiring k] (u v : V) (w : V)
    (hw : w = u ∨ w = v) :
    (MvPolynomial.X w : MvPolynomial V k) ∈
      MvPolynomial.idealOfUpperSet k (pairDegUpperSet u v 1) := by
  refine MvPolynomial.mem_idealOfUpperSet_iff.mpr fun m hm ↦ ?_
  rw [MvPolynomial.X] at hm
  have hm' : m = Finsupp.single w 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm'; change 1 ≤ (Finsupp.single w 1) u + (Finsupp.single w 1) v
  rcases hw with rfl | rfl <;> simp [Finsupp.single_eq_same]

private lemma span_pair_X_pow_eq_idealOfUpperSet {V k : Type*} [CommSemiring k]
    {u v : V} (huv : u ≠ v) (t : ℕ) :
    (Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))) ^ t =
      MvPolynomial.idealOfUpperSet k (pairDegUpperSet u v t) := by
  classical
  let P : Ideal (MvPolynomial V k) := Ideal.span {MvPolynomial.X u, MvPolynomial.X v}
  refine le_antisymm ?_ ?_
  · induction t with
    | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        exact fun _ _ ↦ MvPolynomial.mem_idealOfUpperSet_iff.mpr fun _ _ ↦ Nat.zero_le _
    | succ n ih =>
        rw [pow_succ]
        refine Ideal.mul_le.mpr fun f hf g hg ↦
          MvPolynomial.mem_idealOfUpperSet_iff.mpr fun c hc ↦ ?_
        have hP : P ≤ MvPolynomial.idealOfUpperSet k (pairDegUpperSet u v 1) := by
          rw [Ideal.span_le]; rintro _ (rfl | h)
          · exact mem_pairDegUpperSet_of_X u v u (Or.inl rfl)
          · rw [Set.mem_singleton_iff.mp h]; exact mem_pairDegUpperSet_of_X u v v (Or.inr rfl)
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hc)
        have ha' : n ≤ a u + a v := (MvPolynomial.mem_idealOfUpperSet_iff.mp (ih hf)) a ha
        have hb' : 1 ≤ b u + b v := (MvPolynomial.mem_idealOfUpperSet_iff.mp (hP hg)) b hb
        change n + 1 ≤ (a + b) u + (a + b) v
        simp only [Finsupp.add_apply]; omega
  · rw [MvPolynomial.idealOfUpperSet_def, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    change t ≤ m u + m v at hm
    let a : ℕ := min t (m u)
    let b : ℕ := t - a
    have hle : Finsupp.single u a + Finsupp.single v b ≤ m := fun w ↦ by
      rw [Finsupp.add_apply]
      by_cases hwu : w = u <;> by_cases hwv : w = v
      · exact absurd (hwu.symm.trans hwv) huv
      · subst hwu; simp [hwv, a]
      · subst hwv; simp [hwu, b]; omega
      · simp [hwu, hwv]
    have hpow_mem : MvPolynomial.monomial (Finsupp.single u a + Finsupp.single v b) (1 : k) ∈
        P ^ t := by
      have hmul : MvPolynomial.monomial (Finsupp.single u a + Finsupp.single v b) (1 : k) =
          MvPolynomial.X u ^ a * MvPolynomial.X v ^ b := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmul, ← show a + b = t by omega, pow_add]
      exact Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) a)
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) b)
    exact MvPolynomial.monomial_one_mem_of_le hle hpow_mem

/-- Monomial support criterion for powers of a two-variable ideal `(X u, X v) ^ t` when
`u ≠ v`. -/
@[scoped grind =]
theorem mem_span_pair_X_pow_iff {V k : Type*} [CommSemiring k]
    {u v : V} (huv : u ≠ v) (t : ℕ) {f : MvPolynomial V k} :
    f ∈ (Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))) ^ t ↔
      ∀ m ∈ f.support, t ≤ m u + m v := by
  rw [span_pair_X_pow_eq_idealOfUpperSet huv t, MvPolynomial.mem_idealOfUpperSet_iff]; rfl

private lemma coeff_filter_pairDeg {V k : Type*} [CommSemiring k]
    (f : MvPolynomial V k) (u v : V) (d : ℕ) (m : V →₀ ℕ) :
    (∑ n ∈ f.support with n u + n v = d, MvPolynomial.monomial n (f.coeff n)).coeff m =
      if m u + m v = d then f.coeff m else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  split_ifs with hmd
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m
        (fun _ _ hnm ↦ by rw [MvPolynomial.coeff_monomial, ite_eq_right hnm])
        fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hmd⟩))]; simp
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact Finset.sum_eq_zero fun n hn ↦ by
        rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right fun heq : n = m ↦ hm (heq ▸ (Finset.mem_filter.mp hn).1)
  · exact Finset.sum_eq_zero fun n hn ↦ by
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right fun heq : n = m ↦ hmd (heq ▸ (Finset.mem_filter.mp hn).2)

/-- For distinct vertices `u ≠ v` over an integral domain `k`, every symbolic power of the
two-variable prime ideal `(X u, X v)` coincides with its ordinary power `(X u, X v) ^ t`. -/
theorem symbolicPow_span_pair_X {V k : Type*} [CommRing k] [IsDomain k]
    {u v : V} (huv : u ≠ v)
    [hP : (Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))).IsPrime]
    (t : ℕ) :
    (Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))).symbolicPow t =
      (Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))) ^ t := by
  classical
  let P : Ideal (MvPolynomial V k) := Ideal.span {MvPolynomial.X u, MvPolynomial.X v}
  refine le_antisymm ?_ (Ideal.pow_le_symbolicPow P t)
  intro r hr
  obtain ⟨s, hsP, hsr⟩ := Ideal.mem_symbolicPow_iff.mp hr
  by_contra hr_not
  rw [mem_span_pair_X_pow_iff huv t] at hr_not; push Not at hr_not
  let B : Finset (V →₀ ℕ) := r.support.filter fun m ↦ m u + m v < t
  have hB : B.Nonempty := let ⟨m, hm, hlt⟩ := hr_not; ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩
  obtain ⟨m₀, hm₀B, hm₀_min⟩ := B.exists_min_image (fun m ↦ m u + m v) hB
  let k₀ : ℕ := m₀ u + m₀ v
  have hk₀_lt : k₀ < t := (Finset.mem_filter.mp hm₀B).2
  have hr_ge : ∀ m ∈ r.support, k₀ ≤ m u + m v := fun m hm ↦ by
    by_cases hmB : m ∈ B
    · exact hm₀_min m hmB
    · exact hk₀_lt.le.trans (not_lt.mp fun hlt ↦ hmB (Finset.mem_filter.mpr ⟨hm, hlt⟩))
  have hs' : s ∉ MvPolynomial.coordVarIdeal k ({u, v} : Set V) := by
    rwa [← span_pair_X_eq_coordVarIdeal]
  rw [MvPolynomial.mem_coordVarIdeal_iff] at hs'; push Not at hs'
  obtain ⟨n₀, hn₀, hn₀z⟩ := hs'
  have hn₀u : n₀ u = 0 := hn₀z u (Set.mem_insert _ _)
  have hn₀v : n₀ v = 0 := hn₀z v (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let s₀ : MvPolynomial V k :=
    ∑ n ∈ s.support with n u + n v = 0, MvPolynomial.monomial n (s.coeff n)
  let r₀ : MvPolynomial V k :=
    ∑ m ∈ r.support with m u + m v = k₀, MvPolynomial.monomial m (r.coeff m)
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial V k ↦ p.coeff n₀) h0
    rw [coeff_filter_pairDeg, ite_eq_left (by omega : n₀ u + n₀ v = 0)] at hc
    exact MvPolynomial.mem_support_iff.mp hn₀ hc
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial V k ↦ p.coeff m₀) h0
    rw [coeff_filter_pairDeg, ite_eq_left rfl] at hc
    exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hm₀B).1 hc
  obtain ⟨c, hc_supp⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hs₀_ne hr₀_ne))
  have hc_deg : c u + c v = k₀ := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul s₀ r₀ hc_supp)
    have ha' : a u + a v = 0 := by_contra fun hne ↦ by
      have hc1 := MvPolynomial.mem_support_iff.mp ha
      rw [coeff_filter_pairDeg, ite_eq_right hne] at hc1; exact hc1 rfl
    have hb' : b u + b v = k₀ := by_contra fun hne ↦ by
      have hc2 := MvPolynomial.mem_support_iff.mp hb
      rw [coeff_filter_pairDeg, ite_eq_right hne] at hc2; exact hc2 rfl
    simp only [Finsupp.add_apply]; omega
  have hcoeff_eq : (s * r).coeff c = (s₀ * r₀).coeff c := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = c := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : s.coeff pq.1 = 0
    · change s.coeff pq.1 * r.coeff pq.2 = s₀.coeff pq.1 * r₀.coeff pq.2
      rw [coeff_filter_pairDeg s, coeff_filter_pairDeg r, hp0, zero_mul]; split_ifs <;> simp
    by_cases hq0 : r.coeff pq.2 = 0
    · change s.coeff pq.1 * r.coeff pq.2 = s₀.coeff pq.1 * r₀.coeff pq.2
      rw [coeff_filter_pairDeg s, coeff_filter_pairDeg r, hq0, mul_zero]; split_ifs <;> simp
    have hq_ge : k₀ ≤ pq.2 u + pq.2 v := hr_ge pq.2 (MvPolynomial.mem_support_iff.mpr hq0)
    have hsum_u : pq.1 u + pq.2 u = c u := congrArg (· u) hpq_eq
    have hsum_v : pq.1 v + pq.2 v = c v := congrArg (· v) hpq_eq
    have hp_deg : pq.1 u + pq.1 v = 0 := by omega
    have hq_deg : pq.2 u + pq.2 v = k₀ := by omega
    change s.coeff pq.1 * r.coeff pq.2 = s₀.coeff pq.1 * r₀.coeff pq.2
    rw [coeff_filter_pairDeg s, coeff_filter_pairDeg r, ite_eq_left hp_deg, ite_eq_left hq_deg]
  have hc_sr : c ∈ (s * r).support :=
    MvPolynomial.mem_support_iff.mpr (hcoeff_eq ▸ MvPolynomial.mem_support_iff.mp hc_supp)
  have hge := (mem_span_pair_X_pow_iff huv t).mp hsr c hc_sr; omega

/-- For a finite simple graph `G` over an integral domain `k`, the minimal primes of
`G.coverIdeal k` are precisely the two-variable coordinate prime ideals `Ideal.span {X u, X v}`
for edges `G.Adj u v`. -/
theorem minimalPrimes_coverIdeal {V k : Type*} [Finite V] [CommRing k] [IsDomain k]
    (G : SimpleGraph V) :
    (G.coverIdeal k).minimalPrimes =
      {P | ∃ u v : V, G.Adj u v ∧
        P = Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  ext Q; refine ⟨fun hQ ↦ ?_, ?_⟩
  · have hQprime : Q.IsPrime := hQ.isPrime
    have hex : ∃ u v : V, G.Adj u v ∧
        Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k)) ≤ Q := by
      by_contra hno; push Not at hno
      have hchoose : ∀ e ∈ G.edgeFinset, ∃ z : MvPolynomial V k,
          (∀ u v, e = s(u, v) →
            z ∈ Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))) ∧
          z ∉ Q := fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v =>
            have hnotle := hno u v (G.mem_edgeFinset.mp he)
            rw [IsConcreteLE.not_le_iff_exists] at hnotle
            obtain ⟨z, hzP, hzQ⟩ := hnotle
            refine ⟨z, fun a b hab ↦ ?_, hzQ⟩
            rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hzP
            · rwa [Set.pair_comm]
      choose z hz using hchoose
      let prodZ : MvPolynomial V k := ∏ e ∈ G.edgeFinset.attach, z e.1 e.2
      have hprod_notQ : prodZ ∉ Q := fun hmem ↦ by
        obtain ⟨e, _, heQ⟩ := (hQprime.prod_mem_iff).mp hmem; exact (hz e.1 e.2).2 heQ
      have hprod_in_J : prodZ ∈ G.coverIdeal k := by
        rw [G.coverIdeal_eq_iInf_span_pair_X k]; simp only [Ideal.mem_iInf]
        intro u v hadj
        have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem
          (fun e : {e // e ∈ G.edgeFinset} ↦ z e.1 e.2) (Finset.mem_attach _ ⟨s(u, v), he⟩)
        change (∏ e ∈ G.edgeFinset.attach, z e.1 e.2) ∈
          Ideal.span {MvPolynomial.X u, MvPolynomial.X v}
        rw [hw]; exact Ideal.mul_mem_right w _ ((hz s(u, v) he).1 u v rfl)
      exact hprod_notQ (hQ.le hprod_in_J)
    obtain ⟨u, v, hadj, hP_le_Q⟩ := hex
    have hP := isPrime_span_pair_X (k := k) u v
    have hcov_le_P : G.coverIdeal k ≤
        Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k)) := by
      rw [G.coverIdeal_eq_iInf_span_pair_X k]; exact iInf₂_le_of_le u v (iInf_le _ hadj)
    exact ⟨u, v, hadj, le_antisymm (hQ.2 ⟨inferInstance, hcov_le_P⟩ hP_le_Q) hP_le_Q⟩
  · rintro ⟨u, v, hadj, rfl⟩
    have hP := isPrime_span_pair_X (k := k) u v
    have hcov_le : G.coverIdeal k ≤
        Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k)) := by
      rw [G.coverIdeal_eq_iInf_span_pair_X k]; exact iInf₂_le_of_le u v (iInf_le _ hadj)
    refine ⟨⟨inferInstance, hcov_le⟩, fun Q ⟨hQprime, hcovQ⟩ hQP ↦ ?_⟩
    rw [Ideal.span_le]
    let rest : Finset V := Finset.univ \ {u, v}
    have hrest_not_P : MvPolynomial.squarefreeMonomial k rest ∉
        Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k)) := by
      rw [span_pair_X_eq_coordVarIdeal, MvPolynomial.mem_coordVarIdeal_iff]; push Not
      let α : V →₀ ℕ := ∑ w ∈ rest, Finsupp.single w 1
      have hsupp : (MvPolynomial.squarefreeMonomial k rest).support = {α} := by
        rw [MvPolynomial.squarefreeMonomial_eq_monomial]; exact support_monomial_one α
      refine ⟨α, hsupp ▸ Finset.mem_singleton_self α, fun w hw ↦ ?_⟩
      change (∑ x ∈ rest, Finsupp.single x 1) w = 0
      rw [finsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne ?_
      rintro rfl; exact (Finset.mem_sdiff.mp hx).2 (by rcases hw with rfl | rfl <;> simp)
    have hrest_not_Q : MvPolynomial.squarefreeMonomial k rest ∉ Q := fun h ↦ hrest_not_P (hQP h)
    have hmem_var : ∀ z ∈ ({u, v} : Set V), MvPolynomial.X z ∈ Q := fun z hz ↦ by
      let C : Finset V := insert z rest
      have hzv : z = u ∨ z = v := by
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (Set.mem_singleton_iff.mp hz')
      have hz_not_rest : z ∉ rest := fun h ↦
        (Finset.mem_sdiff.mp h).2 (by rcases hzv with rfl | rfl <;> simp)
      have hC_cov : G.IsVertexCover (C : Set V) := fun a b hab ↦ by
        by_cases ha : a ∈ ({u, v} : Finset V)
        · by_cases hb : b ∈ ({u, v} : Finset V)
          · have : a = z ∨ b = z := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
                rcases hzv with rfl | rfl <;> first | exact (hab.ne rfl).elim | tauto
            exact this.imp
              (fun h ↦ by subst h; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
              (fun h ↦ by subst h; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩)))
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩)))
      have hsq_in_Q : MvPolynomial.squarefreeMonomial k C ∈ Q :=
        hcovQ (G.squarefreeMonomial_mem_coverIdeal_iff k |>.mpr hC_cov)
      have hprod : MvPolynomial.squarefreeMonomial k C =
          MvPolynomial.X z * MvPolynomial.squarefreeMonomial k rest := by
        simp only [C, MvPolynomial.squarefreeMonomial_def]; exact Finset.prod_insert hz_not_rest
      rw [hprod] at hsq_in_Q
      exact (hQprime.mem_or_mem hsq_in_Q).resolve_right hrest_not_Q
    rintro _ (rfl | h)
    · exact hmem_var u (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp h]
      exact hmem_var v (Set.mem_insert_of_mem u (Set.mem_singleton v))

/-- Over an integral domain `k`, the `t`-th minimal-prime symbolic power of the cover ideal of a
finite simple graph `G` equals the intersection `⨅ (u v) (_ : G.Adj u v), (X u, X v) ^ t`. -/
theorem coverIdeal_minimalSymbolicPow_eq_iInf {V k : Type*} [Finite V] [CommRing k] [IsDomain k]
    (G : SimpleGraph V) (t : ℕ) :
    (G.coverIdeal k).minimalSymbolicPow t =
      ⨅ (u : V) (v : V) (_ : G.Adj u v),
        (Ideal.span ({MvPolynomial.X u, MvPolynomial.X v} : Set (MvPolynomial V k))) ^ t := by
  ext f; rw [Ideal.mem_minimalSymbolicPow_iff_forall]
  simp only [minimalPrimes_coverIdeal G, Set.mem_ofPred_eq, Ideal.mem_iInf]
  constructor
  · intro hf u v hadj
    have hP := isPrime_span_pair_X (k := k) u v
    have hmem := hf _ ⟨u, v, hadj, rfl⟩
    rwa [symbolicPow_span_pair_X hadj.ne t] at hmem
  · rintro hf P hP ⟨u, v, hadj, rfl⟩
    rw [symbolicPow_span_pair_X hadj.ne t]; exact hf u v hadj

/-- Monomial support criterion for symbolic powers of cover ideals of finite simple graphs:
`f ∈ (G.coverIdeal k).minimalSymbolicPow t` iff `t ≤ m u + m v` for every `m ∈ f.support` and
every edge `G.Adj u v`. -/
@[scoped grind =]
theorem mem_coverIdeal_minimalSymbolicPow_iff {V k : Type*} [Finite V] [CommRing k] [IsDomain k]
    {G : SimpleGraph V} {t : ℕ} {f : MvPolynomial V k} :
    f ∈ (G.coverIdeal k).minimalSymbolicPow t ↔
      ∀ m ∈ f.support, ∀ u v : V, G.Adj u v → t ≤ m u + m v := by
  rw [coverIdeal_minimalSymbolicPow_eq_iInf G t]; simp only [Ideal.mem_iInf]
  exact ⟨fun hf m hm u v hadj ↦ (mem_span_pair_X_pow_iff hadj.ne t).mp (hf u v hadj) m hm,
    fun hf u v hadj ↦ (mem_span_pair_X_pow_iff hadj.ne t).mpr fun m hm ↦ hf m hm u v hadj⟩

/-- Every symbolic power `(G.coverIdeal k).minimalSymbolicPow t` of a finite graph's cover ideal
is a monomial ideal. -/
theorem isMonomialIdeal_coverIdeal_minimalSymbolicPow {V k : Type*}
    [Finite V] [CommRing k] [IsDomain k] (G : SimpleGraph V) (t : ℕ) :
    MvPolynomial.IsMonomialIdeal ((G.coverIdeal k).minimalSymbolicPow t) := by
  rw [coverIdeal_minimalSymbolicPow_eq_iInf G t]
  refine MvPolynomial.isMonomialIdeal_iInf fun u ↦
    MvPolynomial.isMonomialIdeal_iInf fun v ↦ MvPolynomial.isMonomialIdeal_iInf fun _ ↦ ?_
  rw [span_pair_X_eq_coordVarIdeal]
  exact (MvPolynomial.isMonomialIdeal_coordVarIdeal k ({u, v} : Set V)).pow t

end CoverIdealSymbolicPow

end Papers.arxiv_2607_04231

end
