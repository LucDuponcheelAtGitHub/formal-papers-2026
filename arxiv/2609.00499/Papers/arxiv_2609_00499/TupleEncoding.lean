module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.Logics
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical Base-(|A| + 1) Tuple Encoding and Second-Order Signature Extension

This module provides the shared base-$(|A| + 1)$ numerical tuple encoding (`prelim.tex:29-30`)
and the canonical signature extension by a single second-order relation variable (`prelim.tex:223`):

1. `tupleVal`, `natToTupleFin`, `numbTupleVal`, `natToNumbTuple`: base-$(n + 1)$ encoding and
   decoding between `Fin k → Fin (n + 1)` (or `Tuple A (List.replicate k .numb)`) and
   `{0, ..., (n + 1)^k - 1}`, together with round-trip, strict lexicographic monotonicity, and
   isomorphism-invariance theorems.
2. `sigExtendRel`, `structExtendRel`, `permGraphTuple`: adding a second-order predicate symbol
   `X` of sort profile `w₀` to a relational signature `sig`, and the induced `TypedEquiv`
   for `graph(σ)`.

## Source correspondence

- `prelim.tex:29-30`: base-$(|A| + 1)$ encoding of numerical `k`-tuples.
- `prelim.tex:223`: second-order relation variable `X` of type `T^2` representing `graph(σ)`.
-/

public section

namespace Papers.arxiv_2609_00499

universe u u' v

/-! ### Base-(n + 1) Numerical Tuple Encoding -/

/-- Big-endian base-`(n + 1)` value of a numerical `k`-tuple `μ : Fin k → Fin (n + 1)`
(`prelim.tex:29`). -/
@[expose] def tupleVal (n : ℕ) {k : ℕ} (μ : Fin k → Fin (n + 1)) : ℕ :=
  ∑ i : Fin k, (n + 1) ^ (k - 1 - i.val) * (μ i).val

/-- Decode a natural number `m` into its big-endian base-`(n + 1)` numerical `k`-tuple
(modulo `(n + 1)^k`). -/
@[expose] def natToTupleFin (n k m : ℕ) : Fin k → Fin (n + 1) :=
  fun i ↦ ⟨(m / (n + 1) ^ (k - 1 - i.val)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

@[simp] lemma tupleVal_zero (n : ℕ) (μ : Fin 0 → Fin (n + 1)) : tupleVal n μ = 0 := by
  simp [tupleVal]

lemma tupleVal_succ (n k : ℕ) (μ : Fin (k + 1) → Fin (n + 1)) :
    tupleVal n μ = (n + 1) ^ k * (μ 0).val + tupleVal n (fun i : Fin k ↦ μ i.succ) := by
  simp only [tupleVal, Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
    Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : k - (i.val + 1) = k - 1 - i.val := by omega
  rw [h]

lemma tupleVal_lt (n : ℕ) : ∀ {k : ℕ} (μ : Fin k → Fin (n + 1)), tupleVal n μ < (n + 1) ^ k
  | 0, μ => by simp
  | k + 1, μ => by
    rw [tupleVal_succ]
    have htail : tupleVal n (fun i : Fin k ↦ μ i.succ) < (n + 1) ^ k := tupleVal_lt n _
    have hhead : (μ 0).val + 1 ≤ n + 1 := (μ 0).isLt
    calc (n + 1) ^ k * (μ 0).val + tupleVal n (fun i : Fin k ↦ μ i.succ)
        < (n + 1) ^ k * (μ 0).val + (n + 1) ^ k := Nat.add_lt_add_left htail _
      _ = (n + 1) ^ k * ((μ 0).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ (n + 1) ^ k * (n + 1) := Nat.mul_le_mul_left _ hhead
      _ = (n + 1) ^ (k + 1) := (pow_succ _ _).symm

/-- Strict lexicographic order on `Fin k → Fin (n + 1)`. -/
@[expose] def TupleLexLt {n k : ℕ} (μ ν : Fin k → Fin (n + 1)) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j < i → μ j = ν j) ∧ (μ i).val < (ν i).val

lemma tupleLexLt_trichotomy (n : ℕ) :
    ∀ {k : ℕ} (μ ν : Fin k → Fin (n + 1)), TupleLexLt μ ν ∨ μ = ν ∨ TupleLexLt ν μ
  | 0, _, _ => Or.inr (Or.inl (funext fun i ↦ i.elim0))
  | k + 1, μ, ν => by
    rcases lt_trichotomy (μ 0).val (ν 0).val with hlt | heq | hgt
    · exact Or.inl ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hlt⟩
    · have heq0 : μ 0 = ν 0 := Fin.ext heq
      rcases tupleLexLt_trichotomy n (fun i : Fin k ↦ μ i.succ) (fun i : Fin k ↦ ν i.succ) with
          ⟨i, hpre, hi⟩ | htail | ⟨i, hpre, hi⟩
      · refine Or.inl ⟨i.succ, fun j hj ↦ ?_, hi⟩
        revert hj
        refine Fin.cases (fun _ ↦ heq0) (fun j' hj' ↦ hpre j' (Fin.succ_lt_succ_iff.mp hj')) j
      · exact Or.inr (Or.inl (funext fun j ↦
          Fin.cases heq0 (fun j' ↦ congrFun htail j') j))
      · refine Or.inr (Or.inr ⟨i.succ, fun j hj ↦ ?_, hi⟩)
        revert hj
        refine Fin.cases (fun _ ↦ heq0.symm)
          (fun j' hj' ↦ hpre j' (Fin.succ_lt_succ_iff.mp hj')) j
    · exact Or.inr (Or.inr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hgt⟩)

lemma tupleVal_strictMono_lex (n : ℕ) :
    ∀ {k : ℕ} {μ ν : Fin k → Fin (n + 1)}, TupleLexLt μ ν → tupleVal n μ < tupleVal n ν
  | 0, _, _, ⟨i, _, _⟩ => i.elim0
  | k + 1, μ, ν, ⟨i, hpre, hlt⟩ => by
    revert hpre hlt
    refine Fin.cases ?_ ?_ i
    · intro _ hlt
      rw [tupleVal_succ, tupleVal_succ]
      have htail : tupleVal n (fun j : Fin k ↦ μ j.succ) < (n + 1) ^ k := tupleVal_lt n _
      have hhead : (μ 0).val + 1 ≤ (ν 0).val := hlt
      calc (n + 1) ^ k * (μ 0).val + tupleVal n (fun j : Fin k ↦ μ j.succ)
          < (n + 1) ^ k * (μ 0).val + (n + 1) ^ k := Nat.add_lt_add_left htail _
        _ = (n + 1) ^ k * ((μ 0).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ (n + 1) ^ k * (ν 0).val := Nat.mul_le_mul_left _ hhead
        _ ≤ (n + 1) ^ k * (ν 0).val + tupleVal n (fun j : Fin k ↦ ν j.succ) := Nat.le_add_right _ _
    · intro i' hpre hlt
      rw [tupleVal_succ, tupleVal_succ]
      have h0 : μ 0 = ν 0 := hpre 0 (Fin.succ_pos i')
      have hsub : TupleLexLt (fun j : Fin k ↦ μ j.succ) (fun j : Fin k ↦ ν j.succ) :=
        ⟨i', fun j hj ↦ hpre j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt⟩
      rw [h0]
      exact Nat.add_lt_add_left (tupleVal_strictMono_lex n hsub) _

lemma tupleVal_injective (n k : ℕ) : Function.Injective (tupleVal n (k := k)) := by
  intro μ ν heq
  rcases tupleLexLt_trichotomy n μ ν with h1 | rfl | h2
  · exact absurd heq (Nat.ne_of_lt (tupleVal_strictMono_lex n h1))
  · rfl
  · exact absurd heq.symm (Nat.ne_of_lt (tupleVal_strictMono_lex n h2))

private lemma mod_div_pow_mod (b m k r : ℕ) (hb : 0 < b) (hr : r < k) :
    ((m % b ^ k) / b ^ r) % b = (m / b ^ r) % b := by
  obtain ⟨t, ht⟩ : ∃ t, k = (r + 1) + t := ⟨k - (r + 1), by omega⟩
  have hdiv : b ^ (r + 1) ∣ b ^ k := by
    rw [ht, pow_add b (r + 1) t]
    exact dvd_mul_right _ _
  have h1 : (m / b ^ r) % b = (m % b ^ (r + 1)) / b ^ r := by
    have hmod : m % b ^ (r + 1) = b ^ r * ((m / b ^ r) % b) + (m % b ^ r) := by
      rw [pow_succ, Nat.mod_mul, add_comm]
    have hlt : m % b ^ r < b ^ r := Nat.mod_lt _ (pow_pos hb r)
    rw [hmod, Nat.mul_add_div (pow_pos hb r), Nat.div_eq_of_lt hlt, add_zero]
  have h2 : ((m % b ^ k) / b ^ r) % b = ((m % b ^ k) % b ^ (r + 1)) / b ^ r := by
    have hmod : (m % b ^ k) % b ^ (r + 1) =
        b ^ r * (((m % b ^ k) / b ^ r) % b) + ((m % b ^ k) % b ^ r) := by
      rw [pow_succ, Nat.mod_mul, add_comm]
    have hlt : (m % b ^ k) % b ^ r < b ^ r := Nat.mod_lt _ (pow_pos hb r)
    rw [hmod, Nat.mul_add_div (pow_pos hb r), Nat.div_eq_of_lt hlt, add_zero]
  rw [h1, h2, Nat.mod_mod_of_dvd m hdiv]

lemma tupleVal_natToTupleFin (n : ℕ) :
    ∀ {k m : ℕ}, m < (n + 1) ^ k → tupleVal n (natToTupleFin n k m) = m
  | 0, m, hm => by
    simp only [pow_zero] at hm
    simp only [tupleVal_zero]
    omega
  | k + 1, m, hm => by
    rw [tupleVal_succ]
    have hpos : 0 < (n + 1) ^ k := pow_pos (Nat.succ_pos n) k
    have hdiv_lt : m / (n + 1) ^ k < n + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      rw [pow_succ, mul_comm] at hm
      exact hm
    have h0 : (natToTupleFin n (k + 1) m 0).val = m / (n + 1) ^ k := by
      simp only [natToTupleFin, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      exact Nat.mod_eq_of_lt hdiv_lt
    have htail_eq : (fun i : Fin k ↦ natToTupleFin n (k + 1) m i.succ) =
        natToTupleFin n k (m % (n + 1) ^ k) := by
      funext i
      ext
      simp only [natToTupleFin, Fin.val_succ]
      have hexp : k + 1 - 1 - (i.val + 1) = k - 1 - i.val := by omega
      rw [hexp]
      exact (mod_div_pow_mod (n + 1) m k (k - 1 - i.val) (Nat.succ_pos n) (by omega)).symm
    rw [h0, htail_eq, tupleVal_natToTupleFin n (Nat.mod_lt m hpos)]
    exact Nat.div_add_mod m ((n + 1) ^ k)

lemma natToTupleFin_tupleVal (n k : ℕ) (μ : Fin k → Fin (n + 1)) :
    natToTupleFin n k (tupleVal n μ) = μ :=
  tupleVal_injective n k (tupleVal_natToTupleFin n (tupleVal_lt n μ))

lemma natToTupleFin_zero (n k : ℕ) : natToTupleFin n k 0 = fun _ ↦ 0 := by
  funext i
  ext
  simp [natToTupleFin]

lemma tupleVal_eq_zero_iff (n k : ℕ) (μ : Fin k → Fin (n + 1)) :
    tupleVal n μ = 0 ↔ μ = fun _ ↦ 0 := by
  constructor
  · intro h
    have heq := natToTupleFin_tupleVal n k μ
    rw [h, natToTupleFin_zero] at heq
    exact heq.symm
  · intro h
    subst h
    simp [tupleVal]

/-- Canonical base-`(|A| + 1)` value of a typed pure-numerical tuple
`μ : Tuple A (List.replicate k .numb)`. -/
@[expose] def numbTupleVal {A : Type u} [Fintype A] {k : ℕ}
    (μ : Tuple A (List.replicate k .numb)) : ℕ :=
  tupleVal (Fintype.card A) (tupleReplicateNumbEquiv A k μ)

/-- Canonical `Tuple A (List.replicate k .numb)` decoding a natural number `m` in base
`(|A| + 1)`. -/
@[expose] def natToNumbTuple (A : Type u) [Fintype A] (k m : ℕ) :
    Tuple A (List.replicate k .numb) :=
  (tupleReplicateNumbEquiv A k).symm (natToTupleFin (Fintype.card A) k m)

lemma numbTupleVal_def {A : Type u} [Fintype A] {k : ℕ}
    (μ : Tuple A (List.replicate k .numb)) :
    numbTupleVal μ = tupleVal (Fintype.card A) (tupleReplicateNumbEquiv A k μ) := by rfl

@[simp] lemma numbTupleVal_zero {A : Type u} [Fintype A]
    (μ : Tuple A (List.replicate 0 .numb)) : numbTupleVal μ = 0 :=
  tupleVal_zero _ _

lemma numbTupleVal_eq_zero_iff {A : Type u} [Fintype A] {k : ℕ}
    (μ : Tuple A (List.replicate k .numb)) :
    numbTupleVal μ = 0 ↔ tupleReplicateNumbEquiv A k μ = fun _ ↦ 0 :=
  tupleVal_eq_zero_iff (Fintype.card A) k _

lemma numbTupleVal_congr_equiv {A : Type u} [Fintype A] {k : ℕ}
    {μ ν : Tuple A (List.replicate k .numb)}
    (h : tupleReplicateNumbEquiv A k μ = tupleReplicateNumbEquiv A k ν) :
    numbTupleVal μ = numbTupleVal ν :=
  congrArg (tupleVal (Fintype.card A)) h

lemma numbTupleVal_singleton_eq {A : Type u} [Fintype A] (μ : Tuple A [.numb]) :
    numbTupleVal (k := 1) μ = (numbFin (μ ⟨0, by decide⟩)).val := by
  simp only [numbTupleVal, tupleVal, Fin.sum_univ_one, Fin.val_zero, Nat.sub_self, pow_zero,
    one_mul]
  rw [tupleReplicateNumbEquiv_apply A 1 μ 0]
  rfl

lemma numbTupleVal_lt {A : Type u} [Fintype A] {k : ℕ}
    (μ : Tuple A (List.replicate k .numb)) :
    numbTupleVal μ < (Fintype.card A + 1) ^ k :=
  tupleVal_lt (Fintype.card A) _

lemma numbTupleVal_natToNumbTuple {A : Type u} [Fintype A] {k m : ℕ}
    (hm : m < (Fintype.card A + 1) ^ k) :
    numbTupleVal (natToNumbTuple A k m) = m := by
  simp only [numbTupleVal, natToNumbTuple, Equiv.apply_symm_apply]
  exact tupleVal_natToTupleFin (Fintype.card A) hm

lemma natToNumbTuple_numbTupleVal {A : Type u} [Fintype A] {k : ℕ}
    (μ : Tuple A (List.replicate k .numb)) :
    natToNumbTuple A k (numbTupleVal μ) = μ := by
  simp only [numbTupleVal, natToNumbTuple, natToTupleFin_tupleVal, Equiv.symm_apply_apply]

lemma numbTupleVal_mapTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {k : ℕ} (f : A ≃ B) (μ : Tuple A (List.replicate k .numb)) :
    numbTupleVal (mapTuple f μ) = numbTupleVal μ := by
  simp only [numbTupleVal, tupleVal, Fintype.card_congr f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tupleReplicateNumbEquiv_mapTuple]

lemma natToNumbTuple_mapTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    (f : A ≃ B) (k m : ℕ) :
    mapTuple f (natToNumbTuple A k m) = natToNumbTuple B k m := by
  apply (tupleReplicateNumbEquiv B k).injective
  funext i
  ext
  rw [tupleReplicateNumbEquiv_mapTuple]
  simp only [natToNumbTuple, Equiv.apply_symm_apply, natToTupleFin, Fintype.card_congr f]

/-! ### Second-Order Signature Extension for Permutation-Graph Predicates -/

/-- Extend a typed relational signature `sig` with a fresh relation symbol of sort profile `w₀`
(used for second-order relation variables `X` of type `T^2` in `prelim.tex:223`). -/
@[expose] def sigExtendRel (sig : TypedRelSig.{v}) (w₀ : List VarSort) : TypedRelSig.{v} where
  Rel w := Sum (sig.Rel w) (ULift.{v} (PLift (w = w₀)))

/-- Interpret `(sigExtendRel sig w₀)` on `A` by interpreting the fresh relation symbol as `X`. -/
@[expose, instance_reducible]
def structExtendRel {sig : TypedRelSig.{v}} {A : Type u} [Fintype A] [TypedStructure sig A]
    {w₀ : List VarSort} (X : Tuple A w₀ → Prop) :
    TypedStructure (sigExtendRel sig w₀) A where
  relSet {w} R := {xs | match w, R with
    | _, .inl R => TypedStructure.interp R xs
    | _, .inr ⟨⟨hw⟩⟩ => X (cast (congrArg (Tuple A) hw) xs)}

/-- Encode `graph(σ)` as a predicate on `Tuple A (wt ++ wt)`. -/
@[expose] def permGraphTuple {A : Type u} [Fintype A] {wt : List VarSort}
    (σ : Equiv.Perm (Tuple A wt)) : Tuple A (wt ++ wt) → Prop :=
  fun st ↦ σ (splitTupleLeft st) = splitTupleRight st

@[simp] lemma permGraphTuple_append {A : Type u} [Fintype A] {wt : List VarSort}
    (σ : Equiv.Perm (Tuple A wt)) (s t : Tuple A wt) :
    permGraphTuple σ (appendTuple s t) ↔ σ s = t := by
  simp [permGraphTuple]

lemma isPermGraph_permGraphTuple {A : Type u} [Fintype A] {wt : List VarSort}
    (σ : Equiv.Perm (Tuple A wt)) :
    IsPermGraph (permGraphTuple σ) σ := by
  rw [isPermGraph_def]
  exact permGraphTuple_append σ

lemma splitTupleLeft_mapTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {w₁ w₂ : List VarSort} (f : A ≃ B) (x : Tuple A (w₁ ++ w₂)) :
    splitTupleLeft (mapTuple f x) = mapTuple f (splitTupleLeft x) := by
  have h := congrArg splitTupleLeft (mapTuple_append f (splitTupleLeft x) (splitTupleRight x))
  simp only [appendTuple_splitTuple, splitTupleLeft_appendTuple] at h
  exact h

lemma splitTupleRight_mapTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {w₁ w₂ : List VarSort} (f : A ≃ B) (x : Tuple A (w₁ ++ w₂)) :
    splitTupleRight (mapTuple f x) = mapTuple f (splitTupleRight x) := by
  have h := congrArg splitTupleRight (mapTuple_append f (splitTupleLeft x) (splitTupleRight x))
  simp only [appendTuple_splitTuple, splitTupleRight_appendTuple] at h
  exact h

lemma permGraphTuple_mapTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {wt : List VarSort} (f : A ≃ B) (σ : Equiv.Perm (Tuple A wt)) (st : Tuple A (wt ++ wt)) :
    permGraphTuple (Equiv.permCongr (mapTuple f) σ) (mapTuple f st) ↔
      permGraphTuple σ st := by
  simp only [permGraphTuple, splitTupleLeft_mapTuple, splitTupleRight_mapTuple,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact (mapTuple f).injective.eq_iff

/-- Lift a `sig`-isomorphism `e : TypedEquiv sig A B` to an isomorphism of the extensions by
`graph(σ)` and `graph(e^* σ (e^*)⁻¹)`. -/
@[expose] def typedEquivExtendPerm {sig : TypedRelSig.{v}} {A : Type u} {B : Type u'}
    [Fintype A] [Fintype B] [TypedStructure sig A] [TypedStructure sig B]
    (e : TypedEquiv sig A B) {wt : List VarSort} (σ : Equiv.Perm (Tuple A wt)) :
    @TypedEquiv (sigExtendRel sig (wt ++ wt)) A B _ _
      (structExtendRel (permGraphTuple σ))
      (structExtendRel (permGraphTuple (Equiv.permCongr (mapTuple e.toEquiv) σ))) :=
  @TypedEquiv.mk (sigExtendRel sig (wt ++ wt)) A B _ _
    (structExtendRel (permGraphTuple σ))
    (structExtendRel (permGraphTuple (Equiv.permCongr (mapTuple e.toEquiv) σ)))
    e.toEquiv
    (fun {w} R xs ↦ match w, R with
      | _, .inl R => e.map_rel R xs
      | _, .inr ⟨⟨hw⟩⟩ => by
        subst hw
        exact permGraphTuple_mapTuple e.toEquiv σ xs)

end Papers.arxiv_2609_00499
