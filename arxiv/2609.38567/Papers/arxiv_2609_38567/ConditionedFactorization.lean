module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Hylock, Matthew C. Lettington, Karl
   Michael Schmidt, "On c-polynomial factorisations", arXiv:2609.38567,
   https://arxiv.org/abs/2609.38567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PathProfileColoring
public import PaperLib.NumberTheory.ArithmeticFunction.AssociatedDivisorInversion
public import Papers.arxiv_2609_38567.JointFactorization

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.ChainOfFn

/-! # Conditioned Joint Ordered Factorisations

Section 4 of Hylock, Lettington, and Schmidt (`arXiv:2609.38567v2`, `cPFJOF_arXiv.tex`,
lines 1235--1416): bijections and exact counting formulas for maximal (Definition 6, Theorem 4,
Corollary 2) and square-free (Definition 7, Theorem 5 `\label{thm:sqf}`, Corollary 3
`\label{cor:sqf}`) joint ordered factorisations arising from $n > 1$, and the alternating
multinomial series for square-free joint ordered factorisations of $(n_1, \dots, n_m)$ (Theorem 6)
under standard Lean axioms. Source discrepancies: none. -/

public section

namespace Papers.arxiv_2609_38567

open scoped ArithmeticFunction.Omega Finset

private lemma one_le_cardFactors_of_one_lt {n : ℕ} (hn : 1 < n) : 1 ≤ Ω n :=
  Nat.le_cardFactors_of_mem_fixedLengthFactorizations
    (Nat.mem_fixedLengthFactorizations.mpr ⟨fun _ ↦ hn, Fin.prod_univ_one _⟩)
private lemma sum_Icc_stirlingSecond_sub_one {L : ℕ} (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Icc 1 L, (L - 1).stirlingSecond (m - 1) = (L - 1).bell := by
  rw [← SimpleGraph.sum_card_unlabeledPreciseColoring_pathGraph_eq_bell hL]
  exact Finset.sum_congr rfl fun _ hm ↦
    (SimpleGraph.card_unlabeledPreciseColoring_pathGraph hL (Finset.mem_Icc.mp hm).1).symm
private lemma sum_Icc_Icc_comm {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ m ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc m N, F m L =
      ∑ L ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 L, F m L := by
  rw [Finset.sum_sigma', Finset.sum_sigma']; refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simp only [Sigma.mk.injEq, heq_eq_eq] at h ⊢; exact ⟨h.2, h.1⟩)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega, rfl⟩)
    (fun _ _ ↦ rfl)
private lemma permMapJOF_one {m : ℕ} (ps : List (Fin m × ℕ)) :
    permMapJOF (1 : Equiv.Perm (Fin m)) ps = ps := by
  rw [permMapJOF_def]; induction ps with
  | nil => rfl | cons p tl ih => rcases p with ⟨j, f⟩; exact congrArg ((j, f) :: ·) ih
private lemma permMapJOF_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (ps : List (Fin m × ℕ)) :
    permMapJOF (σ * τ) ps = permMapJOF σ (permMapJOF τ ps) := by
  simp only [permMapJOF_def]; induction ps with
  | nil => rfl | cons p tl ih => rcases p with ⟨j, f⟩; exact congrArg ((σ (τ j), f) :: ·) ih
private lemma permMapJOF_forall_snd {m : ℕ} {P : ℕ → Prop} (σ : Equiv.Perm (Fin m))
    {ps : List (Fin m × ℕ)} (h : ∀ p ∈ ps, P p.2) : ∀ p ∈ permMapJOF σ ps, P p.2 := fun p hp ↦ by
  rw [permMapJOF_def] at hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h q hq
private lemma stabilizer_eq_bot_of_free {G α : Type*} [Group G] [MulAction G α]
    (hfree : ∀ {g : G} {x : α}, g • x = x → g = 1) (x : α) : MulAction.stabilizer G x = ⊥ := by
  ext g; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  exact ⟨hfree, fun h ↦ by subst h; exact one_smul _ x⟩
private def pathColoringOfList {m L : ℕ} (ps : List (Fin m × ℕ)) (hlen : ps.length = L)
    (hch : (ps.map Prod.fst).IsChain (· ≠ ·)) : (SimpleGraph.pathGraph L).Coloring (Fin m) :=
  SimpleGraph.Coloring.mk (fun i ↦ (ps[i.1]'(by omega)).1) fun {u v} hadj ↦ by
    rw [SimpleGraph.pathGraph_adj] at hadj; have hc := List.isChain_iff_getElem.mp hch
    rcases hadj with huv | hvu
    · have h := hc u.1 (by have := v.2; simp; omega)
      simp only [List.getElem_map] at h; simpa [← huv] using h
    · have h := hc v.1 (by have := u.2; simp; omega)
      simp only [List.getElem_map] at h; exact Ne.symm (by simpa [← hvu] using h)
@[simp] private lemma pathColoringOfList_apply {m L : ℕ} (ps : List (Fin m × ℕ))
    (hlen : ps.length = L) (hch : (ps.map Prod.fst).IsChain (· ≠ ·)) (i : Fin L) :
    pathColoringOfList ps hlen hch i = (ps[i.1]'(by omega)).1 := rfl

/-! ### Section 4.1: Maximal Joint Ordered Factorisations -/

/-- A joint ordered factorisation of `ntup` is maximal if every factor is prime. -/
def IsMaximalTupleJOF {m : ℕ} (ntup : Fin m → ℕ) (ps : List (Fin m × ℕ)) : Prop :=
  IsTupleJOF ntup ps ∧ ∀ p ∈ ps, p.2.Prime
lemma isMaximalTupleJOF_def {m : ℕ} (ntup : Fin m → ℕ) (ps : List (Fin m × ℕ)) :
    IsMaximalTupleJOF ntup ps ↔ IsTupleJOF ntup ps ∧ ∀ p ∈ ps, p.2.Prime := by rfl
/-- An $m$-part joint ordered factorisation from $n$ is maximal if every factor is prime. -/
def IsMaximalMPartJOF (m n : ℕ) (ps : List (Fin m × ℕ)) : Prop :=
  IsMPartJOF m n ps ∧ ∀ p ∈ ps, p.2.Prime
lemma isMaximalMPartJOF_def (m n : ℕ) (ps : List (Fin m × ℕ)) :
    IsMaximalMPartJOF m n ps ↔ IsMPartJOF m n ps ∧ ∀ p ∈ ps, p.2.Prime := by rfl
theorem isMaximalMPartJOF_iff {m n : ℕ} {ps : List (Fin m × ℕ)} :
    IsMaximalMPartJOF m n ps ↔ 1 < n ∧ 1 ≤ m ∧ (ps.map Prod.fst).IsChain (· ≠ ·) ∧
      (∀ j : Fin m, j ∈ ps.map Prod.fst) ∧ (∀ p ∈ ps, p.2.Prime) ∧
        (ps.map Prod.snd).prod = n := by
  rw [isMaximalMPartJOF_def, isMPartJOF_iff]
  exact ⟨fun ⟨⟨hn, hm, hc, hs, _, hp⟩, hpr⟩ ↦ ⟨hn, hm, hc, hs, hpr, hp⟩,
    fun ⟨hn, hm, hc, hs, hpr, hp⟩ ↦ ⟨⟨hn, hm, hc, hs, fun p m ↦ (hpr p m).one_lt, hp⟩, hpr⟩⟩
private lemma IsMaximalMPartJOF.length_eq_cardFactors {m n : ℕ} {ps : List (Fin m × ℕ)}
    (h : IsMaximalMPartJOF m n ps) : ps.length = Ω n :=
  Nat.eq_cardFactors_of_mem_primeOrderedFactorizations <| Nat.mem_primeOrderedFactorizations.mpr
    ⟨fun i ↦ h.2 _ (List.getElem_mem i.2),
      (Nat.mem_fixedLengthFactorizations.mp h.1.mem_fixedLengthFactorizations).2⟩
/-- Carrier type of $m$-part maximal joint ordered factorisations arising from $n$. -/
@[ext] structure MaximalMPartJOF (m n : ℕ) where
  /-- Underlying ordered list of `(index, prime)` pairs. -/
  toList : List (Fin m × ℕ)
  /-- Proof that `toList` is an $m$-part maximal joint ordered factorisation from `n`. -/
  isMaximalMPartJOF : IsMaximalMPartJOF m n toList
/-- Carrier type of all maximal joint ordered factorisations arising from $n$. -/
@[ext] structure MaximalAllJOF (n : ℕ) where
  /-- Number of parts $m$. -/
  parts : ℕ
  /-- Underlying $m$-part maximal joint ordered factorisation arising from $n$. -/
  jof : MaximalMPartJOF parts n
/-- Left action of `Equiv.Perm (Fin m)` on `MaximalMPartJOF m n` by permuting part indices. -/
instance instMulActionPermMaximalMPartJOF (m n : ℕ) :
    MulAction (Equiv.Perm (Fin m)) (MaximalMPartJOF m n) where
  smul σ x := ⟨permMapJOF σ x.toList, by
    obtain ⟨h1, h2⟩ := (isMaximalMPartJOF_def _ _ _).mp x.isMaximalMPartJOF
    exact (isMaximalMPartJOF_def _ _ _).mpr ⟨h1.permMap σ, permMapJOF_forall_snd σ h2⟩⟩
  one_smul x := by exact MaximalMPartJOF.ext (permMapJOF_one x.toList)
  mul_smul σ τ x := by exact MaximalMPartJOF.ext (permMapJOF_mul σ τ x.toList)
@[simp] lemma toList_perm_smul_maximalMPartJOF {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (x : MaximalMPartJOF m n) : (σ • x).toList = permMapJOF σ x.toList := by rfl
theorem eq_one_of_perm_smul_maximalMPartJOF_eq {m n : ℕ} {σ : Equiv.Perm (Fin m)}
    {x : MaximalMPartJOF m n} (h : σ • x = x) : σ = 1 :=
  eq_one_of_perm_smul_mPartJOF_eq
    (x := ⟨x.toList, ((isMaximalMPartJOF_def _ _ _).mp x.isMaximalMPartJOF).1⟩) <|
    MPartJOF.ext (by rw [toList_perm_smul_mPartJOF]; exact congrArg MaximalMPartJOF.toList h)
theorem stabilizer_perm_maximalMPartJOF_eq_bot (m n : ℕ) (x : MaximalMPartJOF m n) :
    MulAction.stabilizer (Equiv.Perm (Fin m)) x = ⊥ :=
  stabilizer_eq_bot_of_free eq_one_of_perm_smul_maximalMPartJOF_eq x
/-- Part-unlabeled $m$-part maximal joint ordered factorisations arising from $n$. -/
@[expose] def UnlabeledMaximalMPartJOF (m n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin m)) (MaximalMPartJOF m n)
/-- Carrier type of all part-unlabeled maximal joint ordered factorisations from $n$. -/
@[ext] structure UnlabeledMaximalAllJOF (n : ℕ) where
  /-- Number of parts $m$. -/
  parts : ℕ
  /-- Part-unlabeled $m$-part maximal joint ordered factorisation class. -/
  quot : UnlabeledMaximalMPartJOF parts n
/-- Bijection (`1 ≤ m`, `1 < n`) between `MaximalMPartJOF m n` and surjective proper `m`-colorings
of `SimpleGraph.pathGraph (Ω n)` paired with prime ordered factorisations of `n`. -/
def maximalMPartJOFEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) : MaximalMPartJOF m n ≃
    {c : (SimpleGraph.pathGraph (Ω n)).Coloring (Fin m) // Function.Surjective c} ×
      Nat.primeOrderedFactorizations (Ω n) n where
  toFun x :=
    have hlen : x.toList.length = Ω n := by exact x.isMaximalMPartJOF.length_eq_cardFactors
    have h := isMaximalMPartJOF_iff.mp x.isMaximalMPartJOF
    (⟨pathColoringOfList x.toList hlen h.2.2.1, fun j ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h.2.2.2.1 j)
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; exact ⟨⟨k, by omega⟩, rfl⟩⟩,
      ⟨fun i ↦ (x.toList[i.1]'(by omega)).2, Nat.mem_primeOrderedFactorizations.mpr
        ⟨fun _ ↦ h.2.2.2.2.1 _ (List.getElem_mem _), by
          rw [← List.prod_ofFn, show (List.ofFn fun i : Fin (Ω n) ↦
            (x.toList[i.1]'(by omega)).2) = x.toList.map Prod.snd from
            List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp, h.2.2.2.2.2]⟩⟩)
  invFun cf := ⟨List.ofFn fun i : Fin (Ω n) ↦ (cf.1.1 i, cf.2.1 i), by
    have hf := Nat.mem_primeOrderedFactorizations.mp cf.2.2
    have hfst : (List.ofFn fun i ↦ (cf.1.1 i, cf.2.1 i)).map Prod.fst = List.ofFn cf.1.1 :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hsnd : (List.ofFn fun i ↦ (cf.1.1 i, cf.2.1 i)).map Prod.snd = List.ofFn cf.2.1 :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    exact isMaximalMPartJOF_iff.mpr ⟨hn, hm, hfst ▸ List.isChain_ofFn.mpr fun _ _ ↦
      cf.1.1.valid (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)),
      fun j ↦ hfst ▸ let ⟨i, hi⟩ := cf.1.2 j; List.mem_ofFn.mpr ⟨i, hi⟩,
      fun _ hp ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp hp; hi ▸ hf.1 i,
      by rw [hsnd, List.prod_ofFn, hf.2]⟩⟩
  left_inv x := MaximalMPartJOF.ext <|
    List.ext_getElem (by simp [x.isMaximalMPartJOF.length_eq_cardFactors]) fun _ _ _ ↦ by simp
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
    Prod.ext (Subtype.ext (RelHom.ext fun _ ↦ by simp)) (Subtype.ext (funext fun _ ↦ by simp))
/-- Finite type instance on `MaximalMPartJOF m n`. -/
noncomputable instance instFintypeMaximalMPartJOF (m n : ℕ) : Fintype (MaximalMPartJOF m n) := by
  classical
  exact Fintype.ofInjective (fun x : MaximalMPartJOF m n ↦
    (⟨x.toList, ((isMaximalMPartJOF_def _ _ _).mp x.isMaximalMPartJOF).1⟩ : MPartJOF m n))
    fun _ _ h ↦ MaximalMPartJOF.ext (congrArg MPartJOF.toList h)
/-- Equivalence of `MaximalAllJOF n` with the dependent sum over `1 ≤ m ≤ Ω(n)`. -/
def maximalAllJOFEquivSigmaIcc (n : ℕ) :
    MaximalAllJOF n ≃ Σ m : Finset.Icc 1 (Ω n), MaximalMPartJOF m.1 n :=
  ⟨fun x ↦ ⟨⟨x.parts, Finset.mem_Icc.mpr ⟨(isMaximalMPartJOF_iff.mp x.jof.isMaximalMPartJOF).2.1,
    ((isMaximalMPartJOF_def _ _ _).mp x.jof.isMaximalMPartJOF).1.parts_le_cardFactors⟩⟩, x.jof⟩,
    fun y ↦ ⟨y.1.1, y.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
/-- Finite type instance on `MaximalAllJOF n`. -/
noncomputable instance instFintypeMaximalAllJOF (n : ℕ) : Fintype (MaximalAllJOF n) :=
  Fintype.ofEquiv _ (maximalAllJOFEquivSigmaIcc n).symm
/-- Finite type instance on `UnlabeledMaximalMPartJOF m n`. -/
noncomputable instance instFintypeUnlabeledMaximalMPartJOF (m n : ℕ) :
    Fintype (UnlabeledMaximalMPartJOF m n) := by
  classical
  exact Quotient.fintype (MulAction.orbitRel (Equiv.Perm (Fin m)) (MaximalMPartJOF m n))
/-- Equivalence of `UnlabeledMaximalAllJOF n` with the dependent sum over `1 ≤ m ≤ Ω(n)`. -/
def unlabeledMaximalAllJOFEquivSigmaIcc (n : ℕ) :
    UnlabeledMaximalAllJOF n ≃ Σ m : Finset.Icc 1 (Ω n), UnlabeledMaximalMPartJOF m.1 n :=
  ⟨fun x ↦ ⟨⟨x.parts, by
      obtain ⟨r, _⟩ := Quotient.exists_rep x.quot; have h := r.isMaximalMPartJOF
      exact Finset.mem_Icc.mpr ⟨(isMaximalMPartJOF_iff.mp h).2.1,
        ((isMaximalMPartJOF_def _ _ _).mp h).1.parts_le_cardFactors⟩⟩, x.quot⟩,
    fun y ↦ ⟨y.1.1, y.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
/-- Finite type instance on `UnlabeledMaximalAllJOF n`. -/
noncomputable instance instFintypeUnlabeledMaximalAllJOF (n : ℕ) :
    Fintype (UnlabeledMaximalAllJOF n) :=
  Fintype.ofEquiv _ (unlabeledMaximalAllJOFEquivSigmaIcc n).symm
theorem card_maximalMPartJOF {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    Fintype.card (MaximalMPartJOF m n) = Nat.multinomial n.primeFactors n.factorization *
      (m.factorial * (Ω n - 1).stirlingSecond (m - 1)) := by
  rw [Fintype.card_congr (maximalMPartJOFEquiv hm hn), Fintype.card_prod, Fintype.card_coe,
    ← SimpleGraph.precisePathChromaticCount_def,
    SimpleGraph.precisePathChromaticCount_eq_factorial_mul_stirlingSecond
      (one_le_cardFactors_of_one_lt hn) hm,
    Nat.card_primeOrderedFactorizations_cardFactors (by omega), mul_comm]
theorem card_maximalMPartJOF_mul_assoc {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    Fintype.card (MaximalMPartJOF m n) = Nat.multinomial n.primeFactors n.factorization *
      m.factorial * (Ω n - 1).stirlingSecond (m - 1) := by
  rw [card_maximalMPartJOF hm hn, mul_assoc]
theorem card_maximalAllJOF {n : ℕ} (hn : 1 < n) :
    Fintype.card (MaximalAllJOF n) = Nat.multinomial n.primeFactors n.factorization *
      ∑ m ∈ Finset.Icc 1 (Ω n), m.factorial * (Ω n - 1).stirlingSecond (m - 1) := by
  rw [Fintype.card_congr (maximalAllJOFEquivSigmaIcc n), Fintype.card_sigma,
    Finset.sum_coe_sort _ (fun m : ℕ ↦ Fintype.card (MaximalMPartJOF m n)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hm ↦ card_maximalMPartJOF (Finset.mem_Icc.mp hm).1 hn
theorem card_unlabeledMaximalMPartJOF {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    Fintype.card (UnlabeledMaximalMPartJOF m n) =
      Nat.multinomial n.primeFactors n.factorization * (Ω n - 1).stirlingSecond (m - 1) := by
  have heq : MaximalMPartJOF m n ≃ UnlabeledMaximalMPartJOF m n × Equiv.Perm (Fin m) :=
    MulAction.selfEquivOrbitsQuotientProd (stabilizer_perm_maximalMPartJOF_eq_bot m n)
  have h := Fintype.card_congr heq
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, card_maximalMPartJOF hm hn] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) (by linarith [h])
theorem card_unlabeledMaximalAllJOF {n : ℕ} (hn : 1 < n) :
    Fintype.card (UnlabeledMaximalAllJOF n) =
      Nat.multinomial n.primeFactors n.factorization * (Ω n - 1).bell := by
  rw [Fintype.card_congr (unlabeledMaximalAllJOFEquivSigmaIcc n), Fintype.card_sigma,
    Finset.sum_coe_sort _ (fun m : ℕ ↦ Fintype.card (UnlabeledMaximalMPartJOF m n)),
    ← sum_Icc_stirlingSecond_sub_one (one_le_cardFactors_of_one_lt hn), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hm ↦ card_unlabeledMaximalMPartJOF (Finset.mem_Icc.mp hm).1 hn

/-! ### Section 4.2: Square-Free Joint Ordered Factorisations -/

/-- A joint ordered factorisation of `ntup` is square-free if every factor is square-free. -/
def IsSqfreeTupleJOF {m : ℕ} (ntup : Fin m → ℕ) (ps : List (Fin m × ℕ)) : Prop :=
  IsTupleJOF ntup ps ∧ ∀ p ∈ ps, Squarefree p.2
lemma isSqfreeTupleJOF_def {m : ℕ} (ntup : Fin m → ℕ) (ps : List (Fin m × ℕ)) :
    IsSqfreeTupleJOF ntup ps ↔ IsTupleJOF ntup ps ∧ ∀ p ∈ ps, Squarefree p.2 := by rfl
/-- An $m$-part joint ordered factorisation from $n$ with all factors square-free. -/
def IsSqfreeMPartJOF (m n : ℕ) (ps : List (Fin m × ℕ)) : Prop :=
  IsMPartJOF m n ps ∧ ∀ p ∈ ps, Squarefree p.2
lemma isSqfreeMPartJOF_def (m n : ℕ) (ps : List (Fin m × ℕ)) :
    IsSqfreeMPartJOF m n ps ↔ IsMPartJOF m n ps ∧ ∀ p ∈ ps, Squarefree p.2 := by rfl
theorem isSqfreeMPartJOF_iff {m n : ℕ} {ps : List (Fin m × ℕ)} :
    IsSqfreeMPartJOF m n ps ↔ 1 < n ∧ 1 ≤ m ∧ (ps.map Prod.fst).IsChain (· ≠ ·) ∧
      (∀ j : Fin m, j ∈ ps.map Prod.fst) ∧ (∀ p ∈ ps, 1 < p.2 ∧ Squarefree p.2) ∧
        (ps.map Prod.snd).prod = n := by
  rw [isSqfreeMPartJOF_def, isMPartJOF_iff]
  exact ⟨fun ⟨⟨hn, hm, hc, hs, hg, hp⟩, hsq⟩ ↦ ⟨hn, hm, hc, hs, fun p m ↦ ⟨hg p m, hsq p m⟩, hp⟩,
    fun ⟨hn, hm, hc, hs, hgs, hp⟩ ↦
      ⟨⟨hn, hm, hc, hs, fun p m ↦ (hgs p m).1, hp⟩, fun p m ↦ (hgs p m).2⟩⟩
/-- Carrier type of square-free joint ordered factorisations of a fixed tuple `ntup`. -/
@[ext] structure SqfreeTupleJOF {m : ℕ} (ntup : Fin m → ℕ) where
  /-- Underlying ordered list of `(index, squarefree_factor)` pairs. -/
  toList : List (Fin m × ℕ)
  /-- Proof that `toList` is a square-free joint ordered factorisation of `ntup`. -/
  isSqfreeTupleJOF : IsSqfreeTupleJOF ntup toList
/-- Carrier type of $m$-part square-free joint ordered factorisations arising from $n$. -/
@[ext] structure SqfreeMPartJOF (m n : ℕ) where
  /-- Underlying ordered list of `(index, squarefree_factor)` pairs. -/
  toList : List (Fin m × ℕ)
  /-- Proof that `toList` is an $m$-part square-free joint ordered factorisation from `n`. -/
  isSqfreeMPartJOF : IsSqfreeMPartJOF m n toList
/-- Carrier type of all square-free joint ordered factorisations arising from $n$. -/
@[ext] structure SqfreeAllJOF (n : ℕ) where
  /-- Number of parts $m$. -/
  parts : ℕ
  /-- Underlying $m$-part square-free joint ordered factorisation arising from $n$. -/
  jof : SqfreeMPartJOF parts n
/-- Left action of `Equiv.Perm (Fin m)` on `SqfreeMPartJOF m n` by permuting part indices. -/
instance instMulActionPermSqfreeMPartJOF (m n : ℕ) :
    MulAction (Equiv.Perm (Fin m)) (SqfreeMPartJOF m n) where
  smul σ x := ⟨permMapJOF σ x.toList, by
    obtain ⟨h1, h2⟩ := (isSqfreeMPartJOF_def _ _ _).mp x.isSqfreeMPartJOF
    exact (isSqfreeMPartJOF_def _ _ _).mpr ⟨h1.permMap σ, permMapJOF_forall_snd σ h2⟩⟩
  one_smul x := by exact SqfreeMPartJOF.ext (permMapJOF_one x.toList)
  mul_smul σ τ x := by exact SqfreeMPartJOF.ext (permMapJOF_mul σ τ x.toList)
@[simp] lemma toList_perm_smul_sqfreeMPartJOF {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (x : SqfreeMPartJOF m n) : (σ • x).toList = permMapJOF σ x.toList := by rfl
theorem eq_one_of_perm_smul_sqfreeMPartJOF_eq {m n : ℕ} {σ : Equiv.Perm (Fin m)}
    {x : SqfreeMPartJOF m n} (h : σ • x = x) : σ = 1 :=
  eq_one_of_perm_smul_mPartJOF_eq
    (x := ⟨x.toList, ((isSqfreeMPartJOF_def _ _ _).mp x.isSqfreeMPartJOF).1⟩) <|
    MPartJOF.ext (by rw [toList_perm_smul_mPartJOF]; exact congrArg SqfreeMPartJOF.toList h)
theorem stabilizer_perm_sqfreeMPartJOF_eq_bot (m n : ℕ) (x : SqfreeMPartJOF m n) :
    MulAction.stabilizer (Equiv.Perm (Fin m)) x = ⊥ :=
  stabilizer_eq_bot_of_free eq_one_of_perm_smul_sqfreeMPartJOF_eq x
/-- Part-unlabeled $m$-part square-free joint ordered factorisations arising from $n$. -/
@[expose] def UnlabeledSqfreeMPartJOF (m n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin m)) (SqfreeMPartJOF m n)
/-- Carrier type of all part-unlabeled square-free joint ordered factorisations from $n$. -/
@[ext] structure UnlabeledSqfreeAllJOF (n : ℕ) where
  /-- Number of parts $m$. -/
  parts : ℕ
  /-- Part-unlabeled $m$-part square-free joint ordered factorisation class. -/
  quot : UnlabeledSqfreeMPartJOF parts n
/-- Length-stratified bijection between `SqfreeMPartJOF m n` (`1 ≤ m`, `1 < n`) and surjective
`m`-colorings of `SimpleGraph.pathGraph L` paired with square-free ordered factorisations. -/
def sqfreeMPartJOFEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) : SqfreeMPartJOF m n ≃
    Σ L : Finset.Icc m (Ω n), {c : (SimpleGraph.pathGraph L.1).Coloring (Fin m) //
      Function.Surjective c} × Nat.sqfreeOrderedFactorizations L.1 n :=
  let e₁ : SqfreeMPartJOF m n ≃ {x : MPartJOF m n // ∀ p ∈ x.toList, Squarefree p.2} :=
    ⟨fun x ↦ ⟨⟨x.toList, ((isSqfreeMPartJOF_def _ _ _).mp x.isSqfreeMPartJOF).1⟩,
        by exact ((isSqfreeMPartJOF_def _ _ _).mp x.isSqfreeMPartJOF).2⟩,
      fun x ↦ ⟨x.1.toList, (isSqfreeMPartJOF_def _ _ _).mpr ⟨x.1.isMPartJOF, x.2⟩⟩,
      fun _ ↦ SqfreeMPartJOF.ext rfl, fun _ ↦ Subtype.ext (MPartJOF.ext rfl)⟩
  let e₂ := (mPartJOFEquiv hm hn).symm.subtypeEquiv (p := fun t ↦ ∀ i, Squarefree (t.2.2.1 i))
    fun t ↦ by
      rw [toList_mPartJOFEquiv_symm]
      exact ⟨fun h _ hp ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp hp; hi ▸ h i,
        fun h i ↦ h (t.2.1.1 i, t.2.2.1 i) (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  (e₁.trans e₂.symm).trans ⟨fun t ↦ ⟨t.1.1, t.1.2.1, ⟨t.1.2.2.1, by
      have hf := Nat.mem_fixedLengthFactorizations.mp t.1.2.2.2
      exact Nat.mem_sqfreeOrderedFactorizations.mpr ⟨fun i ↦ ⟨hf.1 i, t.2 i⟩, hf.2⟩⟩⟩,
    fun s ↦ ⟨⟨s.1, s.2.1, ⟨s.2.2.1,
      Nat.sqfreeOrderedFactorizations_subset_fixedLengthFactorizations s.1.1 n s.2.2.2⟩⟩,
      fun i ↦ ((Nat.mem_sqfreeOrderedFactorizations.mp s.2.2.2).1 i).2⟩,
    fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
/-- Finite type instance on `SqfreeMPartJOF m n`. -/
noncomputable instance instFintypeSqfreeMPartJOF (m n : ℕ) : Fintype (SqfreeMPartJOF m n) := by
  classical
  exact Fintype.ofInjective (fun x : SqfreeMPartJOF m n ↦
    (⟨x.toList, ((isSqfreeMPartJOF_def _ _ _).mp x.isSqfreeMPartJOF).1⟩ : MPartJOF m n))
    fun _ _ h ↦ SqfreeMPartJOF.ext (congrArg MPartJOF.toList h)
/-- Finite type instance on `SqfreeTupleJOF ntup`. -/
noncomputable instance instFintypeSqfreeTupleJOF {m : ℕ} (ntup : Fin m → ℕ) :
    Fintype (SqfreeTupleJOF ntup) := by
  classical
  exact Fintype.ofInjective (fun x : SqfreeTupleJOF ntup ↦
    (⟨x.toList, ((isSqfreeTupleJOF_def _ _).mp x.isSqfreeTupleJOF).1⟩ : TupleJOF ntup))
    fun _ _ h ↦ SqfreeTupleJOF.ext (congrArg TupleJOF.toList h)
/-- Equivalence of `SqfreeAllJOF n` with the dependent sum over `1 ≤ m ≤ Ω(n)`. -/
def sqfreeAllJOFEquivSigmaIcc (n : ℕ) :
    SqfreeAllJOF n ≃ Σ m : Finset.Icc 1 (Ω n), SqfreeMPartJOF m.1 n :=
  ⟨fun x ↦ ⟨⟨x.parts, Finset.mem_Icc.mpr ⟨(isSqfreeMPartJOF_iff.mp x.jof.isSqfreeMPartJOF).2.1,
    ((isSqfreeMPartJOF_def _ _ _).mp x.jof.isSqfreeMPartJOF).1.parts_le_cardFactors⟩⟩, x.jof⟩,
    fun y ↦ ⟨y.1.1, y.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
/-- Finite type instance on `SqfreeAllJOF n`. -/
noncomputable instance instFintypeSqfreeAllJOF (n : ℕ) : Fintype (SqfreeAllJOF n) :=
  Fintype.ofEquiv _ (sqfreeAllJOFEquivSigmaIcc n).symm
/-- Finite type instance on `UnlabeledSqfreeMPartJOF m n`. -/
noncomputable instance instFintypeUnlabeledSqfreeMPartJOF (m n : ℕ) :
    Fintype (UnlabeledSqfreeMPartJOF m n) := by
  classical
  exact Quotient.fintype (MulAction.orbitRel (Equiv.Perm (Fin m)) (SqfreeMPartJOF m n))
/-- Equivalence of `UnlabeledSqfreeAllJOF n` with the dependent sum over `1 ≤ m ≤ Ω(n)`. -/
def unlabeledSqfreeAllJOFEquivSigmaIcc (n : ℕ) :
    UnlabeledSqfreeAllJOF n ≃ Σ m : Finset.Icc 1 (Ω n), UnlabeledSqfreeMPartJOF m.1 n :=
  ⟨fun x ↦ ⟨⟨x.parts, by
      obtain ⟨r, _⟩ := Quotient.exists_rep x.quot; have h := r.isSqfreeMPartJOF
      exact Finset.mem_Icc.mpr ⟨(isSqfreeMPartJOF_iff.mp h).2.1,
        ((isSqfreeMPartJOF_def _ _ _).mp h).1.parts_le_cardFactors⟩⟩, x.quot⟩,
    fun y ↦ ⟨y.1.1, y.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
/-- Finite type instance on `UnlabeledSqfreeAllJOF n`. -/
noncomputable instance instFintypeUnlabeledSqfreeAllJOF (n : ℕ) :
    Fintype (UnlabeledSqfreeAllJOF n) :=
  Fintype.ofEquiv _ (unlabeledSqfreeAllJOFEquivSigmaIcc n).symm
theorem card_sqfreeMPartJOF {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    Fintype.card (SqfreeMPartJOF m n) = ∑ L ∈ Finset.Icc m (Ω n),
      m.factorial * (L - 1).stirlingSecond (m - 1) *
        (ArithmeticFunction.assocDivisorNeg L n).natAbs := by
  rw [Fintype.card_congr (sqfreeMPartJOFEquiv hm hn), Fintype.card_sigma, Finset.sum_coe_sort _
    (fun L : ℕ ↦ Fintype.card ({c : (SimpleGraph.pathGraph L).Coloring (Fin m) //
      Function.Surjective c} × Nat.sqfreeOrderedFactorizations L n))]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  rw [Fintype.card_prod, Fintype.card_coe, ← SimpleGraph.precisePathChromaticCount_def,
    SimpleGraph.precisePathChromaticCount_eq_factorial_mul_stirlingSecond
      (hm.trans (Finset.mem_Icc.mp hL).1) hm, ← ArithmeticFunction.natAbs_assocDivisorNeg]
theorem cast_card_sqfreeMPartJOF {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    (Fintype.card (SqfreeMPartJOF m n) : ℤ) = ∑ L ∈ Finset.Icc m (Ω n),
      (m.factorial : ℤ) * ((L - 1).stirlingSecond (m - 1) : ℤ) *
        |ArithmeticFunction.assocDivisorNeg L n| := by
  simp only [card_sqfreeMPartJOF hm hn, Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs]
theorem card_sqfreeAllJOF {n : ℕ} (hn : 1 < n) :
    Fintype.card (SqfreeAllJOF n) = ∑ L ∈ Finset.Icc 1 (Ω n), ∑ m ∈ Finset.Icc 1 L,
      m.factorial * (L - 1).stirlingSecond (m - 1) *
        (ArithmeticFunction.assocDivisorNeg L n).natAbs := by
  rw [Fintype.card_congr (sqfreeAllJOFEquivSigmaIcc n), Fintype.card_sigma,
    Finset.sum_coe_sort _ (fun m : ℕ ↦ Fintype.card (SqfreeMPartJOF m n)), ← sum_Icc_Icc_comm]
  exact Finset.sum_congr rfl fun _ hm ↦ card_sqfreeMPartJOF (Finset.mem_Icc.mp hm).1 hn
theorem cast_card_sqfreeAllJOF {n : ℕ} (hn : 1 < n) :
    (Fintype.card (SqfreeAllJOF n) : ℤ) = ∑ L ∈ Finset.Icc 1 (Ω n), ∑ m ∈ Finset.Icc 1 L,
      (m.factorial : ℤ) * ((L - 1).stirlingSecond (m - 1) : ℤ) *
        |ArithmeticFunction.assocDivisorNeg L n| := by
  simp only [card_sqfreeAllJOF hn, Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs]
theorem card_unlabeledSqfreeMPartJOF {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    Fintype.card (UnlabeledSqfreeMPartJOF m n) = ∑ L ∈ Finset.Icc m (Ω n),
      (L - 1).stirlingSecond (m - 1) * (ArithmeticFunction.assocDivisorNeg L n).natAbs := by
  have heq : SqfreeMPartJOF m n ≃ UnlabeledSqfreeMPartJOF m n × Equiv.Perm (Fin m) :=
    MulAction.selfEquivOrbitsQuotientProd (stabilizer_perm_sqfreeMPartJOF_eq_bot m n)
  have h : m.factorial * Fintype.card (UnlabeledSqfreeMPartJOF m n) =
      Fintype.card (SqfreeMPartJOF m n) := by
    rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, mul_comm]
  have hrhs : Fintype.card (SqfreeMPartJOF m n) = m.factorial * ∑ L ∈ Finset.Icc m (Ω n),
      (L - 1).stirlingSecond (m - 1) * (ArithmeticFunction.assocDivisorNeg L n).natAbs := by
    rw [card_sqfreeMPartJOF hm hn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) (h.trans hrhs)
theorem card_unlabeledSqfreeAllJOF {n : ℕ} (hn : 1 < n) :
    Fintype.card (UnlabeledSqfreeAllJOF n) = ∑ L ∈ Finset.Icc 1 (Ω n),
      (L - 1).bell * (ArithmeticFunction.assocDivisorNeg L n).natAbs := by
  rw [Fintype.card_congr (unlabeledSqfreeAllJOFEquivSigmaIcc n), Fintype.card_sigma,
    Finset.sum_coe_sort _ (fun m : ℕ ↦ Fintype.card (UnlabeledSqfreeMPartJOF m n)),
    show (∑ m ∈ Finset.Icc 1 (Ω n), Fintype.card (UnlabeledSqfreeMPartJOF m n)) =
      ∑ m ∈ Finset.Icc 1 (Ω n), ∑ L ∈ Finset.Icc m (Ω n),
        (L - 1).stirlingSecond (m - 1) * (ArithmeticFunction.assocDivisorNeg L n).natAbs from
      Finset.sum_congr rfl fun _ hm ↦ card_unlabeledSqfreeMPartJOF (Finset.mem_Icc.mp hm).1 hn,
    sum_Icc_Icc_comm]
  exact Finset.sum_congr rfl fun _ hL ↦ by
    rw [← Finset.sum_mul, sum_Icc_stirlingSecond_sub_one (Finset.mem_Icc.mp hL).1]

/-! ### Section 4.3: Square-Free JOF Count of a Fixed $m$-Tuple $(n_1, \dots, n_m)$ -/

private def weavePairs {m : ℕ} : List (Fin m) → (Fin m → List ℕ) → List (Fin m × ℕ)
  | [], _ => []
  | j₀ :: w, fs => (j₀, (fs j₀).headD 0) :: weavePairs w (Function.update fs j₀ (fs j₀).tail)
private lemma map_fst_weavePairs {m : ℕ} (w : List (Fin m)) (fs : Fin m → List ℕ) :
    (weavePairs w fs).map Prod.fst = w := by
  induction w generalizing fs with | nil => rfl | cons _ _ ih => simp [weavePairs, ih]
private lemma filter_fst_map_snd_weavePairs {m : ℕ} {w : List (Fin m)} {fs : Fin m → List ℕ}
    (h : ∀ j : Fin m, (fs j).length = w.count j) (j : Fin m) :
    ((weavePairs w fs).filter (·.1 = j)).map Prod.snd = fs j := by
  classical
  induction w generalizing fs with
  | nil => have h0 := h j; simp at h0; exact h0.symm
  | cons j₀ tl ih =>
    have hj₀ : (fs j₀).length = tl.count j₀ + 1 := by simpa [List.count_cons_self] using h j₀
    rcases hfs : fs j₀ with _ | ⟨d, ds⟩
    · rw [hfs] at hj₀; simp at hj₀
    · have hupd : ∀ k : Fin m, (Function.update fs j₀ ds k).length = tl.count k := fun k ↦ by
        rcases eq_or_ne k j₀ with rfl | hk
        · rw [Function.update_self]; simpa [hfs] using hj₀
        · rw [Function.update_of_ne hk, h k, List.count_cons_of_ne (Ne.symm hk)]
      simp only [weavePairs, hfs, List.headD_cons, List.tail_cons, List.filter_cons]
      rcases eq_or_ne j j₀ with rfl | hj
      · simp [ih hupd, Function.update_self, hfs]
      · simp [Ne.symm hj, ih hupd, Function.update_of_ne hj]
private lemma weavePairs_of_list {m : ℕ} (ps : List (Fin m × ℕ)) :
    weavePairs (ps.map Prod.fst) (fun j ↦ (ps.filter (·.1 = j)).map Prod.snd) = ps := by
  classical
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨j₀, d⟩
    have hupd : Function.update (fun j : Fin m ↦ (((j₀, d) :: tl).filter (·.1 = j)).map Prod.snd)
        j₀ ((tl.filter (·.1 = j₀)).map Prod.snd) =
        fun j : Fin m ↦ ((tl.filter (·.1 = j)).map Prod.snd) := funext fun j ↦ by
      rcases eq_or_ne j j₀ with rfl | hj
      · exact Function.update_self _ _ _
      · rw [Function.update_of_ne hj]; simp [Ne.symm hj]
    simp [weavePairs, hupd, ih]
private lemma count_map_fst_eq_length_filter {m : ℕ} (ps : List (Fin m × ℕ)) (j : Fin m) :
    (ps.map Prod.fst).count j = (ps.filter (·.1 = j)).length := by
  induction ps with | nil => rfl | cons p _ ih =>
    rcases eq_or_ne p.1 j with rfl | hk <;> simp [List.count_cons_self, List.count_cons_of_ne, *]
/-- Part-occurrence multiplicity profile `ν_j` of `x : SqfreeTupleJOF ntup`. -/
def sqfreeTupleProfile {m : ℕ} {ntup : Fin m → ℕ} (x : SqfreeTupleJOF ntup) (j : Fin m) : ℕ :=
  (x.toList.filter (·.1 = j)).length
lemma sqfreeTupleProfile_def {m : ℕ} {ntup : Fin m → ℕ} (x : SqfreeTupleJOF ntup) :
    sqfreeTupleProfile x = fun j ↦ (x.toList.filter (·.1 = j)).length := by rfl
@[simp] lemma sqfreeTupleProfile_apply {m : ℕ} {ntup : Fin m → ℕ} (x : SqfreeTupleJOF ntup)
    (j : Fin m) : sqfreeTupleProfile x j = (x.toList.filter (·.1 = j)).length := by rfl
private lemma sqfreeTupleProfile_sum_eq_length {m : ℕ} {ntup : Fin m → ℕ}
    (x : SqfreeTupleJOF ntup) : ∑ j : Fin m, sqfreeTupleProfile x j = x.toList.length := by
  simp only [sqfreeTupleProfile_apply]; induction x.toList with
  | nil => simp
  | cons p tl ih =>
    have hr : ∑ j ∈ Finset.univ.erase p.1, ((p :: tl).filter (·.1 = j)).length =
        ∑ j ∈ Finset.univ.erase p.1, (tl.filter (·.1 = j)).length :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
    rw [List.length_cons, ← ih, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1), hr]; simp; omega
private def fiberFactorVec {m : ℕ} {ntup : Fin m → ℕ} (x : SqfreeTupleJOF ntup) (j : Fin m)
    {r : ℕ} (hr : sqfreeTupleProfile x j = r) (k : Fin r) : ℕ :=
  ((x.toList.filter (fun p : Fin m × ℕ ↦ decide (p.1 = j))).map Prod.snd)[k.1]'(by
    rw [List.length_map, ← sqfreeTupleProfile_apply, hr]; exact k.2)
private lemma fiberFactorVec_mem {m : ℕ} {ntup : Fin m → ℕ} (x : SqfreeTupleJOF ntup) (j : Fin m)
    {r : ℕ} (hr : sqfreeTupleProfile x j = r) :
    fiberFactorVec x j hr ∈ Nat.sqfreeOrderedFactorizations r (ntup j) := by
  let fs := (x.toList.filter (fun p : Fin m × ℕ ↦ decide (p.1 = j))).map Prod.snd
  have hlen : fs.length = r := by rw [List.length_map, ← sqfreeTupleProfile_apply, hr]
  refine Nat.mem_sqfreeOrderedFactorizations.mpr ⟨fun k ↦ ?_, ?_⟩
  · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp (List.getElem_mem (by omega : k.1 < fs.length))
    have hps := List.mem_of_mem_filter hp; rw [fiberFactorVec, ← hpeq]
    exact ⟨x.isSqfreeTupleJOF.1.one_lt_snd hps, x.isSqfreeTupleJOF.2 _ hps⟩
  · rw [← List.prod_ofFn, show List.ofFn (fiberFactorVec x j hr) = fs from
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [fiberFactorVec, fs]]
    exact x.isSqfreeTupleJOF.1.filter_prod_eq j
private lemma sqfreeTupleProfile_mem_piFinset {m : ℕ} {ntup : Fin m → ℕ}
    (x : SqfreeTupleJOF ntup) :
    sqfreeTupleProfile x ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))) := by
  refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_
  have hord := Nat.sqfreeOrderedFactorizations_subset_fixedLengthFactorizations _ _
    (fiberFactorVec_mem x j rfl)
  refine ⟨?_, Nat.le_cardFactors_of_mem_fixedLengthFactorizations hord⟩
  by_contra hlt
  have := (Nat.eq_zero_iff_eq_one_of_mem_fixedLengthFactorizations hord).mp (by omega)
  have := x.isSqfreeTupleJOF.1.one_lt_tuple j; omega
/-- Fiberwise bijection between square-free joint ordered factorisations of `ntup` with profile
`ν` and pairs of a profile-`ν` path coloring and component square-free ordered factorisations. -/
def sqfreeTupleJOFFiberEquiv {m : ℕ} {ntup : Fin m → ℕ} (hm : 1 ≤ m)
    (hgt : ∀ j : Fin m, 1 < ntup j) (ν : Fin m → ℕ) :
    {x : SqfreeTupleJOF ntup // sqfreeTupleProfile x = ν} ≃
      {c : (SimpleGraph.pathGraph (∑ j, ν j)).Coloring (Fin m) //
          ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j} ×
        (∀ j : Fin m, Nat.sqfreeOrderedFactorizations (ν j) (ntup j)) where
  toFun x :=
    have hlen : x.1.toList.length = ∑ j, ν j :=
      (sqfreeTupleProfile_sum_eq_length x.1).symm.trans (congrArg _ x.2)
    let c := pathColoringOfList x.1.toList hlen
      (by exact ((isSqfreeTupleJOF_def _ _).mp x.1.isSqfreeTupleJOF).1.isChain_fst)
    (⟨c, fun j ↦ by
        rw [← List.count_ofFn, show List.ofFn c = x.1.toList.map Prod.fst from
          List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [c],
          count_map_fst_eq_length_filter, ← sqfreeTupleProfile_apply, x.2]⟩,
      fun j ↦ ⟨fiberFactorVec x.1 j (congrFun x.2 j), by exact fiberFactorVec_mem x.1 j _⟩)
  invFun cg :=
    let ps := weavePairs (List.ofFn cg.1.1) (fun j ↦ List.ofFn (cg.2 j).1)
    have hfst : ps.map Prod.fst = List.ofFn cg.1.1 := map_fst_weavePairs _ _
    have hfilt : ∀ j : Fin m, ((ps.filter (·.1 = j)).map Prod.snd) = List.ofFn (cg.2 j).1 :=
      filter_fst_map_snd_weavePairs fun j ↦ by rw [List.length_ofFn, List.count_ofFn, cg.1.2 j]
    ⟨⟨ps, by
      have hprod : ∀ j, ((ps.filter (·.1 = j)).map Prod.snd).prod = ntup j := fun j ↦ by
        rw [hfilt j, List.prod_ofFn]; exact (Nat.mem_sqfreeOrderedFactorizations.mp (cg.2 j).2).2
      have hpos : 1 ≤ ps.length := List.length_pos_of_ne_nil fun h0 ↦ by
        have h := hprod ⟨0, hm⟩; simp [h0] at h; have := hgt ⟨0, hm⟩; omega
      have hsq : ∀ p ∈ ps, 1 < p.2 ∧ Squarefree p.2 := fun p hp ↦ by
        have hpf : p.2 ∈ (ps.filter (·.1 = p.1)).map Prod.snd :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, decide_eq_true rfl⟩)
        rw [hfilt p.1] at hpf; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hpf
        exact hk ▸ (Nat.mem_sqfreeOrderedFactorizations.mp (cg.2 p.1).2).1 k
      exact (isSqfreeTupleJOF_def _ _).mpr ⟨(isTupleJOF_def _ _).mpr ⟨hgt, hpos, hfst ▸
        List.isChain_ofFn.mpr fun _ _ ↦ cg.1.1.valid (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)),
        fun p hp ↦ (hsq p hp).1, hprod⟩, fun p hp ↦ (hsq p hp).2⟩⟩,
      funext fun j ↦ by rw [sqfreeTupleProfile_apply]; simpa using congrArg List.length (hfilt j)⟩
  left_inv x := Subtype.ext <| SqfreeTupleJOF.ext <| by
    rcases x with ⟨x₀, rfl⟩; have hlen := (sqfreeTupleProfile_sum_eq_length x₀).symm
    have hof_c : List.ofFn (pathColoringOfList x₀.toList hlen
        ((isSqfreeTupleJOF_def _ _).mp x₀.isSqfreeTupleJOF).1.isChain_fst) =
        x₀.toList.map Prod.fst := List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
    have hof_g : (fun j ↦ List.ofFn (fiberFactorVec x₀ j rfl)) =
        fun j : Fin m ↦ (x₀.toList.filter (·.1 = j)).map Prod.snd := funext fun j ↦
      List.ext_getElem (by rw [List.length_ofFn, List.length_map, ← sqfreeTupleProfile_apply])
        fun _ _ _ ↦ by simp [fiberFactorVec]
    dsimp only; rw [hof_c, hof_g, weavePairs_of_list]
  right_inv := fun ⟨⟨c, hc⟩, g⟩ ↦ by
    let ps := weavePairs (List.ofFn c) (fun j ↦ List.ofFn (g j).1)
    have hfst : ps.map Prod.fst = List.ofFn c := map_fst_weavePairs _ _
    have hfilt : ∀ j : Fin m, ((ps.filter (·.1 = j)).map Prod.snd) = List.ofFn (g j).1 :=
      filter_fst_map_snd_weavePairs fun j ↦ by rw [List.length_ofFn, List.count_ofFn, hc j]
    have hlen : ps.length = ∑ j, ν j := by rw [← List.length_map Prod.fst, hfst, List.length_ofFn]
    refine Prod.ext (Subtype.ext (RelHom.ext fun i ↦ ?_))
      (funext fun j ↦ Subtype.ext (funext fun k ↦ ?_))
    · simpa [List.getElem?_eq_getElem (by omega : i.1 < ps.length)] using
        congrArg (fun l : List (Fin m) ↦ l[i.1]?) hfst
    · have hk : k.1 < ((ps.filter (·.1 = j)).map Prod.snd).length := by
        rw [hfilt j, List.length_ofFn]; exact k.2
      simpa [fiberFactorVec, List.getElem?_eq_getElem hk] using
        congrArg (fun l : List ℕ ↦ l[k.1]?) (hfilt j)
/-- Profile-stratified equivalence of `SqfreeTupleJOF ntup` across `∏ j, Icc 1 (Ω (ntup j))`. -/
def sqfreeTupleJOFEquiv {m : ℕ} {ntup : Fin m → ℕ} (hm : 1 ≤ m) (hgt : ∀ j : Fin m, 1 < ntup j) :
    SqfreeTupleJOF ntup ≃ Σ ν : Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))),
      {c : (SimpleGraph.pathGraph (∑ j, ν.1 j)).Coloring (Fin m) //
          ∀ j : Fin m, #{i : Fin (∑ j, ν.1 j) | c i = j} = ν.1 j} ×
        (∀ j : Fin m, Nat.sqfreeOrderedFactorizations (ν.1 j) (ntup j)) :=
  Equiv.trans
    ⟨fun x ↦ ⟨⟨sqfreeTupleProfile x, by exact sqfreeTupleProfile_mem_piFinset x⟩, x, rfl⟩,
      fun y ↦ y.2.1, fun _ ↦ rfl, fun ⟨⟨_, _⟩, _, hx⟩ ↦ by dsimp at hx; subst hx; rfl⟩
    (Equiv.sigmaCongrRight fun ν ↦ sqfreeTupleJOFFiberEquiv hm hgt ν.1)
theorem cast_card_sqfreeTupleJOF_eq_sum_profile {m : ℕ} {ntup : Fin m → ℕ} (hm : 1 ≤ m)
    (hgt : ∀ j : Fin m, 1 < ntup j) :
    (Fintype.card (SqfreeTupleJOF ntup) : ℤ) =
      ∑ ν ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))),
        (SimpleGraph.pathProfileColoringCount m ν : ℤ) * ∏ j : Fin m,
          (-1 : ℤ) ^ (Ω (ntup j) + ν j) * ArithmeticFunction.assocDivisorNeg (ν j) (ntup j) := by
  rw [Fintype.card_congr (sqfreeTupleJOFEquiv hm hgt), Fintype.card_sigma, Finset.sum_coe_sort _
    (fun ν : Fin m → ℕ ↦ Fintype.card ({c : (SimpleGraph.pathGraph (∑ j, ν j)).Coloring (Fin m) //
      ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j} ×
      (∀ j : Fin m, Nat.sqfreeOrderedFactorizations (ν j) (ntup j)))), Nat.cast_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Fintype.card_prod, ← SimpleGraph.pathProfileColoringCount_def, Fintype.card_pi,
    Nat.cast_mul, Nat.cast_prod]
  exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by
    rw [Fintype.card_coe, ← ArithmeticFunction.neg_one_pow_mul_assocDivisorNeg])
private lemma cardFactors_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) : Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht : ∀ i ∈ t, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ArithmeticFunction.cardFactors_mul
      (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.mpr ht), ih ht]
private lemma sum_Icc_choose_mul_assocDivisorNeg {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    ∑ v ∈ Finset.Icc 1 (Ω n),
        ((v - 1).choose (l - 1) : ℤ) * ArithmeticFunction.assocDivisorNeg v n =
      ArithmeticFunction.nontrivialDivisor l n := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left hl) fun v hv hnot ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_Icc] at hv hnot; omega),
        Nat.cast_zero, zero_mul],
    ← ArithmeticFunction.sum_range_choose_mul_assocDivisorNeg hl n,
    ← Finset.sum_subset (Finset.filter_subset (fun k ↦ k + l ≤ Ω n) (Finset.range (Ω n + 1)))
      fun k hk hnot ↦ by
        simp only [Finset.mem_filter, hk, true_and, not_le] at hnot
        rw [ArithmeticFunction.assocDivisorNeg_eq_zero_of_cardFactors_lt hnot, mul_zero]]
  refine Finset.sum_bij (fun v _ ↦ v - l)
    (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hv ⊢; omega)
    (fun v₁ hv₁ v₂ hv₂ h ↦ by simp only [Finset.mem_Icc] at hv₁ hv₂; omega)
    (fun k hk ↦ ⟨k + l, by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega,
      Nat.add_sub_cancel _ _⟩) fun v hv ↦ ?_
  rw [show v - 1 = (l - 1) + (v - l) by have := (Finset.mem_Icc.mp hv).1; omega,
    Nat.choose_symm_add, show v - l + l - 1 = (l - 1) + (v - l) by
      have := (Finset.mem_Icc.mp hv).1; omega, Nat.sub_add_cancel (Finset.mem_Icc.mp hv).1]
private lemma cast_pathProfileColoringCount_eq_sum_Icc {m : ℕ} {ν M : Fin m → ℕ}
    (hν : ∀ j, 1 ≤ ν j) (hM : ∀ j, ν j ≤ M j) :
    (SimpleGraph.pathProfileColoringCount m ν : ℤ) =
      ∑ l ∈ Fintype.piFinset (fun j ↦ Finset.Icc 1 (M j)),
        (Nat.multinomial Finset.univ l : ℤ) *
          ∏ j : Fin m, (-1 : ℤ) ^ (ν j - l j) * ((ν j - 1).choose (l j - 1) : ℤ) := by
  classical
  rw [SimpleGraph.cast_pathProfileColoringCount_eq_alternating_sum hν,
    ← Finset.sum_subset (Fintype.piFinset_subset _ _ fun j ↦ Finset.Icc_subset_Icc_right (hM j))]
  · refine Finset.sum_bij (fun k _ j ↦ ν j - k j)
      (fun k hk ↦ Fintype.mem_piFinset.mpr fun j ↦ by
        have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ funext fun j ↦ by
        have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk₁ j)
        have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk₂ j); have := congrFun h j; omega)
      (fun l hl ↦ ⟨fun j ↦ ν j - l j, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j); omega), funext fun j ↦ by
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j); dsimp; omega⟩) fun k hk ↦ ?_
    have hp : (∏ i, (-1 : ℤ) ^ k i) * ∏ j, ((ν j - 1).choose (k j) : ℤ) =
        ∏ j, (-1 : ℤ) ^ (ν j - (ν j - k j)) * ((ν j - 1).choose (ν j - k j - 1) : ℤ) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)
      rw [show ν j - (ν j - k j) = k j by omega, show ν j - k j - 1 = ν j - 1 - k j by omega,
        Nat.choose_symm (by omega)]
    dsimp only
    rw [← Finset.prod_pow_eq_pow_sum Finset.univ k (-1 : ℤ), mul_right_comm, hp, mul_comm]
  · intro l hl hnot
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hl hnot
    obtain ⟨j₀, hj₀⟩ := hnot; rw [Finset.prod_eq_zero (Finset.mem_univ j₀), mul_zero]
    rw [Nat.choose_eq_zero_of_lt (by have := hl j₀; have := hν j₀; omega : ν j₀ - 1 < l j₀ - 1),
      Nat.cast_zero, mul_zero]
private lemma signed_choose_mul_assoc {v l a : ℕ} (hv : 1 ≤ v) (hl : 1 ≤ l) (c : ℤ) :
    ((-1 : ℤ) ^ (v - l) * ((v - 1).choose (l - 1) : ℤ)) * ((-1 : ℤ) ^ (a + v) * c) =
      (-1 : ℤ) ^ a * (-1 : ℤ) ^ l * (((v - 1).choose (l - 1) : ℤ) * c) := by
  by_cases hle : l ≤ v
  · have hs : (-1 : ℤ) ^ (v - l) * (-1 : ℤ) ^ (a + v) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ l := by
      rw [← pow_add, show v - l + (a + v) = a + l + 2 * (v - l) by omega,
        pow_add, pow_add, pow_mul]; norm_num
    have hr : ((-1 : ℤ) ^ (v - l) * ((v - 1).choose (l - 1) : ℤ)) * ((-1 : ℤ) ^ (a + v) * c) =
      ((-1 : ℤ) ^ (v - l) * (-1 : ℤ) ^ (a + v)) * (((v - 1).choose (l - 1) : ℤ) * c) := by ring
    rw [hr, hs]
  · rw [Nat.choose_eq_zero_of_lt (by omega : v - 1 < l - 1), Nat.cast_zero]; ring
theorem cast_card_sqfreeTupleJOF_eq_sum_piFinset {m : ℕ} {ntup : Fin m → ℕ} (hm : 1 ≤ m)
    (hgt : ∀ j : Fin m, 1 < ntup j) :
    (Fintype.card (SqfreeTupleJOF ntup) : ℤ) = (-1 : ℤ) ^ Ω (∏ j, ntup j) *
      ∑ l ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))),
        (-1 : ℤ) ^ (∑ j, l j) * (Nat.multinomial Finset.univ l : ℤ) *
          ∏ j, (ArithmeticFunction.nontrivialDivisor (l j) (ntup j) : ℤ) := by
  classical
  rw [cast_card_sqfreeTupleJOF_eq_sum_profile hm hgt, Finset.sum_congr rfl fun ν hν ↦ show _ =
      ∑ l ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))),
        (Nat.multinomial Finset.univ l : ℤ) * (∏ j : Fin m, (-1 : ℤ) ^ Ω (ntup j)) *
          (∏ j : Fin m, (-1 : ℤ) ^ l j) * ∏ j : Fin m, ((ν j - 1).choose (l j - 1) : ℤ) *
            ArithmeticFunction.assocDivisorNeg (ν j) (ntup j) by
    have hνm := fun j ↦ Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hν j)
    rw [cast_pathProfileColoringCount_eq_sum_Icc (fun j ↦ (hνm j).1) (fun j ↦ (hνm j).2),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun j _ ↦ signed_choose_mul_assoc (hνm j).1
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j)).1 _,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring,
    Finset.sum_comm, Finset.mul_sum,
    cardFactors_prod_finset Finset.univ ntup (fun j _ ↦ by have := hgt j; omega),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [← Finset.mul_sum, (Finset.prod_univ_sum (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j)))
      fun j v ↦ ((v - 1).choose (l j - 1) : ℤ) *
        ArithmeticFunction.assocDivisorNeg v (ntup j)).symm,
    Finset.prod_congr rfl fun j _ ↦ sum_Icc_choose_mul_assocDivisorNeg
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j)).1 _, ← Finset.prod_pow_eq_pow_sum]; ring
private lemma hasSum_sqfreeTupleJOF_term {m : ℕ} (ntup : Fin m → ℕ) :
    HasSum (fun l : {l : Fin m → ℕ // ∀ j, 1 ≤ l j} ↦
      (-1 : ℤ) ^ (∑ j, l.1 j) * (Nat.multinomial Finset.univ l.1 : ℤ) *
        ∏ j, (ArithmeticFunction.nontrivialDivisor (l.1 j) (ntup j) : ℤ))
      (∑ l ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))),
        (-1 : ℤ) ^ (∑ j, l j) * (Nat.multinomial Finset.univ l : ℤ) *
          ∏ j, (ArithmeticFunction.nontrivialDivisor (l j) (ntup j) : ℤ)) := by
  classical
  let Box := Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j)))
  rw [← Finset.sum_subtype_of_mem (fun l ↦ (-1 : ℤ) ^ (∑ j, l j) *
      (Nat.multinomial Finset.univ l : ℤ) *
      ∏ j, (ArithmeticFunction.nontrivialDivisor (l j) (ntup j) : ℤ))
    (fun l hl j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j)).1)]
  refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
  have hnot : l.1 ∉ Box := fun hmem ↦ hl (Finset.mem_subtype.mpr hmem)
  simp only [Box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hnot
  obtain ⟨j₀, hj₀⟩ := hnot; rw [Finset.prod_eq_zero (Finset.mem_univ j₀), mul_zero]
  rw [ArithmeticFunction.nontrivialDivisor_eq_zero_of_cardFactors_lt
    (by have := l.2 j₀; omega), Nat.cast_zero]
theorem summable_sqfreeTupleJOF_term {m : ℕ} (ntup : Fin m → ℕ) :
    Summable fun l : {l : Fin m → ℕ // ∀ j, 1 ≤ l j} ↦
      (-1 : ℤ) ^ (∑ j, l.1 j) * (Nat.multinomial Finset.univ l.1 : ℤ) *
        ∏ j, (ArithmeticFunction.nontrivialDivisor (l.1 j) (ntup j) : ℤ) :=
  (hasSum_sqfreeTupleJOF_term ntup).summable
theorem cast_card_sqfreeTupleJOF_eq_tsum {m : ℕ} {ntup : Fin m → ℕ} (hm : 1 ≤ m)
    (hgt : ∀ j : Fin m, 1 < ntup j) :
    (Fintype.card (SqfreeTupleJOF ntup) : ℤ) = (-1 : ℤ) ^ Ω (∏ j, ntup j) *
      ∑' l : {l : Fin m → ℕ // ∀ j, 1 ≤ l j},
        (-1 : ℤ) ^ (∑ j, l.1 j) * (Nat.multinomial Finset.univ l.1 : ℤ) *
          ∏ j, (ArithmeticFunction.nontrivialDivisor (l.1 j) (ntup j) : ℤ) := by
  rw [cast_card_sqfreeTupleJOF_eq_sum_piFinset hm hgt, (hasSum_sqfreeTupleJOF_term ntup).tsum_eq]

/-! ### Concrete intended-domain benchmarks -/

private lemma omega_of_vec {k n : ℕ} (f : Fin k → ℕ) (h1 : ∀ i, (f i).Prime) (h2 : ∏ i, f i = n) :
    Ω n = k :=
  (Nat.eq_cardFactors_of_mem_primeOrderedFactorizations
    (Nat.mem_primeOrderedFactorizations.mpr ⟨h1, h2⟩)).symm
theorem conditionedJOF_benchmarks_twelve_twenty_four :
    Fintype.card (MaximalMPartJOF 2 12) = 6 ∧ Fintype.card (UnlabeledMaximalAllJOF 12) = 6 ∧
      Fintype.card (SqfreeMPartJOF 2 12) = 10 ∧ Fintype.card (UnlabeledSqfreeAllJOF 12) = 8 ∧
      Fintype.card (SqfreeMPartJOF 2 24) = 14 ∧ Fintype.card (SqfreeTupleJOF ![4, 6]) = 5 := by
  have hΩ4 : Ω 4 = 2 := omega_of_vec ![2, 2] (by decide) (by decide)
  have hΩ6 : Ω 6 = 2 := omega_of_vec ![2, 3] (by decide) (by decide)
  have hΩ12 : Ω 12 = 3 := omega_of_vec ![2, 2, 3] (by decide) (by decide)
  have hΩ24 : Ω 24 = 4 := omega_of_vec ![2, 2, 2, 3] (by decide) (by decide)
  have hmult12 : Nat.multinomial (12 : ℕ).primeFactors (12 : ℕ).factorization = 3 := by
    rw [← ArithmeticFunction.nontrivialDivisor_cardFactors_eq_multinomial (by decide), hΩ12]
    exact congrArg (·.2.2.1) ArithmeticFunction.nontrivialDivisor_twelve
  have hb0 : (0 : ℕ).bell = 1 := (sum_Icc_stirlingSecond_sub_one (L := 1) le_rfl).symm
  have hb1 : (1 : ℕ).bell = 1 := (sum_Icc_stirlingSecond_sub_one (L := 2) (by decide)).symm
  have hb2 : (2 : ℕ).bell = 2 := (sum_Icc_stirlingSecond_sub_one (L := 3) (by decide)).symm
  have h12 := ArithmeticFunction.assocDivisorNeg_twelve
  have h24 := ArithmeticFunction.assocDivisorNeg_twenty_four
  simp only [Prod.mk.injEq] at h12 h24; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_maximalMPartJOF (by decide) (by decide), hmult12, hΩ12]; decide
  · rw [card_unlabeledMaximalAllJOF (by decide), hmult12, hΩ12]; change 3 * (2 : ℕ).bell = 6
    rw [hb2]
  · rw [card_sqfreeMPartJOF (by decide) (by decide), hΩ12,
      show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Finset.sum_pair (by decide),
      h12.2.1, h12.2.2.1]; decide
  · rw [card_unlabeledSqfreeAllJOF (by decide), hΩ12,
      show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), h12.1, h12.2.1, h12.2.2.1]
    change (0 : ℕ).bell * 0 + ((1 : ℕ).bell * 2 + (2 : ℕ).bell * 3) = 8; rw [hb0, hb1, hb2]
  · rw [card_sqfreeMPartJOF (by decide) (by decide), hΩ24,
      show Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), h24.2.1, h24.2.2.1, h24.2.2.2.1]; decide
  · have hcast := cast_card_sqfreeTupleJOF_eq_sum_piFinset (m := 2) (ntup := ![4, 6])
      (by decide) (by decide)
    have hbox : (fun j : Fin 2 ↦ Finset.Icc 1 (Ω ((![4, 6] : Fin 2 → ℕ) j))) =
        fun _ : Fin 2 ↦ ({1, 2} : Finset ℕ) := funext fun j ↦ by
      fin_cases j <;> [change Finset.Icc 1 (Ω 4) = _; change Finset.Icc 1 (Ω 6) = _] <;>
        [rw [hΩ4]; rw [hΩ6]] <;> decide
    rw [show (∏ j : Fin 2, (![4, 6] : Fin 2 → ℕ) j) = 24 by decide, hΩ24, hbox] at hcast
    simp only [ArithmeticFunction.nontrivialDivisor_eq_card_fixedLengthFactorizations,
      Nat.fixedLengthFactorizations_def] at hcast
    exact Int.ofNat.inj (hcast.trans (by decide))

end Papers.arxiv_2609_38567
