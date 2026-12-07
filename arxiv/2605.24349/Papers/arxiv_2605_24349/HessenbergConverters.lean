/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-Eddine Fahssi, "The limits of Schur
   multipliers in Pólya conversion problems for the $q$-permanent function", arXiv:2605.24349v2,
   https://arxiv.org/abs/2605.24349v1. Original paper copyright (c) 2026 Nour-Eddine Fahssi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_24349.Defs
public import Papers.arxiv_2605_24349.PreserverSpace
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hessenberg Converter Exponents and Lattice Thresholds

Section 4 of `arXiv:2605.24349v2` in `namespace Papers.arxiv_2605_24349`
(`thm:hessenberg_converters` items 1--3, Erratum 2 counterexamples and repairs for
`eq:H_minus_subset` and Remark 4.2, Example 4.3 for `n = 3`, Proposition 4.4 for `n ≥ 6`,
and the `n = 4` linear dependence relation):

* `card_hessenbergPerms`: for `n ≥ 1`, `#(hessenbergPerms n) = 2 ^ (n - 1)`.
* `hessenbergBaseH0`, `strictSuperdiagSubmodule`, `hessenbergPreserverSubmodule`,
  `disjoint_preserver_strictSuperdiag`, `hessenbergPreserverSubmodule_eq_sup`,
  `hessenbergBaseH0_mem_plus`, `hessenbergBaseH0_mem_minus`.
* `hessenbergIncidenceMap`, `hessenbergCompatLattice`, `hessenbergFreq`, Theorem 4.1 items 1--3.
* Erratum 2 repairs and counterexamples (`mem_hessenbergMinusExponents_unitCircle_iff`,
  `hessenbergMinus_inter_hessenbergPlus_eq`, rational and irrational reductions of
  `H_n^- ∩ H_n^+`, `hessenbergCounterMatrix` at `n = 2, θ = 2 / 7`, `hessenbergIrrCounterMatrix`
  at `θ = √2 / 4`).
* Example 4.3 (`hessenbergThreeMatrix`, `hessenbergCompatLattice_three_eq_top`,
  `mem_hessenbergPlusExponents_three_iff`, `mem_hessenbergPlus_inter_hessenbergMinus_three_iff`),
  Proposition 4.4 (`hessenberg_dim_lt_two_pow`, `hessenbergCompatLattice_ne_top`), and the
  `n = 4` permutation-matrix dependency relation.
-/

public section

namespace Papers.arxiv_2605_24349

open Finset Matrix
open scoped Matrix

/-! ### 1. Hessenberg-compatible permutations, `H_0`, and `R_n^H` -/

section PermutationsAndSubspaces

private lemma permMatrix_isLowerHessenberg_of_mem {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ hessenbergPerms n) : (σ.permMatrix ℂ).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_iff]; intro i j hij; have := (mem_hessenbergPerms_iff.mp hσ) i
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    show σ i ≠ j from fun h ↦ by have := congrArg Fin.val h; omega]

private lemma cpowMatrix_hadamard_isLowerHessenberg {n : ℕ} (z : ℂ) (H : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsLowerHessenberg) :
    (cpowMatrix z H ⊙ A).IsLowerHessenberg :=
  Matrix.isLowerHessenberg_iff.mpr fun i j hij ↦ by simp [Matrix.hadamard_apply, hA i j hij]

private lemma qPermanent_of_isLowerHessenberg {n : ℕ} (q : ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsLowerHessenberg) :
    A.qPermanent q = ∑ σ ∈ hessenbergPerms n, q ^ σ.invLength * diagProd σ A := by
  rw [Matrix.IsLowerHessenberg.qPermanent_eq_sum hA q, hessenbergPerms_def]
  exact Finset.sum_congr rfl fun σ hσ ↦ by rw [diagProd_def,
    ← Matrix.IsLowerHessenberg.invLength_eq_card_superdiag σ (Finset.mem_filter.mp hσ).2]

private lemma eq_last_of_not_lt {n : ℕ} {i : Fin (n + 1)} (hi : ¬ (i : ℕ) < n) :
    i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)

private def extendHessenbergPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : (i : ℕ) < n then Fin.castSucc (τ ⟨i, h⟩) else Fin.last n
  invFun i := if h : (i : ℕ) < n then Fin.castSucc (τ⁻¹ ⟨i, h⟩) else Fin.last n
  left_inv i := by
    by_cases h : (i : ℕ) < n <;> [simp [h]; (obtain rfl := eq_last_of_not_lt h; simp)]
  right_inv i := by
    by_cases h : (i : ℕ) < n <;> [simp [h]; (obtain rfl := eq_last_of_not_lt h; simp)]

private lemma extendHessenbergPerm_mem {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ hessenbergPerms n) :
    extendHessenbergPerm τ ∈ hessenbergPerms (n + 1) := mem_hessenbergPerms_iff.mpr fun i ↦ by
  by_cases hi : (i : ℕ) < n
  · simpa [extendHessenbergPerm, hi] using (mem_hessenbergPerms_iff.mp hτ) ⟨i, hi⟩
  · obtain rfl := eq_last_of_not_lt hi; simp [extendHessenbergPerm]

private lemma castSucc_image_lt {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hfix : σ (Fin.last n) = Fin.last n) (i : Fin n) : (σ (Fin.castSucc i) : ℕ) < n := by
  have hne : σ (Fin.castSucc i) ≠ Fin.last n := fun h ↦
    i.isLt.ne <| by simpa using congrArg Fin.val (σ.injective (h.trans hfix.symm))
  exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ (Fin.castSucc i)).isLt)
    fun hv ↦ hne (Fin.ext (by simpa using hv))

private def restrictHessenbergPerm {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hfix : σ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(σ (Fin.castSucc i) : ℕ), castSucc_image_lt hfix i⟩
  invFun j := ⟨(σ⁻¹ (Fin.castSucc j) : ℕ),
    castSucc_image_lt (Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm) j⟩
  left_inv _ := Fin.ext (by simp)
  right_inv _ := Fin.ext (by simp)

private lemma restrictHessenbergPerm_mem {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : σ ∈ hessenbergPerms (n + 1)) (hfix : σ (Fin.last n) = Fin.last n) :
    restrictHessenbergPerm hfix ∈ hessenbergPerms n := mem_hessenbergPerms_iff.mpr fun i ↦ by
  simpa [restrictHessenbergPerm] using (mem_hessenbergPerms_iff.mp hσ) (Fin.castSucc i)

private lemma extend_restrict {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hfix : σ (Fin.last n) = Fin.last n) :
    extendHessenbergPerm (restrictHessenbergPerm hfix) = σ := by
  ext i; by_cases hi : (i : ℕ) < n
  · rw [show i = Fin.castSucc ⟨i, hi⟩ from Fin.ext rfl]
    simp [extendHessenbergPerm, restrictHessenbergPerm, hi]
  · obtain rfl := eq_last_of_not_lt hi; simp [extendHessenbergPerm, hfix]

private lemma swap_last_mem_hessenbergPerms {k : ℕ} (hk : 1 ≤ k)
    {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ ∈ hessenbergPerms (k + 1)) :
    σ * Equiv.swap ⟨k - 1, by omega⟩ (Fin.last k) ∈ hessenbergPerms (k + 1) := by
  rw [mem_hessenbergPerms_iff]; intro i; simp only [Equiv.Perm.mul_apply]
  rcases eq_or_ne i ⟨k - 1, by omega⟩ with rfl | hia
  · rw [Equiv.swap_apply_left]; have := (σ (Fin.last k)).isLt; simp; omega
  rcases eq_or_ne i (Fin.last k) with rfl | hib
  · rw [Equiv.swap_apply_right]; have := (σ ⟨k - 1, by omega⟩).isLt; simp
  · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; exact (mem_hessenbergPerms_iff.mp hσ) i

/-- For `n ≥ 1`, the set `hessenbergPerms n` has cardinality `2 ^ (n - 1)` (`q-permanent.tex`,
L485). -/
theorem card_hessenbergPerms {n : ℕ} (hn : 1 ≤ n) :
    (hessenbergPerms n).card = 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show hessenbergPerms 1 = {1} from by
      ext σ; simp [mem_hessenbergPerms_iff, Subsingleton.elim σ 1]]; simp
  | succ k hk ih =>
    let a : Fin (k + 1) := ⟨k - 1, by omega⟩; let w := Equiv.swap a (Fin.last k)
    have ha_lt : (a : ℕ) < k := by dsimp [a]; omega
    have hinj {τ₁ τ₂ : Equiv.Perm (Fin k)}
        (h : extendHessenbergPerm τ₁ = extendHessenbergPerm τ₂) : τ₁ = τ₂ := by
      ext i; simpa [extendHessenbergPerm, i.isLt] using
        congrArg (fun σ : Equiv.Perm (Fin (k + 1)) ↦ (σ (Fin.castSucc i) : ℕ)) h
    have hne (τ₁ τ₂ : Equiv.Perm (Fin k)) :
        extendHessenbergPerm τ₁ ≠ extendHessenbergPerm τ₂ * w := fun h ↦
      (τ₂ ⟨a, ha_lt⟩).isLt.ne <| by
        simpa [w, extendHessenbergPerm, ha_lt] using
          congrArg (fun σ : Equiv.Perm (Fin (k + 1)) ↦ (σ (Fin.last k) : ℕ)) h.symm
    have hbij : ((Finset.univ : Finset Bool) ×ˢ hessenbergPerms k).card =
        (hessenbergPerms (k + 1)).card := by
      refine Finset.card_bij (fun p _ ↦
        if p.1 then extendHessenbergPerm p.2 * w else extendHessenbergPerm p.2) ?_ ?_ ?_
      · rintro ⟨_ | _, τ⟩ hp
        · exact extendHessenbergPerm_mem (Finset.mem_product.mp hp).2
        · exact swap_last_mem_hessenbergPerms hk (extendHessenbergPerm_mem
            (Finset.mem_product.mp hp).2)
      · rintro ⟨_ | _, τ₁⟩ _ ⟨_ | _, τ₂⟩ _ h <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        exacts [Prod.ext rfl (hinj h), absurd h (hne τ₁ τ₂),
          absurd h.symm (hne τ₂ τ₁), Prod.ext rfl (hinj (mul_right_cancel h))]
      · intro σ hσ; by_cases hfix : σ (Fin.last k) = Fin.last k
        · exact ⟨(false, restrictHessenbergPerm hfix), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            restrictHessenbergPerm_mem hσ hfix⟩, extend_restrict hfix⟩
        · let j := σ⁻¹ (Fin.last k); have hjb : σ j = Fin.last k := by simp [j]
          have hjle : k ≤ (j : ℕ) + 1 := by
            simpa [hjb, Fin.val_last] using (mem_hessenbergPerms_iff.mp hσ) j
          have hjne : (j : ℕ) ≠ k := fun hv ↦
            hfix ((Fin.ext (by simp [hv]) : j = Fin.last k) ▸ hjb)
          have hσa : σ a = Fin.last k := (Fin.ext (by have := j.isLt; dsimp [a]; omega) :
            j = a) ▸ hjb
          have hfix' : (σ * w) (Fin.last k) = Fin.last k := by simp [w, hσa]
          exact ⟨(true, restrictHessenbergPerm hfix'), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            restrictHessenbergPerm_mem (swap_last_mem_hessenbergPerms hk hσ) hfix'⟩,
            by simp [extend_restrict hfix', mul_assoc, w]⟩
    rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, ih, Nat.add_sub_cancel,
      show 2 * 2 ^ (k - 1) = 2 ^ ((k - 1) + 1) by ring, Nat.sub_add_cancel hk]

/-- The base Hessenberg exponent matrix `[H_0]_{ij} = δ_{j, i + 1}` (`q-permanent.tex`, L512). -/
def hessenbergBaseH0 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

theorem hessenbergBaseH0_def (n : ℕ) : hessenbergBaseH0 n =
    Matrix.of fun (i j : Fin n) ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

@[simp] theorem hessenbergBaseH0_apply (n : ℕ) (i j : Fin n) :
    hessenbergBaseH0 n i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

/-- For every `σ ∈ hessenbergPerms n`, `σTrace σ (hessenbergBaseH0 n)` equals `σ.invLength`. -/
theorem σTrace_hessenbergBaseH0 {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ hessenbergPerms n) :
    σTrace σ (hessenbergBaseH0 n) = (σ.invLength : ℝ) := by
  rw [σTrace_def, Matrix.IsLowerHessenberg.invLength_eq_card_superdiag σ
    (mem_hessenbergPerms_iff.mp hσ)]; simp [hessenbergBaseH0_apply, Finset.sum_boole]

private lemma diagProd_cpowMatrix_hessenbergBaseH0 {n : ℕ} (z : ℂ)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ hessenbergPerms n) :
    diagProd σ (cpowMatrix z (hessenbergBaseH0 n)) = z ^ σ.invLength := by
  rw [diagProd_def, Matrix.IsLowerHessenberg.invLength_eq_card_superdiag σ
    (mem_hessenbergPerms_iff.mp hσ), show (∏ i : Fin n, cpowMatrix z (hessenbergBaseH0 n) i (σ i))
    = ∏ i : Fin n, if (σ i : ℕ) = (i : ℕ) + 1 then z else 1 from Finset.prod_congr rfl fun i _ ↦
      by simp only [cpowMatrix_apply, hessenbergBaseH0_apply]; split_ifs <;> simp,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- `hessenbergBaseH0 n` lies in `hessenbergPlusExponents n q` for every `q : ℂ`. -/
theorem hessenbergBaseH0_mem_plus (n : ℕ) (q : ℂ) :
    hessenbergBaseH0 n ∈ hessenbergPlusExponents n q := by
  rw [mem_hessenbergPlusExponents_iff]; intro A hA
  rw [qPermanent_of_isLowerHessenberg q hA, ← Matrix.qPermanent_one_eq_permanent,
    qPermanent_of_isLowerHessenberg 1 (cpowMatrix_hadamard_isLowerHessenberg q _ hA)]
  exact Finset.sum_congr rfl fun σ hσ ↦ by
    rw [one_pow, one_mul, diagProd_hadamard, diagProd_cpowMatrix_hessenbergBaseH0 q hσ]

/-- `hessenbergBaseH0 n` lies in `hessenbergMinusExponents n q` for every `q : ℂ`. -/
theorem hessenbergBaseH0_mem_minus (n : ℕ) (q : ℂ) :
    hessenbergBaseH0 n ∈ hessenbergMinusExponents n q := by
  rw [mem_hessenbergMinusExponents_iff]; intro A hA
  rw [qPermanent_of_isLowerHessenberg q hA, ← Matrix.qPermanent_neg_one_eq_det,
    qPermanent_of_isLowerHessenberg (-1) (cpowMatrix_hadamard_isLowerHessenberg (-q) _ hA)]
  exact Finset.sum_congr rfl fun σ hσ ↦ by rw [diagProd_hadamard,
    diagProd_cpowMatrix_hessenbergBaseH0 (-q) hσ, ← mul_assoc, ← mul_pow,
    show (-1 : ℂ) * (-q) = q by ring]

/-- Subspace of `n × n` real matrices vanishing on `j ≤ i + 1` (`q-permanent.tex`, L518). -/
def strictSuperdiagSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {S | ∀ i j : Fin n, (j : ℕ) ≤ (i : ℕ) + 1 → S i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' c A hA i j hij := by simp [hA i j hij]

theorem strictSuperdiagSubmodule_def (n : ℕ) :
    (strictSuperdiagSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {S | ∀ i j : Fin n, (j : ℕ) ≤ (i : ℕ) + 1 → S i j = 0} := by rfl

@[simp] theorem mem_strictSuperdiagSubmodule_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    S ∈ strictSuperdiagSubmodule n ↔ ∀ i j : Fin n, (j : ℕ) ≤ (i : ℕ) + 1 → S i j = 0 := Iff.rfl

private def strictSuperdiagIndexSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ (p.1 : ℕ) + 1 < (p.2 : ℕ)

private lemma single_mem_strictSuperdiagSubmodule {n : ℕ} {i j : Fin n}
    (hij : (i : ℕ) + 1 < (j : ℕ)) :
    Matrix.single i j (1 : ℝ) ∈ strictSuperdiagSubmodule n := fun a b hab ↦ by
  simp [show ¬ (i = a ∧ j = b) from fun ⟨h1, h2⟩ ↦ by subst h1 h2; omega]

private lemma eq_sum_strictSuperdiagIndexSet {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ strictSuperdiagSubmodule n) :
    S = ∑ p ∈ strictSuperdiagIndexSet n, S p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
  ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hab : (a : ℕ) + 1 < (b : ℕ)
  · symm; refine (Finset.sum_eq_single_of_mem ((a, b) : Fin n × Fin n)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩) fun q _ hq ↦ ?_).trans (by simp)
    simp [show ¬ (q.1 = a ∧ q.2 = b) from fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)]
  · rw [(mem_strictSuperdiagSubmodule_iff.mp hS) a b (by omega), eq_comm]
    exact Finset.sum_eq_zero fun q hq ↦ by simp [show ¬ (q.1 = a ∧ q.2 = b) by
      rintro ⟨rfl, rfl⟩; exact hab (Finset.mem_filter.mp hq).2]

/-- `strictSuperdiagSubmodule n` equals `span {E_{ij} : j > i + 1}` (`q-permanent.tex`, L518). -/
theorem strictSuperdiagSubmodule_eq_span (n : ℕ) : strictSuperdiagSubmodule n =
    Submodule.span ℝ {M : Matrix (Fin n) (Fin n) ℝ |
      ∃ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) ∧ M = Matrix.single i j (1 : ℝ)} := by
  refine le_antisymm (fun S hS ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [eq_sum_strictSuperdiagIndexSet hS]; exact Submodule.sum_mem _ fun p hp ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩)
  · rintro M ⟨i, j, hij, rfl⟩; exact single_mem_strictSuperdiagSubmodule hij

/-- Dimension of `strictSuperdiagSubmodule n` over `ℝ` is `(n - 1).choose 2`. -/
theorem finrank_strictSuperdiagSubmodule (n : ℕ) :
    Module.finrank ℝ (strictSuperdiagSubmodule n) = (n - 1).choose 2 := by
  let v : strictSuperdiagIndexSet n → strictSuperdiagSubmodule n := fun p ↦
    ⟨Matrix.single p.1.1 p.1.2 (1 : ℝ),
      single_mem_strictSuperdiagSubmodule (Finset.mem_filter.mp p.2).2⟩
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun g hg p ↦ by
    have hep := congrArg (fun x : strictSuperdiagSubmodule n ↦
      (x : Matrix (Fin n) (Fin n) ℝ) p.1.1 p.1.2) hg
    simp only [ZeroMemClass.coe_zero, Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, v, Matrix.zero_apply] at hep
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _) fun q _ hqp ↦ by
      simp [show ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) from
        fun ⟨h1, h2⟩ ↦ hqp (Subtype.ext (Prod.ext h1 h2))]] at hep
    simpa [Matrix.single_apply] using hep
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun ⟨S, hS⟩ _ ↦ by
    rw [show (⟨S, hS⟩ : strictSuperdiagSubmodule n) =
        ∑ p : strictSuperdiagIndexSet n, S p.1.1 p.1.2 • v p from SetLike.coe_eq_coe.mp <| by
      simpa [v] using (eq_sum_strictSuperdiagIndexSet hS).trans (Finset.sum_coe_sort _ _).symm]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_coe]
  rcases Nat.eq_zero_or_pos n with rfl | _; · simp [strictSuperdiagIndexSet]
  have hcard : (strictSuperdiagIndexSet n).card =
      Fintype.card {q : Fin (n - 1) × Fin (n - 1) // q.1 < q.2} := by
    rw [← Fintype.card_coe]; refine Fintype.card_congr
      { toFun := fun p ↦ ⟨(⟨p.1.1, by have := (Finset.mem_filter.mp p.2).2; omega⟩,
          ⟨p.1.2 - 1, by have := (Finset.mem_filter.mp p.2).2; have := p.1.2.isLt; omega⟩),
          Fin.lt_def.mpr (by have := (Finset.mem_filter.mp p.2).2; simp; omega)⟩
        invFun := fun q ↦ ⟨(⟨q.1.1, by omega⟩, ⟨q.1.2 + 1, by omega⟩),
          by simp [strictSuperdiagIndexSet, Nat.succ_lt_succ q.2]⟩
        left_inv := fun p ↦ by ext <;> simp; have := (Finset.mem_filter.mp p.2).2; omega
        right_inv := fun q ↦ by ext <;> simp }
  rw [hcard, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The Hessenberg preserver exponent subspace $\mathcal{R}_n^H$ of matrices whose $\sigma$-trace
vanishes for all $\sigma \in \mathfrak{S}_n^*$. -/
def hessenbergPreserverSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {H | ∀ σ ∈ hessenbergPerms n, σTrace σ H = 0}
  zero_mem' _ _ := by simp
  add_mem' hA hB σ hσ := by simp [hA σ hσ, hB σ hσ]
  smul_mem' c H hH σ hσ := by simp [hH σ hσ]

theorem hessenbergPreserverSubmodule_def (n : ℕ) :
    (hessenbergPreserverSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {H | ∀ σ ∈ hessenbergPerms n, σTrace σ H = 0} := by rfl

@[simp] theorem mem_hessenbergPreserverSubmodule_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} :
    H ∈ hessenbergPreserverSubmodule n ↔ ∀ σ ∈ hessenbergPerms n, σTrace σ H = 0 := Iff.rfl

/-- `preserverSubmodule n` and `strictSuperdiagSubmodule n` have trivial intersection. -/
theorem preserverSubmodule_inf_strictSuperdiagSubmodule (n : ℕ) :
    preserverSubmodule n ⊓ strictSuperdiagSubmodule n = ⊥ := by
  rw [eq_bot_iff]; rintro R ⟨hRp, hRs⟩; rw [Submodule.mem_bot]
  have hM := (mem_preserverSubmodule_iff_monge_trace.mp hRp).1
  ext i j; rw [Matrix.zero_apply]; by_cases hij : (j : ℕ) ≤ (i : ℕ) + 1
  · exact (mem_strictSuperdiagSubmodule_iff.mp hRs) i j hij
  · linarith [hM i j j i, (mem_strictSuperdiagSubmodule_iff.mp hRs) j i (by omega),
      (mem_strictSuperdiagSubmodule_iff.mp hRs) i i (by omega),
      (mem_strictSuperdiagSubmodule_iff.mp hRs) j j (by omega)]

/-- Direct-sum disjointness of `preserverSubmodule n` and `strictSuperdiagSubmodule n`
(`q-permanent.tex`, L517). -/
theorem disjoint_preserver_strictSuperdiag (n : ℕ) :
    Disjoint (preserverSubmodule n) (strictSuperdiagSubmodule n) :=
  disjoint_iff.mpr (preserverSubmodule_inf_strictSuperdiagSubmodule n)

private def staircaseShift {n : ℕ} (j : ℕ) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | d + 1 => if h : j + d + 1 < n then
      staircaseShift j d * Equiv.swap ⟨j + d, by omega⟩ ⟨j + d + 1, h⟩ else 1

private lemma staircaseShift_succ {n j d : ℕ} (h : j + d + 1 < n) :
    staircaseShift j (d + 1) =
      staircaseShift j d * Equiv.swap ⟨j + d, by omega⟩ ⟨j + d + 1, h⟩ := by
  rw [staircaseShift, dite_eq_left_of_eq_true (eq_true h)]

private lemma staircaseShift_apply {n : ℕ} (j d : ℕ) (hjn : j + d < n) (x : Fin n) :
    staircaseShift j d x = if (x : ℕ) = j + d then ⟨j, by omega⟩
      else if h : j ≤ (x : ℕ) ∧ (x : ℕ) < j + d then ⟨x.1 + 1, by omega⟩ else x := by
  induction d generalizing x with
  | zero => simp only [staircaseShift, Equiv.Perm.coe_one, id_eq, Nat.add_zero]
            split_ifs with hx <;> [exact Fin.ext hx; omega; rfl]
  | succ d ih =>
    have ⟨hlt, hjn'⟩ : j + d + 1 < n ∧ j + d < n := by omega
    rw [staircaseShift_succ hlt, Equiv.Perm.mul_apply]
    by_cases hxa : (x : ℕ) = j + (d + 1)
    · rw [(Fin.ext (by omega) : x = ⟨j + d + 1, hlt⟩), Equiv.swap_apply_right, ih hjn']
      simp [Nat.add_assoc]
    · by_cases hxb : (x : ℕ) = j + d
      · rw [(Fin.ext hxb : x = ⟨j + d, hjn'⟩), Equiv.swap_apply_left, ih hjn']
        dsimp only; split_ifs <;> first | exact Fin.ext (by simp; omega) | omega
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxb (congrArg Fin.val h))
          (fun h ↦ hxa (by have := congrArg Fin.val h; omega)), ih hjn']
        split_ifs <;> first | rfl | omega

private lemma staircaseShift_mem_hessenbergPerms {n : ℕ} (j d : ℕ) (hjn : j + d < n) :
    staircaseShift j d ∈ hessenbergPerms n := by
  rw [mem_hessenbergPerms_iff]; intro x
  rw [staircaseShift_apply j d hjn]; split_ifs <;> simp; omega

private lemma σTrace_mul_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (D : Matrix (Fin n) (Fin n) ℝ) : σTrace (σ * Equiv.swap a b) D - σTrace σ D =
      D a (σ b) + D b (σ a) - (D a (σ a) + D b (σ b)) := by
  simp only [σTrace_def, ← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩), Finset.sum_eq_zero (fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      simp [Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]), add_zero]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

private noncomputable def staircasePot {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if h : i + 1 < n then
      staircasePot H i + H ⟨i + 1, h⟩ ⟨i + 1, h⟩ - H ⟨i, by omega⟩ ⟨i + 1, h⟩ else 0

/-- Decomposition $\mathcal{R}_n^H = \mathcal{R}_n \oplus \mathrm{span}\{E_{ij} : j > i + 1\}$
(`q-permanent.tex`, L514--518). -/
theorem hessenbergPreserverSubmodule_eq_sup (n : ℕ) :
    hessenbergPreserverSubmodule n = preserverSubmodule n ⊔ strictSuperdiagSubmodule n := by
  refine le_antisymm (fun H hH ↦ ?_) (sup_le_iff.mpr
    ⟨fun R hR σ _ ↦ (mem_preserverSubmodule_iff.mp hR) σ, fun S hS σ hσ ↦ by
      rw [σTrace_def]; exact Finset.sum_eq_zero fun i _ ↦
        (mem_strictSuperdiagSubmodule_iff.mp hS) i (σ i) ((mem_hessenbergPerms_iff.mp hσ) i)⟩)
  let u : Fin n → ℝ := fun i ↦ staircasePot H i.1; let v : Fin n → ℝ := fun j ↦ H j j - u j
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ u i + v j; let D := H - R
  have hR : R ∈ preserverSubmodule n := mem_preserverSubmodule_iff_exists_add.mpr
    ⟨u, v, fun _ _ ↦ rfl, by
      rw [← Finset.sum_add_distrib, show ∑ i : Fin n, (u i + v i) = σTrace 1 H from by
        rw [σTrace_def]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [v]; ring]
      exact (mem_hessenbergPreserverSubmodule_iff.mp hH) 1
        (mem_hessenbergPerms_iff.mpr fun _ ↦ Nat.le_succ _)⟩
  have hD_mem : D ∈ hessenbergPreserverSubmodule n :=
    Submodule.sub_mem _ hH fun σ _ ↦ (mem_preserverSubmodule_iff.mp hR) σ
  have hD_diag (i : Fin n) : D i i = 0 := by simp [D, R, v]
  have hD_sup (i j : Fin n) (hij : (j : ℕ) = (i : ℕ) + 1) : D i j = 0 := by
    have hi1 : (i : ℕ) + 1 < n := by omega
    obtain rfl : j = ⟨(i : ℕ) + 1, hi1⟩ := Fin.ext hij
    simp only [D, R, Matrix.sub_apply, Matrix.of_apply, v, u, staircasePot,
      dite_eq_left_of_eq_true (eq_true hi1)]; ring
  have hD_sub : ∀ d j : ℕ, ∀ hjn : j + d < n, D ⟨j + d, hjn⟩ ⟨j, by omega⟩ = 0 := by
    intro d; induction d with
    | zero => intro j hj; exact hD_diag ⟨j, hj⟩
    | succ d ih =>
      intro j hjd1; have hjd : j + d < n := by omega
      let a : Fin n := ⟨j + d, hjd⟩; let b : Fin n := ⟨j + d + 1, hjd1⟩
      have hstep := σTrace_mul_swap (staircaseShift j d) a b
        (fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega) D
      have hσa : staircaseShift j d a = ⟨j, by omega⟩ := by
        rw [staircaseShift_apply j d hjd]; simp [a]
      have hσb : staircaseShift j d b = b := by
        rw [staircaseShift_apply j d hjd]; dsimp [b]; split_ifs <;> first | rfl | omega
      have hmem := mem_hessenbergPreserverSubmodule_iff.mp hD_mem
      rw [← staircaseShift_succ hjd1, hmem _ (staircaseShift_mem_hessenbergPerms j (d + 1) hjd1),
        hmem _ (staircaseShift_mem_hessenbergPerms j d hjd), sub_zero, hσa, hσb, ih j hjd,
        hD_sup a b (by dsimp [a, b]), hD_diag b] at hstep
      rw [(Fin.ext (Nat.add_assoc j d 1).symm : (⟨j + (d + 1), hjd1⟩ : Fin n) = b)]
      dsimp [b] at hstep; linarith
  have hD : D ∈ strictSuperdiagSubmodule n := fun i j hij ↦ by
    rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | heq | hgt
    · convert hD_sub (i.1 - j.1) j.1 (by omega) using 2; ext; simp; omega
    · obtain rfl : i = j := Fin.ext heq.symm; exact hD_diag i
    · exact hD_sup i j (by omega)
  rw [← sub_add_cancel H R]; exact Submodule.add_mem _ (Submodule.mem_sup_right hD)
    (Submodule.mem_sup_left hR)

/-- Dimension of `hessenbergPreserverSubmodule n` over `ℝ` is `(2 * n - 2) + (n - 1).choose 2`. -/
theorem finrank_hessenbergPreserverSubmodule (n : ℕ) :
    Module.finrank ℝ (hessenbergPreserverSubmodule n) = (2 * n - 2) + (n - 1).choose 2 := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (preserverSubmodule n) (strictSuperdiagSubmodule n)
  rwa [← hessenbergPreserverSubmodule_eq_sup, preserverSubmodule_inf_strictSuperdiagSubmodule,
    finrank_bot, add_zero, finrank_preserverSubmodule, finrank_strictSuperdiagSubmodule] at hdim

end PermutationsAndSubspaces

/-! ### 2. Hessenberg incidence map, compatibility lattice, and Theorem 4.1 -/

section TheoremFourOne

private lemma eq_of_sum_hessenberg_diagProd_eq {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n) → ℂ)
    (h : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerHessenberg →
      (∑ σ ∈ hessenbergPerms n, c₁ σ * diagProd σ A) =
        ∑ σ ∈ hessenbergPerms n, c₂ σ * diagProd σ A) :
    ∀ σ ∈ hessenbergPerms n, c₁ σ = c₂ σ := fun σ hσ ↦ by
  simpa [diagProd_permMatrix, hσ] using
    h (σ.permMatrix ℂ) (permMatrix_isLowerHessenberg_of_mem hσ)

private lemma cpow_split_invLength {z : ℂ} (hz : z ≠ 0) (k : ℕ) (r : ℝ) :
    z ^ (r : ℂ) = z ^ k * z ^ ((r - (k : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.cpow_natCast z k, ← Complex.cpow_add _ _ hz, ← Complex.ofReal_natCast,
    ← Complex.ofReal_add, add_sub_cancel]

private lemma hessenberg_cpow_coeff_iff {n : ℕ} {q z r : ℂ} (hz : z ≠ 0) (hr : r ≠ 0)
    (hq_eq : ∀ σ ∈ hessenbergPerms n, q ^ σ.invLength = r ^ σ.invLength * z ^ σ.invLength)
    {H : Matrix (Fin n) (Fin n) ℝ} :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerHessenberg →
      A.qPermanent q = (cpowMatrix z H ⊙ A).qPermanent r) ↔
      ∀ σ ∈ hessenbergPerms n, z ^ ((σTrace σ H - (σ.invLength : ℝ) : ℝ) : ℂ) = 1 := by
  refine ⟨fun hH σ hσ ↦ ?_, fun hH A hA ↦ ?_⟩
  · have hcoeff := eq_of_sum_hessenberg_diagProd_eq (fun τ ↦ q ^ τ.invLength)
      (fun τ ↦ r ^ τ.invLength * z ^ ((σTrace τ H : ℝ) : ℂ)) (fun A hA ↦ by
        simpa [qPermanent_of_isLowerHessenberg q hA, qPermanent_of_isLowerHessenberg r
          (cpowMatrix_hadamard_isLowerHessenberg z H hA), mul_assoc, diagProd_hadamard,
          diagProd_cpowMatrix hz] using hH A hA) σ hσ
    have hsplit := cpow_split_invLength hz σ.invLength (σTrace σ H)
    rw [hq_eq σ hσ] at hcoeff
    rw [← mul_left_cancel₀ (pow_ne_zero σ.invLength hr) hcoeff] at hsplit
    exact mul_left_cancel₀ (pow_ne_zero σ.invLength hz) (by simpa using hsplit.symm)
  · rw [qPermanent_of_isLowerHessenberg q hA,
      qPermanent_of_isLowerHessenberg r (cpowMatrix_hadamard_isLowerHessenberg z H hA)]
    exact Finset.sum_congr rfl fun σ hσ ↦ by rw [diagProd_hadamard, diagProd_cpowMatrix hz,
      ← mul_assoc, cpow_split_invLength hz σ.invLength (σTrace σ H), hH σ hσ, mul_one, hq_eq σ hσ]

/-- Coefficient-wise characterization of `hessenbergPlusExponents n q` for `q ≠ 0`. -/
theorem mem_hessenbergPlusExponents_iff_cpow {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {H : Matrix (Fin n) (Fin n) ℝ} : H ∈ hessenbergPlusExponents n q ↔
      ∀ σ ∈ hessenbergPerms n, q ^ ((σTrace σ H - (σ.invLength : ℝ) : ℝ) : ℂ) = 1 := by
  rw [mem_hessenbergPlusExponents_iff]; simpa only [← Matrix.qPermanent_one_eq_permanent] using
    hessenberg_cpow_coeff_iff hq one_ne_zero (fun σ _ ↦ by simp) (H := H)

/-- Coefficient-wise characterization of `hessenbergMinusExponents n q` for `q ≠ 0`. -/
theorem mem_hessenbergMinusExponents_iff_cpow {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {H : Matrix (Fin n) (Fin n) ℝ} : H ∈ hessenbergMinusExponents n q ↔
      ∀ σ ∈ hessenbergPerms n, (-q) ^ ((σTrace σ H - (σ.invLength : ℝ) : ℝ) : ℂ) = 1 := by
  rw [mem_hessenbergMinusExponents_iff]; simpa only [← Matrix.qPermanent_neg_one_eq_det] using
    hessenberg_cpow_coeff_iff (neg_ne_zero.mpr hq) (by norm_num : (-1 : ℂ) ≠ 0)
      (fun σ _ ↦ by rw [← mul_pow, show (-1 : ℂ) * (-q) = q by ring]) (H := H)

private lemma rpow_eq_one_iff_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) (x : ℝ) :
    a ^ x = 1 ↔ x = 0 := ⟨fun hx ↦ by
  have h := congrArg Real.log hx; rw [Real.log_rpow ha0, Real.log_one] at h
  exact (mul_eq_zero.mp h).resolve_right fun hl ↦ ha1 ((Real.exp_log ha0).symm.trans
    (by rw [hl, Real.exp_zero])), fun hx ↦ by subst hx; simp⟩

private lemma principal_coset_iff_cpow {n : ℕ} {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≠ 1)
    {M : Matrix (Fin n) (Fin n) ℝ} :
    (∀ σ ∈ hessenbergPerms n, z ^ ((σTrace σ M - (σ.invLength : ℝ) : ℝ) : ℂ) = 1) ↔
      M ∈ {hessenbergBaseH0 n + H | H ∈ hessenbergPreserverSubmodule n} := by
  rw [Set.mem_ofPred_eq]; refine ⟨fun hM ↦ ⟨M - hessenbergBaseH0 n, fun σ hσ ↦ ?_, by abel⟩,
    fun ⟨H, hH, hEq⟩ σ hσ ↦ ?_⟩
  · rw [σTrace_sub, σTrace_hessenbergBaseH0 hσ]
    exact (rpow_eq_one_iff_zero (norm_pos_iff.mpr hz) hz1 _).mp
      (by have h1 := congrArg norm (hM σ hσ); rwa [Complex.norm_cpow_real, norm_one] at h1)
  · rw [← hEq, σTrace_add, σTrace_hessenbergBaseH0 hσ,
      (mem_hessenbergPreserverSubmodule_iff.mp hH) σ hσ]; simp

/-- Theorem 4.1 (1a): when `q ≠ 0` and `‖q‖ ≠ 1`, `hessenbergPlusExponents n q` equals
`H_0 + R_n^H`. -/
theorem hessenbergPlusExponents_eq_of_norm_ne_one {n : ℕ} {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1) :
    hessenbergPlusExponents n q =
      {hessenbergBaseH0 n + H | H ∈ hessenbergPreserverSubmodule n} := by
  ext M; rw [mem_hessenbergPlusExponents_iff_cpow hq, principal_coset_iff_cpow hq hq1]

/-- Theorem 4.1 (1b): when `q ≠ 0` and `‖q‖ ≠ 1`, `hessenbergMinusExponents n q` equals
`H_0 + R_n^H`. -/
theorem hessenbergMinusExponents_eq_of_norm_ne_one {n : ℕ} {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1) :
    hessenbergMinusExponents n q =
      {hessenbergBaseH0 n + H | H ∈ hessenbergPreserverSubmodule n} := by
  ext M; rw [mem_hessenbergMinusExponents_iff_cpow hq]
  exact principal_coset_iff_cpow (neg_ne_zero.mpr hq) (by simpa [norm_neg] using hq1)

/-- Theorem 4.1 (1): when `q ≠ 0` and `‖q‖ ≠ 1`, `hessenbergPlusExponents n q`,
`hessenbergMinusExponents n q`, and `H_0 + R_n^H` all coincide. -/
theorem hessenbergPlusExponents_eq_hessenbergMinusExponents_of_norm_ne_one {n : ℕ} {q : ℂ}
    (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1) :
    hessenbergPlusExponents n q = hessenbergMinusExponents n q ∧
      hessenbergPlusExponents n q =
        {hessenbergBaseH0 n + H | H ∈ hessenbergPreserverSubmodule n} :=
  ⟨(hessenbergPlusExponents_eq_of_norm_ne_one hq hq1).trans
    (hessenbergMinusExponents_eq_of_norm_ne_one hq hq1).symm,
    hessenbergPlusExponents_eq_of_norm_ne_one hq hq1⟩

/-- The Hessenberg incidence linear map `H ↦ (σ ↦ σTrace σ H)` from `Matrix (Fin n) (Fin n) ℝ`
to `hessenbergPerms n → ℝ` (`q-permanent.tex`, L651). -/
def hessenbergIncidenceMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (hessenbergPerms n → ℝ) where
  toFun H σ := σTrace (σ : Equiv.Perm (Fin n)) H
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem hessenbergIncidenceMap_def (n : ℕ) : hessenbergIncidenceMap n =
    { toFun := fun H σ ↦ σTrace (σ : Equiv.Perm (Fin n)) H
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp } := by rfl

@[simp] theorem hessenbergIncidenceMap_apply (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ)
    (σ : hessenbergPerms n) :
    hessenbergIncidenceMap n H σ = σTrace (σ : Equiv.Perm (Fin n)) H := by rfl

theorem ker_hessenbergIncidenceMap (n : ℕ) :
    LinearMap.ker (hessenbergIncidenceMap n) = hessenbergPreserverSubmodule n := by
  ext H; simp [LinearMap.mem_ker, funext_iff, mem_hessenbergPreserverSubmodule_iff]

/-- The Hessenberg compatibility lattice $\mathcal{K}_H \le \mathbb{Z}^{\mathfrak{S}_n^*}$
of integer vectors in the range of `hessenbergIncidenceMap n` (`q-permanent.tex`, L542, L613). -/
def hessenbergCompatLattice (n : ℕ) : AddSubgroup (hessenbergPerms n → ℤ) where
  carrier := {k | (fun σ ↦ (k σ : ℝ)) ∈ LinearMap.range (hessenbergIncidenceMap n)}
  zero_mem' := ⟨0, by ext; simp⟩
  add_mem' := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨A + B, by ext σ; simp [← congrFun hA σ, ← congrFun hB σ]⟩
  neg_mem' := fun ⟨A, hA⟩ ↦ ⟨-A, by ext σ; simp [← congrFun hA σ]⟩

theorem hessenbergCompatLattice_def (n : ℕ) :
    (hessenbergCompatLattice n : Set (hessenbergPerms n → ℤ)) =
      {k | (fun σ ↦ (k σ : ℝ)) ∈ LinearMap.range (hessenbergIncidenceMap n)} := by rfl

@[simp] theorem mem_hessenbergCompatLattice_iff {n : ℕ} {k : hessenbergPerms n → ℤ} :
    k ∈ hessenbergCompatLattice n ↔
      (fun σ ↦ (k σ : ℝ)) ∈ LinearMap.range (hessenbergIncidenceMap n) := Iff.rfl

/-- Principal-branch angular frequency `θ` on `(0, 1/2)` and `θ - 1` on `(1/2, 1)` for
`Complex.exp (2 * Real.pi * Complex.I * θ)`. -/
noncomputable def hessenbergFreq (θ : ℝ) : ℝ := if θ < 1 / 2 then θ else θ - 1

theorem hessenbergFreq_def : hessenbergFreq = fun θ : ℝ ↦ if θ < 1 / 2 then θ else θ - 1 := by rfl

@[simp] theorem hessenbergFreq_apply (θ : ℝ) :
    hessenbergFreq θ = if θ < 1 / 2 then θ else θ - 1 := by rfl

private lemma two_pi_I_mul (r : ℝ) :
    (2 : ℂ) * Real.pi * Complex.I * r = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

private lemma arg_div_two_pi_ne_zero {z : ℂ} (hz1 : ‖z‖ = 1) (hz : z ≠ 1) :
    z.arg / (2 * Real.pi) ≠ 0 := fun h ↦ hz <| by
  have harg : z.arg = 0 := (div_eq_zero_iff.mp h).resolve_right (by positivity)
  simpa [hz1, harg] using (Complex.norm_mul_exp_arg_mul_I z).symm

private lemma cpow_ofReal_eq_one_iff_of_norm_eq_one {z : ℂ} (hz1 : ‖z‖ = 1) (hz : z ≠ 1)
    (r : ℝ) : z ^ (r : ℂ) = 1 ↔ ∃ k : ℤ, r = (k : ℝ) / (z.arg / (2 * Real.pi)) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; norm_num at hz1
  have hθ := arg_div_two_pi_ne_zero hz1 hz; have harg_ne : z.arg ≠ 0 := fun h ↦ hθ (by simp [h])
  rw [Complex.cpow_def_of_ne_zero hz0, show Complex.log z = (z.arg : ℂ) * Complex.I by
    simp [Complex.log, hz1, Real.log_one], Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have hR := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero
      (by push_cast; rw [mul_right_comm _ (r : ℂ), hk]; ring :
        ((z.arg * r : ℝ) : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
    field_simp [hθ, harg_ne]; linarith
  · subst hk; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr harg_ne]

private lemma arg_div_two_pi_exp_of_mem_Ioc {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    (Complex.exp (2 * Real.pi * Complex.I * θ)).arg / (2 * Real.pi) = θ := by
  have harg : (Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)).arg = 2 * Real.pi * θ := by
    simpa [Complex.log_im, Complex.mul_im] using congrArg Complex.im (Complex.log_exp
      (x := (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) (by simp [Complex.mul_im]; nlinarith
        [hθ.1, Real.pi_pos]) (by simp [Complex.mul_im]; nlinarith [hθ.2, Real.pi_pos]))
  rw [two_pi_I_mul, harg]; field_simp [Real.pi_ne_zero]

private lemma exp_two_pi_I_norm_eq_one (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * θ)‖ = 1 := by
  rw [two_pi_I_mul]; exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)

private lemma exp_two_pi_I_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.exp (2 * Real.pi * Complex.I * θ) ≠ 1 := fun h ↦ by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hreal := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero
    (by rw [← two_pi_I_mul, hk]; push_cast; ring : ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I =
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
  have hθk : θ = (k : ℝ) := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  have : (0 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast hθk ▸ hθ.1, by exact_mod_cast hθk ▸ hθ.2⟩
  omega

private lemma arg_div_two_pi_exp_eq_freq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hθhalf : θ ≠ 1 / 2) :
    (Complex.exp (2 * Real.pi * Complex.I * θ)).arg / (2 * Real.pi) = hessenbergFreq θ := by
  rw [hessenbergFreq_apply]; split_ifs with hlt
  · exact arg_div_two_pi_exp_of_mem_Ioc ⟨by linarith [hθ.1], hlt.le⟩
  · have hlt' : 1 / 2 < θ := lt_of_le_of_ne (le_of_not_gt hlt) hθhalf.symm
    rw [show Complex.exp (2 * Real.pi * Complex.I * θ) =
        Complex.exp (2 * Real.pi * Complex.I * ((θ - 1 : ℝ) : ℂ)) by
      rw [← div_one (Complex.exp _), ← Complex.exp_two_pi_mul_I, ← Complex.exp_sub]
      congr 1; push_cast; ring]
    exact arg_div_two_pi_exp_of_mem_Ioc ⟨by linarith, by linarith [hθ.2]⟩

private lemma arg_div_two_pi_neg_exp_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (-Complex.exp (2 * Real.pi * Complex.I * θ)).arg / (2 * Real.pi) = θ - 1 / 2 := by
  rw [show -Complex.exp (2 * Real.pi * Complex.I * θ) =
      Complex.exp (2 * Real.pi * Complex.I * ((θ - 1 / 2 : ℝ) : ℂ)) by
    rw [show (2 * Real.pi * Complex.I * (θ : ℂ)) = 2 * Real.pi * Complex.I *
      ((θ - 1 / 2 : ℝ) : ℂ) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring]
  exact arg_div_two_pi_exp_of_mem_Ioc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private lemma neg_exp_two_pi_I_ne_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hθhalf : θ ≠ 1 / 2) : -Complex.exp (2 * Real.pi * Complex.I * θ) ≠ 1 := fun h ↦ by
  have harg := arg_div_two_pi_neg_exp_eq hθ; rw [h, Complex.arg_one, zero_div] at harg
  exact hθhalf (by linarith)

private lemma mem_hessenbergPlusExponents_iff_of_norm_eq_one {n : ℕ} {q : ℂ}
    (hq1 : ‖q‖ = 1) (hq : q ≠ 1) {H : Matrix (Fin n) (Fin n) ℝ} :
    H ∈ hessenbergPlusExponents n q ↔
      ∃ k ∈ hessenbergCompatLattice n, ∀ σ : hessenbergPerms n,
        σTrace (σ : Equiv.Perm (Fin n)) H =
          (σ.1.invLength : ℝ) + (k σ : ℝ) / (q.arg / (2 * Real.pi)) := by
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hq1; norm_num at hq1
  have hθ := arg_div_two_pi_ne_zero hq1 hq; rw [mem_hessenbergPlusExponents_iff_cpow hq0]
  refine ⟨fun hH ↦ ?_, fun ⟨k, _, hk⟩ σ hσ ↦ (cpow_ofReal_eq_one_iff_of_norm_eq_one hq1 hq _).mpr
    ⟨k ⟨σ, hσ⟩, by linarith [hk ⟨σ, hσ⟩]⟩⟩
  have hex (σ : hessenbergPerms n) :=
    (cpow_ofReal_eq_one_iff_of_norm_eq_one hq1 hq _).mp (hH σ.1 σ.2)
  refine ⟨fun σ ↦ Classical.choose (hex σ), mem_hessenbergCompatLattice_iff.mpr
    ⟨(q.arg / (2 * Real.pi)) • (H - hessenbergBaseH0 n), funext fun σ ↦ by
      rw [hessenbergIncidenceMap_apply, σTrace_smul, σTrace_sub, σTrace_hessenbergBaseH0 σ.2,
        smul_eq_mul, mul_comm, ← eq_div_iff hθ]; exact Classical.choose_spec (hex σ)⟩,
    fun σ ↦ by linarith [Classical.choose_spec (hex σ)]⟩

private lemma hessenberg_iUnion_of_freq_equiv {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℝ))
    {α : ℝ} (hα : α ≠ 0)
    (hS : ∀ H, H ∈ S ↔ ∃ k ∈ hessenbergCompatLattice n, ∀ σ : hessenbergPerms n,
      σTrace (σ : Equiv.Perm (Fin n)) H = (σ.1.invLength : ℝ) + (k σ : ℝ) / α) :
    ∃ H₀ : (hessenbergPerms n → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      H₀ 0 = hessenbergBaseH0 n ∧ (∀ k ∈ hessenbergCompatLattice n, ∀ σ : hessenbergPerms n,
        σTrace (σ : Equiv.Perm (Fin n)) (H₀ k) = (σ.1.invLength : ℝ) + (k σ : ℝ) / α) ∧
      S = (⋃ k ∈ hessenbergCompatLattice n,
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k + R}) ∧
      Pairwise fun k₁ k₂ : hessenbergCompatLattice n ↦ Disjoint
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₁ + R}
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₂ + R} := by
  classical
  let H₀ : (hessenbergPerms n → ℤ) → Matrix (Fin n) (Fin n) ℝ := fun k ↦ hessenbergBaseH0 n +
    if k = 0 then 0 else if hk : ∃ M, hessenbergIncidenceMap n M = fun σ ↦ (k σ : ℝ) then
      α⁻¹ • Classical.choose hk else 0
  have hH₀ : ∀ k ∈ hessenbergCompatLattice n, ∀ σ : hessenbergPerms n,
      σTrace σ.1 (H₀ k) = (σ.1.invLength : ℝ) + (k σ : ℝ) / α := fun k hk σ ↦ by
    dsimp only [H₀]; rw [σTrace_add, σTrace_hessenbergBaseH0 σ.2]; congr 1
    split_ifs with hk0 hex
    · subst hk0; simp
    · rw [σTrace_smul, smul_eq_mul, ← hessenbergIncidenceMap_apply,
        congrFun (Classical.choose_spec hex) σ, div_eq_inv_mul]
    · exact absurd (mem_hessenbergCompatLattice_iff.mp hk) hex
  refine ⟨H₀, by simp [H₀], hH₀, ?_, ?_⟩
  · ext M; rw [hS M, Set.mem_iUnion₂]
    refine ⟨fun ⟨k, hk, hM⟩ ↦ ⟨k, hk, M - H₀ k, fun σ hσ ↦ by
        rw [σTrace_sub, hM ⟨σ, hσ⟩, hH₀ k hk ⟨σ, hσ⟩, sub_self], by abel⟩,
      fun ⟨k, hk, R, hR, hEq⟩ ↦ ⟨k, hk, fun σ ↦ by rw [hEq, σTrace_add, hH₀ k hk σ,
        (mem_hessenbergPreserverSubmodule_iff.mp hR) σ.1 σ.2, add_zero]⟩⟩
  · intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hne; rw [Set.disjoint_left]
    rintro M ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, hM⟩; apply hne; ext σ; have hσ := congrArg (σTrace σ.1) hM
    simp only [σTrace_add, hH₀ k₁ hk₁ σ, hH₀ k₂ hk₂ σ,
      (mem_hessenbergPreserverSubmodule_iff.mp hR₁) σ.1 σ.2,
      (mem_hessenbergPreserverSubmodule_iff.mp hR₂) σ.1 σ.2, add_zero] at hσ
    exact_mod_cast (div_left_inj₀ hα).mp (by linarith : (k₁ σ : ℝ) / α = (k₂ σ : ℝ) / α)

/-- Theorem 4.1 (2, general `‖q‖ = 1`): `hessenbergPlusExponents n q` is a pairwise disjoint
union of affine cosets `H₀ k + hessenbergPreserverSubmodule n` over
`k ∈ hessenbergCompatLattice n`. -/
theorem hessenbergPlusExponents_eq_iUnion_of_norm_eq_one (n : ℕ) {q : ℂ}
    (hq1 : ‖q‖ = 1) (hq : q ≠ 1) :
    ∃ H₀ : (hessenbergPerms n → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      H₀ 0 = hessenbergBaseH0 n ∧ (∀ k ∈ hessenbergCompatLattice n, ∀ σ : hessenbergPerms n,
        σTrace (σ : Equiv.Perm (Fin n)) (H₀ k) =
          (σ.1.invLength : ℝ) + (k σ : ℝ) / (q.arg / (2 * Real.pi))) ∧
      hessenbergPlusExponents n q = (⋃ k ∈ hessenbergCompatLattice n,
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k + R}) ∧
      Pairwise fun k₁ k₂ : hessenbergCompatLattice n ↦ Disjoint
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₁ + R}
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₂ + R} :=
  hessenberg_iUnion_of_freq_equiv (hessenbergPlusExponents n q)
    (arg_div_two_pi_ne_zero hq1 hq)
    (fun _ ↦ mem_hessenbergPlusExponents_iff_of_norm_eq_one hq1 hq)

/-- Theorem 4.1 (2, full unit circle): for `q = exp (2π i θ)` with `θ ∈ (0, 1) \ {1/2}`,
`hessenbergPlusExponents n q` decomposes into disjoint affine sheets over
`hessenbergCompatLattice n` at frequency `hessenbergFreq θ`. -/
theorem hessenbergPlusExponents_eq_iUnion_unitCircle (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθhalf : θ ≠ 1 / 2) :
    let q := Complex.exp (2 * Real.pi * Complex.I * θ)
    ∃ H₀ : (hessenbergPerms n → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      H₀ 0 = hessenbergBaseH0 n ∧ (∀ k ∈ hessenbergCompatLattice n, ∀ σ : hessenbergPerms n,
        σTrace (σ : Equiv.Perm (Fin n)) (H₀ k) = (σ.1.invLength : ℝ) + (k σ : ℝ) /
          hessenbergFreq θ) ∧
      hessenbergPlusExponents n q = (⋃ k ∈ hessenbergCompatLattice n,
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k + R}) ∧
      Pairwise fun k₁ k₂ : hessenbergCompatLattice n ↦ Disjoint
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₁ + R}
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₂ + R} := by
  dsimp only
  obtain ⟨H₀, hzero, hH₀, hU, hD⟩ := hessenbergPlusExponents_eq_iUnion_of_norm_eq_one n
    (exp_two_pi_I_norm_eq_one θ) (exp_two_pi_I_ne_one_of_mem_Ioo hθ)
  exact ⟨H₀, hzero, fun k hk σ ↦ by rw [hH₀ k hk σ, arg_div_two_pi_exp_eq_freq hθ hθhalf], hU, hD⟩

/-- Theorem 4.1 (2, principal half-interval `0 < θ < 1/2`): direct form matching `q-permanent.tex`
L533--549 with `σTrace σ (H₀ k) = σ.invLength + k σ / θ`. -/
theorem hessenbergPlusExponents_eq_iUnion_of_Ioo_half (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let q := Complex.exp (2 * Real.pi * Complex.I * θ)
    ∃ H₀ : (hessenbergPerms n → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      H₀ 0 = hessenbergBaseH0 n ∧ (∀ k ∈ hessenbergCompatLattice n, ∀ σ : hessenbergPerms n,
        σTrace (σ : Equiv.Perm (Fin n)) (H₀ k) = (σ.1.invLength : ℝ) + (k σ : ℝ) / θ) ∧
      hessenbergPlusExponents n q = (⋃ k ∈ hessenbergCompatLattice n,
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k + R}) ∧
      Pairwise fun k₁ k₂ : hessenbergCompatLattice n ↦ Disjoint
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₁ + R}
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₂ + R} :=
  let ⟨H₀, hzero, hH₀, hU, hD⟩ := hessenbergPlusExponents_eq_iUnion_unitCircle n
    ⟨hθ.1, hθ.2.trans (by norm_num)⟩ hθ.2.ne
  ⟨H₀, hzero, fun k hk σ ↦ by
    rw [hH₀ k hk σ, hessenbergFreq_apply, ite_eq_left_iff.mpr fun h ↦ absurd hθ.2 h], hU, hD⟩

section AsymptoticNorm

open scoped Matrix.Norms.Elementwise

private lemma abs_arg_div_two_pi_le_norm_sub_one {z : ℂ} (hz1 : ‖z‖ = 1) :
    |z.arg / (2 * Real.pi)| ≤ ‖z - 1‖ / 4 := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz1; norm_num at hz1
  have hnorm_sq : ‖z - 1‖ ^ 2 = 4 * Real.sin (z.arg / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, show z.re = Real.cos z.arg by
        rw [Complex.cos_arg hz0, hz1, div_one], show z.im = Real.sin z.arg by
        rw [Complex.sin_arg, hz1, div_one]]
    have := Real.cos_two_mul (z.arg / 2); have := Real.sin_sq_add_cos_sq (z.arg / 2)
    rw [show 2 * (z.arg / 2) = z.arg by ring] at *; rw [← sq, ← sq, Real.sin_sq]; linarith
  have hsin_abs : |Real.sin (z.arg / 2)| = ‖z - 1‖ / 2 := by
    nlinarith [abs_nonneg (Real.sin (z.arg / 2)), norm_nonneg (z - 1), show (2 *
      |Real.sin (z.arg / 2)|) ^ 2 = ‖z - 1‖ ^ 2 by rw [hnorm_sq, mul_pow, sq_abs]; ring]
  have hhalf_le : |z.arg / 2| ≤ Real.pi / 2 := abs_le.mpr
    ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩
  have hsin_eq : Real.sin |z.arg / 2| = |Real.sin (z.arg / 2)| := by
    rcases le_total 0 (z.arg / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
        ⟨h, by linarith [Complex.arg_le_pi z]⟩)]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by
        have := Real.sin_nonneg_of_mem_Icc
          ⟨neg_nonneg.mpr h, by linarith [Complex.neg_pi_lt_arg z]⟩
        linarith [Real.sin_neg (z.arg / 2)])]
  have hj := mul_le_mul_of_nonneg_left (hsin_eq ▸ Real.mul_le_sin (abs_nonneg _) hhalf_le)
    Real.pi_pos.le
  rw [show Real.pi * (2 / Real.pi * |z.arg / 2|) = 2 * |z.arg / 2| by
    field_simp [Real.pi_ne_zero], hsin_abs] at hj
  rw [show z.arg / (2 * Real.pi) = (z.arg / 2) / Real.pi by ring, abs_div,
    abs_of_pos Real.pi_pos, div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith

private lemma norm_hessenbergBaseH0_le_one (n : ℕ) : ‖hessenbergBaseH0 n‖ ≤ 1 := by
  rw [Matrix.norm_le_iff (by norm_num)]; intro i j
  simp only [hessenbergBaseH0_apply, Real.norm_eq_abs]; split_ifs <;> norm_num

/-- Theorem 4.1 (3a): every element `H` of a non-principal sheet (`k ≠ 0`) satisfies
`1 / (n * |θ|) ≤ ‖H - hessenbergBaseH0 n‖`. -/
theorem norm_sub_hessenbergBaseH0_ge_of_mem_coset {n : ℕ} {k : hessenbergPerms n → ℤ}
    (hk_mem : k ∈ hessenbergCompatLattice n) (hk_ne : k ≠ 0) {θ : ℝ} (hθ : θ ≠ 0)
    {H₀ H : Matrix (Fin n) (Fin n) ℝ}
    (hH₀ : ∀ σ : hessenbergPerms n,
      σTrace (σ : Equiv.Perm (Fin n)) H₀ = (σ.1.invLength : ℝ) + (k σ : ℝ) / θ)
    (hH : H ∈ {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ + R}) :
    (1 : ℝ) / ((n : ℝ) * |θ|) ≤ ‖H - hessenbergBaseH0 n‖ := by
  rcases hH with ⟨R, hR, rfl⟩
  have ⟨σ, hσ⟩ : ∃ σ : hessenbergPerms n, k σ ≠ 0 := by
    by_contra hno; push Not at hno; exact hk_ne (funext hno)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨M, hM⟩ := mem_hessenbergCompatLattice_iff.mp hk_mem; subst h0
    exact hσ (Int.cast_injective (α := ℝ) (by simpa [σTrace_def] using (congrFun hM σ).symm))
  have htr : σTrace σ.1 (H₀ + R - hessenbergBaseH0 n) = (k σ : ℝ) / θ := by
    rw [σTrace_sub, σTrace_add, hH₀ σ, (mem_hessenbergPreserverSubmodule_iff.mp hR) σ.1 σ.2,
      add_zero, σTrace_hessenbergBaseH0 σ.2]; ring
  have hle_tr : (1 : ℝ) / |θ| ≤ |σTrace σ.1 (H₀ + R - hessenbergBaseH0 n)| := by
    rw [htr, abs_div]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast Int.one_le_abs hσ) (abs_nonneg θ)
  have htr_le : |σTrace σ.1 (H₀ + R - hessenbergBaseH0 n)| ≤
      (n : ℝ) * ‖H₀ + R - hessenbergBaseH0 n‖ :=
    (by rw [σTrace_def]; exact Finset.abs_sum_le_sum_abs _ _ : _ ≤ ∑ i : Fin n, _).trans <|
      (Finset.sum_le_sum fun i _ ↦ (Real.norm_eq_abs _).symm.trans_le
        (Matrix.norm_apply_le_norm _)).trans (by simp)
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) (abs_pos.mpr hθ))]
  linarith [(div_le_iff₀ (abs_pos.mpr hθ)).mp (hle_tr.trans htr_le)]

/-- Theorem 4.1 (3b): non-principal elements `H ∈ hessenbergPlusExponents n q` (`q ∈ S¹ \ {1}`)
satisfy `1 / (n * |q.arg / (2π)|) ≤ ‖H - hessenbergBaseH0 n‖` and diverge at rate
`4 / (n * ‖1 - q‖)`. -/
theorem norm_sub_hessenbergBaseH0_ge_of_mem_hessenbergPlus_not_mem {n : ℕ} {q : ℂ}
    (hq1 : ‖q‖ = 1) (hq : q ≠ 1) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H ∈ hessenbergPlusExponents n q)
    (hnot : H ∉ {hessenbergBaseH0 n + R | R ∈ hessenbergPreserverSubmodule n}) :
    (1 : ℝ) / ((n : ℝ) * |q.arg / (2 * Real.pi)|) ≤ ‖H - hessenbergBaseH0 n‖ ∧
      (4 : ℝ) / ((n : ℝ) * ‖1 - q‖) ≤ ‖H - hessenbergBaseH0 n‖ := by
  obtain ⟨k, hk_mem, hk⟩ := (mem_hessenbergPlusExponents_iff_of_norm_eq_one hq1 hq).mp hH
  have hk_ne : k ≠ 0 := fun hk0 ↦ hnot ⟨H - hessenbergBaseH0 n, fun σ hσ ↦ by
    rw [σTrace_sub, hk ⟨σ, hσ⟩, hk0, Pi.zero_apply, Int.cast_zero, zero_div, add_zero,
      σTrace_hessenbergBaseH0 hσ, sub_self], by abel⟩
  have hlb := norm_sub_hessenbergBaseH0_ge_of_mem_coset hk_mem hk_ne
    (arg_div_two_pi_ne_zero hq1 hq) hk ⟨0, Submodule.zero_mem _, (add_zero H).symm⟩
  have hn_pos : 0 < n := by_contra fun h0 ↦
    hnot ⟨0, Submodule.zero_mem _, by ext i; exact Fin.elim0 (Fin.cast (by omega) i)⟩
  have hθ_pos : 0 < |q.arg / (2 * Real.pi)| := abs_pos.mpr (arg_div_two_pi_ne_zero hq1 hq)
  have hq_dist : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq.symm)
  refine ⟨hlb, le_trans ?_ hlb⟩
  rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) hq_dist)
    (mul_pos (Nat.cast_pos.mpr hn_pos) hθ_pos)]
  nlinarith [norm_sub_rev (1 : ℂ) q ▸ abs_arg_div_two_pi_le_norm_sub_one hq1,
    (Nat.cast_pos.mpr hn_pos : (0 : ℝ) < n)]

private lemma hessenbergPlusExponents_inter_ball_eq_of_arg_lt {n : ℕ} {q : ℂ}
    (hq1 : ‖q‖ = 1) (hq : q ≠ 1) {M : ℝ} (hM : 0 < M)
    (hθ_lt : |q.arg / (2 * Real.pi)| < 1 / (((n : ℝ) + 1) * (M + 1))) :
    hessenbergPlusExponents n q ∩ Metric.ball 0 M =
      {hessenbergBaseH0 n + R | R ∈ hessenbergPreserverSubmodule n} ∩ Metric.ball 0 M := by
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hq1; norm_num at hq1
  ext H; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
  refine ⟨fun ⟨hHu, hHM⟩ ↦ ⟨?_, hHM⟩, fun ⟨⟨R, hR, hEq⟩, hHM⟩ ↦ ⟨?_, hHM⟩⟩
  · by_contra hnot
    have hlb := (norm_sub_hessenbergBaseH0_ge_of_mem_hessenbergPlus_not_mem hq1 hq hHu hnot).1
    have hnorm_lt : ‖H - hessenbergBaseH0 n‖ < M + 1 :=
      (norm_sub_le H _).trans_lt (add_lt_add_of_lt_of_le hHM (norm_hessenbergBaseH0_le_one n))
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · exact hnot ⟨0, Submodule.zero_mem _, by ext i; exact Fin.elim0 (Fin.cast hn0 i)⟩
    · have hθ_pos : 0 < |q.arg / (2 * Real.pi)| := abs_pos.mpr (arg_div_two_pi_ne_zero hq1 hq)
      have hM_lt : M + 1 < 1 / ((n : ℝ) * |q.arg / (2 * Real.pi)|) :=
        (lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) hθ_pos)).mpr (by nlinarith
          [(lt_div_iff₀ (by positivity : 0 < ((n : ℝ) + 1) * (M + 1))).mp hθ_lt, hM, hθ_pos])
      linarith
  · rw [← hEq, mem_hessenbergPlusExponents_iff_cpow hq0]; intro σ hσ
    rw [σTrace_add, σTrace_hessenbergBaseH0 hσ, (mem_hessenbergPreserverSubmodule_iff.mp hR) σ hσ]
    simp

/-- Theorem 4.1 (3c, parameterized limit): for any radius `M > 0`, for sufficiently small
`θ ∈ (0, δ)` (`δ ≤ 1/2`), `hessenbergPlusExponents n (exp (2π i θ)) ∩ ball 0 M` coincides with
the principal affine sheet `(H₀ + R_n^H) ∩ ball 0 M`. -/
theorem hessenbergPlusExponents_inter_ball_eq_of_Ioo {n : ℕ} {M : ℝ} (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 δ →
      hessenbergPlusExponents n (Complex.exp (2 * Real.pi * Complex.I * θ)) ∩ Metric.ball 0 M =
        {hessenbergBaseH0 n + R | R ∈ hessenbergPreserverSubmodule n} ∩ Metric.ball 0 M := by
  refine ⟨min (1 / 2) (1 / (((n : ℝ) + 1) * (M + 1))), by positivity, min_le_left _ _,
    fun {θ} hθ ↦ ?_⟩
  have hθ_lt_half : θ < 1 / 2 := lt_of_lt_of_le hθ.2 (min_le_left _ _)
  refine hessenbergPlusExponents_inter_ball_eq_of_arg_lt (exp_two_pi_I_norm_eq_one θ)
    (exp_two_pi_I_ne_one_of_mem_Ioo ⟨hθ.1, hθ_lt_half.trans (by norm_num)⟩) hM ?_
  rw [arg_div_two_pi_exp_of_mem_Ioc ⟨by linarith [hθ.1], hθ_lt_half.le⟩, abs_of_pos hθ.1]
  exact lt_of_lt_of_le hθ.2 (min_le_right _ _)

/-- Theorem 4.1 (3c, unit-circle limit): for any radius `M > 0`, for `q ∈ S¹ \ {1}`
close to `1`, `hessenbergPlusExponents n q ∩ ball 0 M` equals `(H₀ + R_n^H) ∩ ball 0 M`. -/
theorem hessenbergPlusExponents_inter_ball_eq_of_norm_eq_one {n : ℕ} {M : ℝ} (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q : ℂ}, ‖q‖ = 1 → q ≠ 1 → ‖q - 1‖ < δ →
      hessenbergPlusExponents n q ∩ Metric.ball 0 M =
        {hessenbergBaseH0 n + R | R ∈ hessenbergPreserverSubmodule n} ∩ Metric.ball 0 M :=
  ⟨4 / (((n : ℝ) + 1) * (M + 1)), by positivity, fun {q} hq1 hq hdist ↦
    hessenbergPlusExponents_inter_ball_eq_of_arg_lt hq1 hq hM <| by
      rw [lt_div_iff₀ (by positivity)] at hdist ⊢
      nlinarith [abs_arg_div_two_pi_le_norm_sub_one hq1,
        (by positivity : 0 < ((n : ℝ) + 1) * (M + 1))]⟩

end AsymptoticNorm

end TheoremFourOne

/-! ### 3. Erratum 2 repairs and counterexamples (`eq:H_minus_subset` L552 & Remark 4.2 L632) -/

section ErratumTwo

/-- Repair 2 (full `H_n^-` on the unit circle): for `θ ∈ (0, 1) \ {1/2}` and `q = exp (2π i θ)`,
`H ∈ hessenbergMinusExponents n q` iff `(θ - 1/2) * (σTrace σ H - σ.invLength)` is an integer
for every `σ ∈ hessenbergPerms n` (since `arg (-q) = 2π (θ - 1/2)`). -/
theorem mem_hessenbergMinusExponents_unitCircle_iff {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθhalf : θ ≠ 1 / 2) {H : Matrix (Fin n) (Fin n) ℝ} :
    H ∈ hessenbergMinusExponents n (Complex.exp (2 * Real.pi * Complex.I * θ)) ↔
      ∀ σ ∈ hessenbergPerms n,
        ∃ m : ℤ, (θ - 1 / 2) * (σTrace σ H - (σ.invLength : ℝ)) = (m : ℝ) := by
  have hθ_ne : θ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hθhalf
  rw [mem_hessenbergMinusExponents_iff_cpow (Complex.exp_ne_zero _)]
  refine forall₂_congr fun σ _ ↦ ?_
  rw [cpow_ofReal_eq_one_iff_of_norm_eq_one (by rw [norm_neg, exp_two_pi_I_norm_eq_one])
    (neg_exp_two_pi_I_ne_one hθ hθhalf), arg_div_two_pi_neg_exp_eq hθ]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm, mul_div_cancel₀ _ hθ_ne]⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, eq_div_of_mul_eq hθ_ne (by linarith)⟩⟩

/-- Disjoint affine-sheet decomposition of `hessenbergMinusExponents n (exp (2π i θ))` for
`θ ∈ (0, 1) \ {1/2}` at shifted frequency `θ - 1/2`. -/
theorem hessenbergMinusExponents_eq_iUnion_unitCircle (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθhalf : θ ≠ 1 / 2) :
    let q := Complex.exp (2 * Real.pi * Complex.I * θ)
    ∃ H₀ : (hessenbergPerms n → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      H₀ 0 = hessenbergBaseH0 n ∧ (∀ k ∈ hessenbergCompatLattice n, ∀ σ : hessenbergPerms n,
        σTrace (σ : Equiv.Perm (Fin n)) (H₀ k) = (σ.1.invLength : ℝ) + (k σ : ℝ) / (θ - 1 / 2)) ∧
      hessenbergMinusExponents n q = (⋃ k ∈ hessenbergCompatLattice n,
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k + R}) ∧
      Pairwise fun k₁ k₂ : hessenbergCompatLattice n ↦ Disjoint
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₁ + R}
        {M | ∃ R ∈ hessenbergPreserverSubmodule n, M = H₀ k₂ + R} := by
  classical
  dsimp only; have hθ_ne : θ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hθhalf
  refine hessenberg_iUnion_of_freq_equiv _ hθ_ne fun M ↦ ?_
  rw [mem_hessenbergMinusExponents_unitCircle_iff hθ hθhalf]
  refine ⟨fun hM ↦ ⟨fun σ ↦ Classical.choose (hM σ.1 σ.2), mem_hessenbergCompatLattice_iff.mpr
    ⟨(θ - 1 / 2) • (M - hessenbergBaseH0 n), funext fun σ ↦ by
      rw [hessenbergIncidenceMap_apply, σTrace_smul, σTrace_sub, σTrace_hessenbergBaseH0 σ.2,
        smul_eq_mul]; exact Classical.choose_spec (hM σ.1 σ.2)⟩, fun σ ↦ by
      rw [← Classical.choose_spec (hM σ.1 σ.2), mul_div_cancel_left₀ _ hθ_ne]; ring⟩,
    fun ⟨k, _, hk⟩ σ hσ ↦ ⟨k ⟨σ, hσ⟩, by rw [hk ⟨σ, hσ⟩, add_sub_cancel_left,
      mul_div_cancel₀ _ hθ_ne]⟩⟩

private lemma cpow_neg_one_eq_one_iff (r : ℝ) :
    (-1 : ℂ) ^ (r : ℂ) = 1 ↔ ∃ m : ℤ, r = 2 * (m : ℝ) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), show Complex.log (-1 : ℂ) =
    (Real.pi : ℂ) * Complex.I by simp [Complex.log, Complex.arg_neg_one], Complex.exp_eq_one_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, mul_left_cancel₀ Real.pi_ne_zero <| by
    linarith [Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero
      (by push_cast; rw [mul_right_comm _ (r : ℂ), hm]; ring :
        ((Real.pi * r : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))]⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by subst hm; push_cast; ring⟩⟩

private lemma cpow_and_neg_cpow_eq_one_iff {q : ℂ} (hq : q ≠ 0) (r : ℝ) :
    (q ^ (r : ℂ) = 1 ∧ (-q) ^ (r : ℂ) = 1) ↔
      (q ^ (r : ℂ) = 1 ∧ ∃ m : ℤ, r = 2 * (m : ℝ)) := by
  refine ⟨fun ⟨hq_pow, hnq_pow⟩ ↦ ⟨hq_pow, ?_⟩, fun ⟨hq_pow, m, hm⟩ ↦ ⟨hq_pow, ?_⟩⟩
  · by_cases hnorm : ‖q‖ = 1
    · by_cases hq1 : q = 1; · subst hq1; rwa [cpow_neg_one_eq_one_iff] at hnq_pow
      by_cases hqn1 : q = -1; · subst hqn1; rwa [cpow_neg_one_eq_one_iff] at hq_pow
      have harg_lt : q.arg < Real.pi := (Complex.arg_le_pi q).lt_of_ne fun heq ↦ hqn1 <| by
        simpa [hnorm, heq, Complex.exp_pi_mul_I] using (Complex.norm_mul_exp_arg_mul_I q).symm
      set α : ℝ := q.arg / (2 * Real.pi); have hα_ne := arg_div_two_pi_ne_zero hnorm hq1
      have hq_exp : q = Complex.exp (2 * Real.pi * Complex.I * α) := by
        rw [two_pi_I_mul, show 2 * Real.pi * α = q.arg by dsimp [α]; field_simp [Real.pi_ne_zero]]
        simpa [hnorm] using (Complex.norm_mul_exp_arg_mul_I q).symm
      obtain ⟨k, hk⟩ := (cpow_ofReal_eq_one_iff_of_norm_eq_one hnorm hq1 r).mp hq_pow
      have hαr : α * r = k := by rw [hk, mul_div_cancel₀ _ hα_ne]
      obtain ⟨m, hm⟩ := (cpow_ofReal_eq_one_iff_of_norm_eq_one (by rw [norm_neg, hnorm])
        (fun h ↦ hqn1 (by linear_combination -h)) r).mp hnq_pow
      have hα_bd : -(1 / 2 : ℝ) < α ∧ α < 1 / 2 :=
        ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith [Complex.neg_pi_lt_arg q]),
         (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
      rcases lt_or_gt_of_ne hα_ne with hneg | hpos
      · have hq_exp' : q = Complex.exp (2 * Real.pi * Complex.I * ((α + 1 : ℝ) : ℂ)) := by
          rw [hq_exp, show (2 * Real.pi * Complex.I * ((α + 1 : ℝ) : ℂ)) =
            2 * Real.pi * Complex.I * α + 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have harg_n := arg_div_two_pi_neg_exp_eq (θ := α + 1)
          ⟨by linarith [hα_bd.1], by linarith [show α < 0 from hneg]⟩
        rw [← hq_exp'] at harg_n; rw [harg_n] at hm
        have : (α + 1 - 1 / 2) * r = m := by
          rw [hm]; exact mul_div_cancel₀ _ (by linarith [hα_bd.1])
        exact ⟨m - k, by push_cast; linarith⟩
      · have harg_n := arg_div_two_pi_neg_exp_eq ⟨hpos, hα_bd.2.trans (by norm_num)⟩
        rw [← hq_exp] at harg_n; rw [harg_n] at hm
        have : (α - 1 / 2) * r = m := by rw [hm]; exact mul_div_cancel₀ _ (by linarith [hα_bd.2])
        exact ⟨k - m, by push_cast; linarith⟩
    · exact ⟨0, by simp [(rpow_eq_one_iff_zero (norm_pos_iff.mpr hq) hnorm r).mp (by
        have h1 := congrArg norm hq_pow; rwa [Complex.norm_cpow_real, norm_one] at h1)]⟩
  · subst hm; have hcast : ((2 * (m : ℝ) : ℝ) : ℂ) = ((2 * m : ℤ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.cpow_intCast, _root_.zpow_mul] at hq_pow ⊢; simpa [neg_sq] using hq_pow

/-- Repair 1 (`eq:H_minus_subset` corrected for all `q ≠ 0`):
`hessenbergMinusExponents n q ∩ hessenbergPlusExponents n q` equals the subset of
`H ∈ hessenbergPlusExponents n q` where `σTrace σ H - σ.invLength` is an even integer for every
`σ ∈ hessenbergPerms n`. -/
theorem hessenbergMinus_inter_hessenbergPlus_eq {n : ℕ} {q : ℂ} (hq : q ≠ 0) :
    hessenbergMinusExponents n q ∩ hessenbergPlusExponents n q =
      {H ∈ hessenbergPlusExponents n q |
        ∀ σ ∈ hessenbergPerms n, ∃ m : ℤ, σTrace σ H - (σ.invLength : ℝ) = 2 * (m : ℝ)} := by
  ext H; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_hessenbergMinusExponents_iff_cpow hq, mem_hessenbergPlusExponents_iff_cpow hq]
  exact ⟨fun ⟨hm, hp⟩ ↦ ⟨hp, fun σ hσ ↦ ((cpow_and_neg_cpow_eq_one_iff hq _).mp
    ⟨hp σ hσ, hm σ hσ⟩).2⟩, fun ⟨hp, he⟩ ↦ ⟨fun σ hσ ↦
      ((cpow_and_neg_cpow_eq_one_iff hq _).mpr ⟨hp σ hσ, he σ hσ⟩).2, hp⟩⟩

private lemma rat_div_parity_iff {p : ℤ} {r : ℕ} (hr : 0 < r) (hp : p ≠ 0)
    (hcop : Int.gcd p r = 1) (k : ℤ) :
    (∃ m : ℤ, (k : ℝ) / ((p : ℝ) / (r : ℝ)) = 2 * (m : ℝ)) ↔
      if Odd r then (2 * p) ∣ k else p ∣ k := by
  have heq (m : ℤ) : ((k : ℝ) / ((p : ℝ) / (r : ℝ)) = 2 * (m : ℝ)) ↔ (r : ℤ) * k = 2 * p * m := by
    rw [div_div_eq_mul_div, div_eq_iff (Int.cast_ne_zero.mpr hp), mul_comm (k : ℝ),
      mul_right_comm (2 : ℝ) (m : ℝ) (p : ℝ)]
    exact_mod_cast (Iff.rfl : (r : ℤ) * k = 2 * p * m ↔ _)
  simp_rw [heq]; split_ifs with hodd
  · have h1 : IsCoprime (r : ℤ) p := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm p r ▸ hcop)
    obtain ⟨t, ht⟩ := hodd
    have h2 : IsCoprime (r : ℤ) 2 := ⟨1, -(t : ℤ), by zify [ht]; ring⟩
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨(r : ℤ) * t, by rw [ht]; ring⟩⟩
    obtain ⟨u, hu⟩ := (h2.mul_right h1).dvd_of_dvd_mul_left ⟨k, by linarith⟩
    exact ⟨u, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hr.ne') (by rw [hu] at hm; linarith)⟩
  · obtain ⟨r', hr'⟩ := Nat.not_odd_iff_even.mp hodd; have hr_eq : r = 2 * r' := by omega
    have hcop' : IsCoprime (r' : ℤ) p := Int.isCoprime_iff_gcd_eq_one.mpr <| by
      rw [Int.gcd_comm]; exact Nat.eq_one_of_dvd_one <| hcop ▸
        Int.gcd_dvd_gcd_of_dvd_right p (by rw [hr_eq]; exact_mod_cast dvd_mul_left r' 2)
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨(r' : ℤ) * t, by rw [hr_eq, ht]; push_cast; ring⟩⟩
    obtain ⟨t, ht⟩ := hcop'.dvd_of_dvd_mul_left
      ⟨k, by rw [hr_eq] at hm; push_cast at hm; linarith⟩
    exact ⟨t, mul_left_cancel₀ (show (r' : ℤ) ≠ 0 from Int.natCast_ne_zero.mpr (by omega))
      (by rw [hr_eq, ht] at hm; push_cast at hm; linarith)⟩

/-- Remark 4.2 (repaired rational reduction on `(0, 1) \ {1/2}` using `hessenbergFreq θ`):
for `θ ∈ (0, 1) \ {1/2}` with `hessenbergFreq θ = p / r` (`gcd(p, r) = 1`), `H ∈ H_n^- ∩ H_n^+`
iff `H` lies on a sheet `k ∈ hessenbergCompatLattice n` whose entries are divisible by `2 * p`
(when `r` is odd) or `p` (when `r` is even). -/
theorem hessenbergMinus_inter_hessenbergPlus_eq_of_rat_freq {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθhalf : θ ≠ 1 / 2) {p : ℤ} {r : ℕ} (hr : 0 < r)
    (hp : p ≠ 0) (hcop : Int.gcd p r = 1) (hfreq : hessenbergFreq θ = (p : ℝ) / (r : ℝ))
    {H : Matrix (Fin n) (Fin n) ℝ} :
    let q := Complex.exp (2 * Real.pi * Complex.I * θ)
    H ∈ hessenbergMinusExponents n q ∩ hessenbergPlusExponents n q ↔
      ∃ k ∈ hessenbergCompatLattice n,
        (∀ σ : hessenbergPerms n, if Odd r then (2 * p) ∣ k σ else p ∣ k σ) ∧
        ∀ σ : hessenbergPerms n,
          σTrace (σ : Equiv.Perm (Fin n)) H =
            (σ.1.invLength : ℝ) + (k σ : ℝ) / hessenbergFreq θ := by
  dsimp only; have harg := arg_div_two_pi_exp_eq_freq hθ hθhalf
  rw [hessenbergMinus_inter_hessenbergPlus_eq (Complex.exp_ne_zero _), Set.mem_ofPred_eq,
    mem_hessenbergPlusExponents_iff_of_norm_eq_one (exp_two_pi_I_norm_eq_one θ)
      (exp_two_pi_I_ne_one_of_mem_Ioo hθ)]
  simp_rw [harg]
  refine ⟨fun ⟨⟨k, hk_mem, hk⟩, heven⟩ ↦ ⟨k, hk_mem, fun σ ↦ ?_, hk⟩,
    fun ⟨k, hk_mem, hdvd, hk⟩ ↦ ⟨⟨k, hk_mem, hk⟩, fun σ hσ ↦ ?_⟩⟩
  · rcases heven σ.1 σ.2 with ⟨m, hm⟩
    exact (rat_div_parity_iff hr hp hcop (k σ)).mp ⟨m, by rw [← hfreq, ← hm, hk σ]; ring⟩
  · obtain ⟨m, hm⟩ := (rat_div_parity_iff hr hp hcop (k ⟨σ, hσ⟩)).mpr (hdvd ⟨σ, hσ⟩)
    exact ⟨m, by rw [hk ⟨σ, hσ⟩, add_sub_cancel_left, hfreq]; exact hm⟩

/-- Remark 4.2 (repaired rational reduction on `(0, 1/2)`): when `θ = p / r ∈ (0, 1/2)` with
`Nat.Coprime p r`, `H ∈ H_n^- ∩ H_n^+` iff `k σ ∈ 2pℤ` (for odd `r`) or `pℤ` (for even `r`). -/
theorem hessenbergMinus_inter_hessenbergPlus_eq_of_rat_half {n : ℕ} {p r : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hcop : Nat.Coprime p r)
    (hlt : (p : ℝ) / (r : ℝ) < 1 / 2) {H : Matrix (Fin n) (Fin n) ℝ} :
    let θ : ℝ := (p : ℝ) / (r : ℝ)
    let q := Complex.exp (2 * Real.pi * Complex.I * θ)
    H ∈ hessenbergMinusExponents n q ∩ hessenbergPlusExponents n q ↔
      ∃ k ∈ hessenbergCompatLattice n,
        (∀ σ : hessenbergPerms n, if Odd r then (2 * (p : ℤ)) ∣ k σ else (p : ℤ) ∣ k σ) ∧
        ∀ σ : hessenbergPerms n,
          σTrace (σ : Equiv.Perm (Fin n)) H = (σ.1.invLength : ℝ) + (k σ : ℝ) / θ := by
  dsimp only; have hfreq : hessenbergFreq ((p : ℝ) / (r : ℝ)) = ((p : ℤ) : ℝ) / (r : ℝ) := by
    rw [hessenbergFreq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]; simp
  have hres := hessenbergMinus_inter_hessenbergPlus_eq_of_rat_freq
    ⟨div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hr), hlt.trans (by norm_num)⟩
    hlt.ne hr (Int.natCast_ne_zero.mpr hp.ne') (by simpa using hcop) hfreq (H := H)
  rwa [hfreq] at hres

/-- Remark 4.2 (repaired irrational reduction): for `θ ∈ (0, 1)` irrational,
`H_n^- ∩ H_n^+` reduces to the principal sheet `H_0 + R_n^H`. -/
theorem hessenbergMinus_inter_hessenbergPlus_eq_of_irrational {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hirr : Irrational θ) :
    let q := Complex.exp (2 * Real.pi * Complex.I * θ)
    hessenbergMinusExponents n q ∩ hessenbergPlusExponents n q =
      {hessenbergBaseH0 n + R | R ∈ hessenbergPreserverSubmodule n} := by
  dsimp only; have hθhalf : θ ≠ 1 / 2 := fun h ↦ hirr ⟨1 / 2, by push_cast; exact h.symm⟩
  have hirr_freq : Irrational (hessenbergFreq θ) := by
    rw [hessenbergFreq_apply]; split_ifs
    exacts [hirr, fun ⟨q, hq⟩ ↦ hirr ⟨q + 1, by push_cast; linarith⟩]
  have hq1 := exp_two_pi_I_norm_eq_one θ; have hqn1 := exp_two_pi_I_ne_one_of_mem_Ioo hθ
  have harg := arg_div_two_pi_exp_eq_freq hθ hθhalf
  have hfreq_ne : hessenbergFreq θ ≠ 0 := harg ▸ arg_div_two_pi_ne_zero hq1 hqn1
  ext H; rw [hessenbergMinus_inter_hessenbergPlus_eq (Complex.exp_ne_zero _), Set.mem_ofPred_eq,
    mem_hessenbergPlusExponents_iff_of_norm_eq_one hq1 hqn1]; simp_rw [harg]
  refine ⟨fun ⟨⟨k, _, hk⟩, heven⟩ ↦ ⟨H - hessenbergBaseH0 n, fun σ hσ ↦ ?_, by abel⟩,
    fun ⟨R, hR, hEq⟩ ↦ ?_⟩
  · rw [σTrace_sub, σTrace_hessenbergBaseH0 hσ]; rcases heven σ hσ with ⟨m, hm⟩
    have hkm : (k ⟨σ, hσ⟩ : ℝ) / hessenbergFreq θ = 2 * (m : ℝ) := by
      rw [← hm, hk ⟨σ, hσ⟩, add_sub_cancel_left]
    have hm0 : m = 0 := by_contra fun hm_ne ↦ hirr_freq ⟨(k ⟨σ, hσ⟩ : ℚ) / (2 * m : ℚ), by
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
      push_cast; field_simp [hfreq_ne, hmR] at hkm ⊢; linarith⟩
    rw [hm, hm0, Int.cast_zero, mul_zero]
  · subst hEq; refine ⟨⟨0, zero_mem _, fun σ ↦ by simp [σTrace_add, σTrace_hessenbergBaseH0 σ.2,
      (mem_hessenbergPreserverSubmodule_iff.mp hR) σ.1 σ.2]⟩, fun σ hσ ↦ ⟨0, by simp [σTrace_add,
        σTrace_hessenbergBaseH0 hσ, (mem_hessenbergPreserverSubmodule_iff.mp hR) σ hσ]⟩⟩

/-- Explicit `2 × 2` counterexample matrix for Erratum 2 (`n = 2, θ = 2/7`). -/
noncomputable def hessenbergCounterMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 + 14 / 3; 0, 0]

theorem hessenbergCounterMatrix_def :
    hessenbergCounterMatrix = !![0, 1 + 14 / 3; 0, 0] := by rfl

private lemma hessenbergPerms_two_eq : hessenbergPerms 2 = {1, Equiv.swap 0 1} := by
  ext σ; rw [mem_hessenbergPerms_iff]; revert σ; decide

private lemma invLength_fin_two_swap : (Equiv.swap (0 : Fin 2) 1).invLength = 1 := by
  rw [Matrix.IsLowerHessenberg.invLength_eq_card_superdiag _ (fun i ↦ by fin_cases i <;> decide)]
  decide

private lemma mem_hessenbergMinus_two_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθh : θ ≠ 1 / 2)
    (x : ℝ) : !![0, 1 + x; 0, 0] ∈ hessenbergMinusExponents 2
      (Complex.exp (2 * Real.pi * Complex.I * θ)) ↔ ∃ m : ℤ, (θ - 1 / 2) * x = (m : ℝ) := by
  rw [mem_hessenbergMinusExponents_unitCircle_iff hθ hθh]
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ σ hσ ↦ ?_⟩
  · simpa [σTrace_def, Fin.sum_univ_two, invLength_fin_two_swap] using
      h (Equiv.swap 0 1) (by rw [hessenbergPerms_two_eq]; simp)
  · rw [hessenbergPerms_two_eq, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · exact ⟨0, by simp [σTrace_def, Fin.sum_univ_two]⟩
    · exact ⟨m, by simpa [σTrace_def, Fin.sum_univ_two, invLength_fin_two_swap] using hm⟩

/-- Erratum 2, Counterexample 1: at `n = 2` and `θ = 2/7`, `hessenbergCounterMatrix` lies in
`hessenbergMinusExponents 2 q` but not `hessenbergPlusExponents 2 q`, refuting `H_n^- ⊆ H_n^+`
(`q-permanent.tex`, L552). -/
theorem hessenbergCounterMatrix_mem_minus_not_mem_plus :
    let q := Complex.exp (2 * Real.pi * Complex.I * (2 / 7 : ℝ))
    hessenbergCounterMatrix ∈ hessenbergMinusExponents 2 q ∧
      hessenbergCounterMatrix ∉ hessenbergPlusExponents 2 q := by
  dsimp only; have hθ : (2 / 7 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨(mem_hessenbergMinus_two_iff hθ (by norm_num) (14 / 3)).mpr ⟨-1, by norm_num⟩, ?_⟩
  intro hplus; obtain ⟨k, _, hk⟩ := (mem_hessenbergPlusExponents_iff_of_norm_eq_one
    (exp_two_pi_I_norm_eq_one (2 / 7 : ℝ)) (exp_two_pi_I_ne_one_of_mem_Ioo hθ)).mp hplus
  have hsw := hk ⟨Equiv.swap 0 1, by rw [hessenbergPerms_two_eq]; simp⟩
  rw [arg_div_two_pi_exp_eq_freq hθ (by norm_num), hessenbergFreq_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (2 / 7 : ℝ) < 1 / 2) h),
    show σTrace (Equiv.swap 0 1) hessenbergCounterMatrix = 1 + 14 / 3 by
      simp [σTrace_def, hessenbergCounterMatrix, Fin.sum_univ_two], invLength_fin_two_swap] at hsw
  have : 3 * k ⟨Equiv.swap 0 1, by rw [hessenbergPerms_two_eq]; simp⟩ = 4 := by
    exact_mod_cast (by linarith :
      (3 : ℝ) * (k ⟨Equiv.swap 0 1, by rw [hessenbergPerms_two_eq]; simp⟩ : ℝ) = 4)
  omega

/-- Erratum 2 (`eq:H_minus_subset`): `H_2^-` is not contained in `H_2^+` at `θ = 2/7`. -/
theorem hessenbergMinusExponents_not_subset_hessenbergPlusExponents :
    let q := Complex.exp (2 * Real.pi * Complex.I * (2 / 7 : ℝ))
    ¬ (hessenbergMinusExponents 2 q ⊆ hessenbergPlusExponents 2 q) := fun hsub ↦
  hessenbergCounterMatrix_mem_minus_not_mem_plus.2
    (hsub hessenbergCounterMatrix_mem_minus_not_mem_plus.1)

/-- Explicit `2 × 2` irrational counterexample matrix for Remark 4.2 (`q-permanent.tex`, L632). -/
noncomputable def hessenbergIrrCounterMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 + 2 / (2 * θ - 1); 0, 0]

theorem hessenbergIrrCounterMatrix_def (θ : ℝ) :
    hessenbergIrrCounterMatrix θ = !![0, 1 + 2 / (2 * θ - 1); 0, 0] := by rfl

/-- `Real.sqrt 2 / 4` is irrational and lies in `(0, 1/2)`. -/
theorem irrational_sqrt_two_div_four :
    Irrational (Real.sqrt 2 / 4) ∧ Real.sqrt 2 / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨fun ⟨q, hq⟩ ↦ irrational_sqrt_two ⟨4 * q, by push_cast; linarith⟩, ?_⟩
  have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by positivity, by linarith⟩

/-- Erratum 2, Counterexample 2 (Remark 4.2, L632): for irrational `θ = √2 / 4 ∈ (0, 1/2)`,
`hessenbergIrrCounterMatrix θ` lies in `H_2^-` but not in `H_0 + R_2^H`. -/
theorem hessenbergIrrCounterMatrix_mem_minus_not_mem_principal :
    let θ : ℝ := Real.sqrt 2 / 4
    let q := Complex.exp (2 * Real.pi * Complex.I * θ)
    hessenbergIrrCounterMatrix θ ∈ hessenbergMinusExponents 2 q ∧
      hessenbergIrrCounterMatrix θ ∉
        {hessenbergBaseH0 2 + R | R ∈ hessenbergPreserverSubmodule 2} := by
  dsimp only; set θ : ℝ := Real.sqrt 2 / 4
  have hθ_lt : θ < 1 / 2 := irrational_sqrt_two_div_four.2.2
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨irrational_sqrt_two_div_four.2.1, hθ_lt.trans (by norm_num)⟩
  have hθne : 2 * θ - 1 ≠ 0 := by linarith
  refine ⟨(mem_hessenbergMinus_two_iff hθ hθ_lt.ne (2 / (2 * θ - 1))).mpr ⟨1, by
    rw [show θ - 1 / 2 = (2 * θ - 1) / 2 by ring]; field_simp [hθne]; simp⟩, ?_⟩
  rintro ⟨R, hR, hEq⟩
  have hsw : Equiv.swap (0 : Fin 2) 1 ∈ hessenbergPerms 2 := by rw [hessenbergPerms_two_eq]; simp
  have htr := congrArg (σTrace (Equiv.swap (0 : Fin 2) 1)) hEq
  rw [σTrace_add, σTrace_hessenbergBaseH0 hsw, (mem_hessenbergPreserverSubmodule_iff.mp hR) _ hsw,
    add_zero, show σTrace (Equiv.swap 0 1) (hessenbergIrrCounterMatrix θ) = 1 + 2 / (2 * θ - 1)
      by simp [σTrace_def, hessenbergIrrCounterMatrix, Fin.sum_univ_two],
    invLength_fin_two_swap] at htr
  exact absurd (by linarith : 2 / (2 * θ - 1) = 0) (div_ne_zero (by norm_num) hθne)

end ErratumTwo

/-! ### 4. Example 4.3 (`n = 3`), Proposition 4.4 (`n ≥ 6`), and `n = 4` dependency -/

section ExamplesAndThresholds

private lemma hessenbergPerms_three_eq : hessenbergPerms 3 =
    {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2} := by
  ext σ; rw [mem_hessenbergPerms_iff]; revert σ; decide

private lemma mem_hessenbergPerms_three {σ : Equiv.Perm (Fin 3)}
    (h : σ ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3)))) :
    σ ∈ hessenbergPerms 3 := hessenbergPerms_three_eq ▸ h

private lemma fin_three_perm_eval :
    (Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1) ∧ (Equiv.swap (0 : Fin 3) 1 0 = 1 ∧
      Equiv.swap (0 : Fin 3) 1 1 = 0 ∧ Equiv.swap (0 : Fin 3) 1 2 = 2) := by decide

private lemma invLength_fin_three_hessenberg :
    (1 : Equiv.Perm (Fin 3)).invLength = 0 ∧ (Equiv.swap (1 : Fin 3) 2).invLength = 1 ∧
    (Equiv.swap (0 : Fin 3) 1).invLength = 1 ∧
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2).invLength = 2 := by
  refine ⟨Equiv.Perm.invLength_one, ?_, ?_, ?_⟩ <;>
    · rw [Matrix.IsLowerHessenberg.invLength_eq_card_superdiag _
        (fun i ↦ by fin_cases i <;> decide)]; decide

/-- The 5-parameter Hessenberg converter matrix family $C_+$ for $n = 3$ from Example 4.3
(`q-permanent.tex`, `eq:C+`, L639--643), indexed by `(k₁, k₂, k₃, k₄)` corresponding to
`σ ∈ {(0 1), id, (0 1 2), (1 2)}`. -/
noncomputable def hessenbergThreeMatrix (k₁ k₂ k₃ k₄ : ℤ) (θ a b c d h₁₃ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, b, h₁₃; (k₁ : ℝ) / θ + 1 - b - d, (k₂ : ℝ) / θ - a - d, c;
     (k₃ : ℝ) / θ + 2 - b - c, (k₄ : ℝ) / θ + 1 - a - c, d]

theorem hessenbergThreeMatrix_def (k₁ k₂ k₃ k₄ : ℤ) (θ a b c d h₁₃ : ℝ) :
    hessenbergThreeMatrix k₁ k₂ k₃ k₄ θ a b c d h₁₃ =
      !![a, b, h₁₃; (k₁ : ℝ) / θ + 1 - b - d, (k₂ : ℝ) / θ - a - d, c;
         (k₃ : ℝ) / θ + 2 - b - c, (k₄ : ℝ) / θ + 1 - a - c, d] := by rfl

/-- Evaluation of all four Hessenberg-compatible $\sigma$-traces on `hessenbergThreeMatrix`. -/
theorem σTrace_hessenbergThreeMatrix (k₁ k₂ k₃ k₄ : ℤ) (θ a b c d h₁₃ : ℝ) :
    σTrace 1 (hessenbergThreeMatrix k₁ k₂ k₃ k₄ θ a b c d h₁₃) = (k₂ : ℝ) / θ ∧
    σTrace (Equiv.swap 1 2) (hessenbergThreeMatrix k₁ k₂ k₃ k₄ θ a b c d h₁₃) =
      1 + (k₄ : ℝ) / θ ∧
    σTrace (Equiv.swap 0 1) (hessenbergThreeMatrix k₁ k₂ k₃ k₄ θ a b c d h₁₃) =
      1 + (k₁ : ℝ) / θ ∧
    σTrace (Equiv.swap 0 1 * Equiv.swap 1 2)
        (hessenbergThreeMatrix k₁ k₂ k₃ k₄ θ a b c d h₁₃) = 2 + (k₃ : ℝ) / θ := by
  obtain ⟨hs1, hs2⟩ := fin_three_perm_eval; refine ⟨?_, ?_, ?_, ?_⟩
  · simp [σTrace_def, Fin.sum_univ_three, hessenbergThreeMatrix]; ring
  · simp [σTrace_def, Fin.sum_univ_three, hs1, hessenbergThreeMatrix]; ring
  · simp [σTrace_def, Fin.sum_univ_three, hs2, hessenbergThreeMatrix]; ring
  · simp [σTrace_def, Fin.sum_univ_three, hs1, hs2, hessenbergThreeMatrix]; ring

/-- Example 4.3: for `n = 3`, every integer vector in `hessenbergPerms 3 → ℤ` lies in
`hessenbergCompatLattice 3`. -/
theorem hessenbergCompatLattice_three_eq_top : hessenbergCompatLattice 3 = ⊤ := by
  rw [eq_top_iff]; intro k _; rw [mem_hessenbergCompatLattice_iff]
  let q (σ : Equiv.Perm (Fin 3)) : ℤ := if h : σ ∈ hessenbergPerms 3 then k ⟨σ, h⟩ else 0
  refine ⟨hessenbergThreeMatrix (q (Equiv.swap 0 1)) (q 1) (q (Equiv.swap 0 1 * Equiv.swap 1 2))
    (q (Equiv.swap 1 2)) 1 0 0 0 0 0 - hessenbergBaseH0 3, funext fun ⟨σ, hσm⟩ ↦ ?_⟩
  have htr := σTrace_hessenbergThreeMatrix (q (Equiv.swap 0 1)) (q 1)
    (q (Equiv.swap 0 1 * Equiv.swap 1 2)) (q (Equiv.swap 1 2)) 1 0 0 0 0 0
  obtain ⟨h1, h2, h3, h4⟩ := invLength_fin_three_hessenberg
  have hq : q σ = k ⟨σ, hσm⟩ := by simp only [q, dite_eq_left_of_eq_true (eq_true hσm)]
  rw [hessenbergIncidenceMap_apply, σTrace_sub, σTrace_hessenbergBaseH0 hσm]
  have hmem := hessenbergPerms_three_eq ▸ hσm; simp only [Finset.mem_insert,
    Finset.mem_singleton] at hmem; rcases hmem with rfl | rfl | rfl | rfl <;>
    [rw [htr.1, h1]; rw [htr.2.1, h2]; rw [htr.2.2.1, h3]; rw [htr.2.2.2, h4]] <;> simp [hq]

/-- Example 4.3 (`H_3^+` parameterization, `q-permanent.tex` L639--645): for `θ ∈ (0, 1) \ {1/2}`
and `q = exp (2π i θ)`, `H ∈ hessenbergPlusExponents 3 q` iff `H` has the 5-parameter matrix form
`hessenbergThreeMatrix k₁ k₂ k₃ k₄ (hessenbergFreq θ) a b c d h₁₃`. -/
theorem mem_hessenbergPlusExponents_three_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hθhalf : θ ≠ 1 / 2) {H : Matrix (Fin 3) (Fin 3) ℝ} :
    H ∈ hessenbergPlusExponents 3 (Complex.exp (2 * Real.pi * Complex.I * θ)) ↔
      ∃ k₁ k₂ k₃ k₄ : ℤ, ∃ a b c d h₁₃ : ℝ,
        H = hessenbergThreeMatrix k₁ k₂ k₃ k₄ (hessenbergFreq θ) a b c d h₁₃ := by
  rw [mem_hessenbergPlusExponents_iff_of_norm_eq_one (exp_two_pi_I_norm_eq_one θ)
    (exp_two_pi_I_ne_one_of_mem_Ioo hθ)]
  simp_rw [arg_div_two_pi_exp_eq_freq hθ hθhalf]
  obtain ⟨hs1, hs2⟩ := fin_three_perm_eval; obtain ⟨hinv1, hinv2, hinv3, hinv4⟩ :=
    invLength_fin_three_hessenberg
  constructor
  · rintro ⟨k, _, hk⟩
    have ht1 := hk ⟨Equiv.swap 0 1, mem_hessenbergPerms_three (by simp)⟩
    have ht2 := hk ⟨1, mem_hessenbergPerms_three (by simp)⟩
    have ht3 := hk ⟨Equiv.swap 0 1 * Equiv.swap 1 2, mem_hessenbergPerms_three (by simp)⟩
    have ht4 := hk ⟨Equiv.swap 1 2, mem_hessenbergPerms_three (by simp)⟩
    simp only [hinv1, hinv2, hinv3, hinv4, Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_ofNat,
      σTrace_def, Fin.sum_univ_three, Equiv.Perm.coe_one, Equiv.Perm.mul_apply, id_eq,
      hs1, hs2] at ht1 ht2 ht3 ht4
    refine ⟨k ⟨Equiv.swap 0 1, mem_hessenbergPerms_three (by simp)⟩,
      k ⟨1, mem_hessenbergPerms_three (by simp)⟩,
      k ⟨Equiv.swap 0 1 * Equiv.swap 1 2, mem_hessenbergPerms_three (by simp)⟩,
      k ⟨Equiv.swap 1 2, mem_hessenbergPerms_three (by simp)⟩, H 0 0, H 0 1, H 1 2, H 2 2, H 0 2,
      ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-hessenbergFreq_apply, hessenbergThreeMatrix] <;> linarith
  · rintro ⟨k₁, k₂, k₃, k₄, a, b, c, d, h₁₃, rfl⟩
    let k : hessenbergPerms 3 → ℤ := fun σ ↦ if σ.1 0 = 0 then (if σ.1 1 = 1 then k₂ else k₄)
      else (if σ.1 2 = 2 then k₁ else k₃)
    refine ⟨k, hessenbergCompatLattice_three_eq_top ▸ AddSubgroup.mem_top _, fun ⟨σ, hσm⟩ ↦ ?_⟩
    have htr := σTrace_hessenbergThreeMatrix k₁ k₂ k₃ k₄ (hessenbergFreq θ) a b c d h₁₃
    have hmem := hessenbergPerms_three_eq ▸ hσm; simp only [Finset.mem_insert,
      Finset.mem_singleton] at hmem; rcases hmem with rfl | rfl | rfl | rfl
    · simp [-hessenbergFreq_apply, k, htr.1, hinv1]
    · simp [-hessenbergFreq_apply, k, hs1.1, hs1.2.1, htr.2.1, hinv2]
    · simp [-hessenbergFreq_apply, k, hs2.1, hs2.2.2, htr.2.2.1, hinv3]
    · simp [-hessenbergFreq_apply, k, hs1.2.2, hs2.1, hs1.1, htr.2.2.2, hinv4]

/-- Example 4.3 (`H_3^+ ∩ H_3^-`, `q-permanent.tex` L644--646): `H ∈ H_3^+ ∩ H_3^-` iff `H` has
the 5-parameter form `hessenbergThreeMatrix` with `(kᵢ : ℝ) / hessenbergFreq θ = 2 * mᵢ` for
integers `m₁, m₂, m₃, m₄`. -/
theorem mem_hessenbergPlus_inter_hessenbergMinus_three_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθhalf : θ ≠ 1 / 2) {H : Matrix (Fin 3) (Fin 3) ℝ} :
    let q := Complex.exp (2 * Real.pi * Complex.I * θ)
    H ∈ hessenbergMinusExponents 3 q ∩ hessenbergPlusExponents 3 q ↔
      ∃ k₁ k₂ k₃ k₄ m₁ m₂ m₃ m₄ : ℤ, ∃ a b c d h₁₃ : ℝ,
        H = hessenbergThreeMatrix k₁ k₂ k₃ k₄ (hessenbergFreq θ) a b c d h₁₃ ∧
          (k₁ : ℝ) / hessenbergFreq θ = 2 * (m₁ : ℝ) ∧
          (k₂ : ℝ) / hessenbergFreq θ = 2 * (m₂ : ℝ) ∧
          (k₃ : ℝ) / hessenbergFreq θ = 2 * (m₃ : ℝ) ∧
          (k₄ : ℝ) / hessenbergFreq θ = 2 * (m₄ : ℝ) := by
  dsimp only; rw [hessenbergMinus_inter_hessenbergPlus_eq (Complex.exp_ne_zero _),
    Set.mem_ofPred_eq, mem_hessenbergPlusExponents_three_iff hθ hθhalf]
  obtain ⟨hinv1, hinv2, hinv3, hinv4⟩ := invLength_fin_three_hessenberg; constructor
  · rintro ⟨⟨k₁, k₂, k₃, k₄, a, b, c, d, h₁₃, rfl⟩, heven⟩
    have htr := σTrace_hessenbergThreeMatrix k₁ k₂ k₃ k₄ (hessenbergFreq θ) a b c d h₁₃
    obtain ⟨m₁, hm₁⟩ := heven (Equiv.swap 0 1) (mem_hessenbergPerms_three (by simp))
    obtain ⟨m₂, hm₂⟩ := heven 1 (mem_hessenbergPerms_three (by simp))
    obtain ⟨m₃, hm₃⟩ := heven (Equiv.swap 0 1 * Equiv.swap 1 2)
      (mem_hessenbergPerms_three (by simp))
    obtain ⟨m₄, hm₄⟩ := heven (Equiv.swap 1 2) (mem_hessenbergPerms_three (by simp))
    refine ⟨k₁, k₂, k₃, k₄, m₁, m₂, m₃, m₄, a, b, c, d, h₁₃, rfl,
      by rw [htr.2.2.1, hinv3, Nat.cast_one] at hm₁; linarith,
      by rw [htr.1, hinv1, Nat.cast_zero] at hm₂; linarith,
      by rw [htr.2.2.2, hinv4, Nat.cast_ofNat] at hm₃; linarith,
      by rw [htr.2.1, hinv2, Nat.cast_one] at hm₄; linarith⟩
  · rintro ⟨k₁, k₂, k₃, k₄, m₁, m₂, m₃, m₄, a, b, c, d, h₁₃, rfl, hm₁, hm₂, hm₃, hm₄⟩
    refine ⟨⟨k₁, k₂, k₃, k₄, a, b, c, d, h₁₃, rfl⟩, fun σ hσ ↦ ?_⟩
    have htr := σTrace_hessenbergThreeMatrix k₁ k₂ k₃ k₄ (hessenbergFreq θ) a b c d h₁₃
    have hmem := hessenbergPerms_three_eq ▸ hσ; simp only [Finset.mem_insert,
      Finset.mem_singleton] at hmem; rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨m₂, by rw [htr.1, hinv1, Nat.cast_zero, sub_zero, hm₂]⟩
    · exact ⟨m₄, by rw [htr.2.1, hinv2, Nat.cast_one, add_sub_cancel_left, hm₄]⟩
    · exact ⟨m₁, by rw [htr.2.2.1, hinv3, Nat.cast_one, add_sub_cancel_left, hm₁]⟩
    · exact ⟨m₃, by rw [htr.2.2.2, hinv4, Nat.cast_ofNat, add_sub_cancel_left, hm₃]⟩

/-- Exact dimension of `LinearMap.range (hessenbergIncidenceMap n)` for all `n : ℕ`. -/
theorem finrank_range_hessenbergIncidenceMap (n : ℕ) :
    Module.finrank ℝ (LinearMap.range (hessenbergIncidenceMap n)) =
      n ^ 2 - (2 * n - 2) - (n - 1).choose 2 := by
  have hnull := (hessenbergIncidenceMap n).finrank_range_add_finrank_ker
  rw [ker_hessenbergIncidenceMap, finrank_hessenbergPreserverSubmodule,
    show Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n ^ 2 by
      simp [Module.finrank_matrix, Fintype.card_fin, sq]] at hnull; omega

/-- Proposition 4.4 (rank bound): `Module.finrank ℝ (LinearMap.range (hessenbergIncidenceMap n))`
is at most `n ^ 2 - (n - 1).choose 2`. -/
theorem finrank_range_hessenbergIncidenceMap_le (n : ℕ) :
    Module.finrank ℝ (LinearMap.range (hessenbergIncidenceMap n)) ≤
      n ^ 2 - (n - 1).choose 2 := by
  have := finrank_range_hessenbergIncidenceMap n; omega

/-- Proposition 4.4 (combinatorial inequality, `q-permanent.tex` L651): for all `n ≥ 6`,
`n ^ 2 - (n - 1).choose 2 < 2 ^ (n - 1)`. -/
theorem hessenberg_dim_lt_two_pow {n : ℕ} (hn : 6 ≤ n) :
    n ^ 2 - (n - 1).choose 2 < 2 ^ (n - 1) := by
  have hlin (m : ℕ) (hm : 5 ≤ m) : m + 3 ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide | succ k _ ih => rw [pow_succ' 2 k]; omega
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hle : m.choose 2 ≤ (m + 1) ^ 2 := by
      rw [Nat.choose_two_right, sq]; exact (Nat.div_le_self _ 2).trans
        (Nat.mul_le_mul (by omega) (by omega))
    have hm5 := hlin m (by omega); simp only [Nat.add_sub_cancel] at ih ⊢
    rw [hch, pow_succ' 2 m]
    have hsq : ((m : ℤ) + 2) ^ 2 = ((m : ℤ) + 1) ^ 2 + 2 * m + 3 := by ring
    zify [hle, show m.choose 2 + m ≤ (m + 2) ^ 2 by nlinarith] at ih hm5 ⊢; linarith

/-- Proposition 4.4 (`q-permanent.tex`, L648--651): for all `n ≥ 6`, `hessenbergCompatLattice n`
is a proper subgroup of `hessenbergPerms n → ℤ`. -/
theorem hessenbergCompatLattice_ne_top {n : ℕ} (hn : 6 ≤ n) :
    hessenbergCompatLattice n ≠ ⊤ := fun htop ↦ by
  have hsurj : LinearMap.range (hessenbergIncidenceMap n) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    rw [show y = ∑ σ : hessenbergPerms n, y σ • Pi.single σ (1 : ℝ) by
      ext τ; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
    convert mem_hessenbergCompatLattice_iff.mp (htop ▸ AddSubgroup.mem_top
      (Pi.single σ (1 : ℤ))) using 1; ext τ; by_cases h : τ = σ <;> simp [h]
  have hfin : Module.finrank ℝ (LinearMap.range (hessenbergIncidenceMap n)) = 2 ^ (n - 1) := by
    rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe, card_hessenbergPerms (by omega)]
  have := finrank_range_hessenbergIncidenceMap_le n; have := hessenberg_dim_lt_two_pow hn; omega

/-- Proposition 4.4 (existential form): for all `n ≥ 6`, there exists an integer vector
`k : hessenbergPerms n → ℤ` outside `hessenbergCompatLattice n`. -/
theorem exists_not_mem_hessenbergCompatLattice {n : ℕ} (hn : 6 ≤ n) :
    ∃ k : hessenbergPerms n → ℤ, k ∉ hessenbergCompatLattice n := by
  by_contra hno; push Not at hno
  exact hessenbergCompatLattice_ne_top hn (eq_top_iff.mpr fun k _ ↦ hno k)

/-- Explicit `n = 4` permutation dependency (`q-permanent.tex`, L654--662):
`π₁ = 1`, `π₂ = (0 1)(2 3)`, `π₃ = (0 1)`, `π₄ = (2 3)` all lie in `hessenbergPerms 4`,
satisfy `P_{π₁} + P_{π₂} = P_{π₃} + P_{π₄}` and `σTrace` linear relation, and force
`k π₁ + k π₂ - k π₃ - k π₄ = 0` for every `k ∈ hessenbergCompatLattice 4`. -/
theorem hessenberg_four_dependency :
    let π₁ : Equiv.Perm (Fin 4) := 1
    let π₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let π₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let π₄ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    ∃ (h₁ : π₁ ∈ hessenbergPerms 4) (h₂ : π₂ ∈ hessenbergPerms 4)
      (h₃ : π₃ ∈ hessenbergPerms 4) (h₄ : π₄ ∈ hessenbergPerms 4),
      π₁.invLength = 0 ∧ π₂.invLength = 2 ∧ π₃.invLength = 1 ∧ π₄.invLength = 1 ∧
      π₁.permMatrix ℝ + π₂.permMatrix ℝ = π₃.permMatrix ℝ + π₄.permMatrix ℝ ∧
      (∀ H : Matrix (Fin 4) (Fin 4) ℝ,
        σTrace π₁ H + σTrace π₂ H - σTrace π₃ H - σTrace π₄ H = 0) ∧
      (∀ k ∈ hessenbergCompatLattice 4,
        k ⟨π₁, h₁⟩ + k ⟨π₂, h₂⟩ - k ⟨π₃, h₃⟩ - k ⟨π₄, h₄⟩ = 0) := by
  let π₁ : Equiv.Perm (Fin 4) := 1; let π₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let π₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1; let π₄ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have ⟨h₁, h₂, h₃, h₄⟩ : π₁ ∈ hessenbergPerms 4 ∧ π₂ ∈ hessenbergPerms 4 ∧
      π₃ ∈ hessenbergPerms 4 ∧ π₄ ∈ hessenbergPerms 4 := by
    simp only [mem_hessenbergPerms_iff]; refine ⟨by decide, by decide, by decide, by decide⟩
  have hv : (π₂ 0 = 1 ∧ π₂ 1 = 0 ∧ π₂ 2 = 3 ∧ π₂ 3 = 2) ∧ (π₃ 0 = 1 ∧ π₃ 1 = 0 ∧
      π₃ 2 = 2 ∧ π₃ 3 = 3) ∧ (π₄ 0 = 0 ∧ π₄ 1 = 1 ∧ π₄ 2 = 3 ∧ π₄ 3 = 2) := by decide
  have hσ_rel (H : Matrix (Fin 4) (Fin 4) ℝ) :
      σTrace π₁ H + σTrace π₂ H - σTrace π₃ H - σTrace π₄ H = 0 := by
    simp only [σTrace_def, Fin.sum_univ_four, π₁, Equiv.Perm.coe_one, id_eq, hv]; ring
  have hinv {π : Equiv.Perm (Fin 4)} (h : π ∈ hessenbergPerms 4) :
      π.invLength = (Finset.univ.filter fun i : Fin 4 ↦ (π i : ℕ) = i + 1).card :=
    Matrix.IsLowerHessenberg.invLength_eq_card_superdiag _ (mem_hessenbergPerms_iff.mp h)
  refine ⟨h₁, h₂, h₃, h₄, Equiv.Perm.invLength_one, (hinv h₂).trans (by decide),
    (hinv h₃).trans (by decide), (hinv h₄).trans (by decide), ?_, hσ_rel, fun k hk ↦ ?_⟩
  · have hnat : π₁.permMatrix ℕ + π₂.permMatrix ℕ = π₃.permMatrix ℕ + π₄.permMatrix ℕ := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hcast (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
        π.permMatrix ℝ i j = ((π.permMatrix ℕ i j : ℕ) : ℝ) := by
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      split_ifs <;> simp
    ext i j; simp only [Matrix.add_apply, hcast]; exact_mod_cast congrFun (congrFun hnat i) j
  · obtain ⟨H, hH⟩ := mem_hessenbergCompatLattice_iff.mp hk; have htr := congrFun hH
    exact_mod_cast show ((k ⟨π₁, h₁⟩ : ℤ) : ℝ) + k ⟨π₂, h₂⟩ - k ⟨π₃, h₃⟩ - k ⟨π₄, h₄⟩ = 0 from
      by rw [← htr ⟨π₁, h₁⟩, ← htr ⟨π₂, h₂⟩, ← htr ⟨π₃, h₃⟩, ← htr ⟨π₄, h₄⟩]; exact hσ_rel H

end ExamplesAndThresholds

end Papers.arxiv_2605_24349
