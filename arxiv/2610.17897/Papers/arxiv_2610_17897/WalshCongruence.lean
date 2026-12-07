module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueying Lou, Youle Xu, Qichun Wang, "The
   Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116", arXiv:2610.17897 (v2),
   https://arxiv.org/abs/2610.17897v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17897.BasisNormalization

/-!
# Walsh Spectrum Congruences and the Associated Quadratic Form $Q$

This module formalizes Subsection 3.1 (lines 135–222, Lemma 1, Proposition 1, Equation (2),
Table 1, and spectrum counts $h_i$) of arXiv:2610.17897v2 under standard Lean axioms:

* Lemma 1 (`xor_sum_mod_four`): integer XOR expansion modulo $4$,
* Proposition 1 (`IsNormalized118Pair` and `exists_isNormalized118Pair_of_nonlinearity_118`):
  existence of a normalized pair $(g, Q) \in B_8 \times B_7$ with $Q$ quadratic, $Q(0) = 0$,
  and $W_g(a, c) \equiv 4 c + 8 Q(a) \pmod{16}$,
* Table 1 membership bounds on $W_g(a, 0)$ and $W_g(a, 1)$ when $\mathrm{nl}(g) = 118$,
* Spectrum counts $h_i$ (`walshCount`), `walshCount_zero_eq_card_snoc_zero`,
  `one_le_walshCount_zero`, `walshCount_one_eq_card_snoc_one`, and `walshCount_two_eq_hammingNorm`.

## Main declarations

* `Papers.arxiv_2610_17897.xor_sum_mod_four`.
* `Papers.arxiv_2610_17897.IsNormalized118Pair`,
  `Papers.arxiv_2610_17897.isNormalized118Pair_def`,
  `Papers.arxiv_2610_17897.isNormalized118Pair_iff`,
  `Papers.arxiv_2610_17897.exists_isNormalized118Pair_of_nonlinearity_118`.
* `Papers.arxiv_2610_17897.abs_walshTransform_le_twenty_of_isNormalized118Pair`,
  `Papers.arxiv_2610_17897.walshTransform_snoc_zero_mem_of_quad_eq_zero`,
  `Papers.arxiv_2610_17897.walshTransform_snoc_one_mem_of_quad_eq_zero`,
  `Papers.arxiv_2610_17897.walshTransform_snoc_zero_mem_of_quad_eq_one`,
  `Papers.arxiv_2610_17897.walshTransform_snoc_one_mem_of_quad_eq_one`.
* `Papers.arxiv_2610_17897.walshCount`, `Papers.arxiv_2610_17897.walshCount_def`,
  `Papers.arxiv_2610_17897.card_filter_fin8_snoc`,
  `Papers.arxiv_2610_17897.walshCount_zero_eq_card_snoc_zero`,
  `Papers.arxiv_2610_17897.one_le_walshCount_zero`,
  `Papers.arxiv_2610_17897.walshCount_one_eq_card_snoc_one`,
  `Papers.arxiv_2610_17897.walshCount_two_eq_hammingNorm`.

## Source correspondence

* Section 3.1 (lines 135–222, Lemma 1, Proposition 1, Equation (2), Table 1) of
  `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Lemma 1: XOR sum modulo 4 -/

private lemma zmod2_add_val_modEq_four (a b : ZMod 2) :
    ((a + b).val : ℤ) ≡
      (a.val : ℤ) + (b.val : ℤ) + 2 * ((a.val : ℤ) * (b.val : ℤ)) [ZMOD 4] := by
  fin_cases a <;> fin_cases b <;> decide

/-- For any vector $t \in \mathbb{F}_2^n$, the integer value of its XOR sum $\bigoplus_{i=1}^n t_i$
satisfies
$\big(\bigoplus_{i=1}^n t_i\big) \equiv \sum_{i=1}^n t_i + 2 \sum_{1 \le i < j \le n} t_i t_j
\pmod{4}$. -/
theorem xor_sum_mod_four {n : ℕ} (t : Fin n → ZMod 2) :
    ((∑ i : Fin n, t i).val : ℤ) ≡
      (∑ i : Fin n, (t i).val : ℤ) +
        2 * (∑ i : Fin n, ∑ j : Fin n,
          if i < j then ((t i).val : ℤ) * ((t j).val : ℤ) else 0) [ZMOD 4] := by
  induction n with
  | zero => simp [Int.ModEq]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦ ((t i).val : ℤ))]
    let S : ZMod 2 := ∑ i : Fin n, t (Fin.castSucc i)
    let a : ZMod 2 := t (Fin.last n)
    have hstep := zmod2_add_val_modEq_four S a
    have hmod2 : (S.val : ℤ) ≡ (∑ i : Fin n, ((t (Fin.castSucc i)).val : ℤ)) [ZMOD 2] :=
      (sum_zmod2_val_modEq_two Finset.univ (fun i : Fin n ↦ t (Fin.castSucc i))).symm
    have hpair :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i < j then ((t i).val : ℤ) * ((t j).val : ℤ) else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i < j then ((t (Fin.castSucc i)).val : ℤ) * ((t (Fin.castSucc j)).val : ℤ) else 0) +
        (∑ i : Fin n, ((t (Fin.castSucc i)).val : ℤ)) * (a.val : ℤ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (n + 1),
          if Fin.last n < j then ((t (Fin.last n)).val : ℤ) * ((t j).val : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (Fin.le_last j)))
      rw [hlast, add_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, a]
    rw [hpair]
    have hih := ih (fun i : Fin n ↦ t (Fin.castSucc i))
    change (S.val : ℤ) ≡ _ [ZMOD 4] at hih
    change ((S + a).val : ℤ) ≡
      (∑ i : Fin n, ((t i.castSucc).val : ℤ)) + (a.val : ℤ) +
        2 * ((∑ i : Fin n, ∑ j : Fin n,
          if i < j then ((t i.castSucc).val : ℤ) * ((t j.castSucc).val : ℤ) else 0) +
          (∑ i : Fin n, ((t i.castSucc).val : ℤ)) * (a.val : ℤ)) [ZMOD 4]
    have h1 : (1 : ZMod 2).val = 1 := by decide
    rcases zmod2_eq_zero_or_one a with ha | ha <;>
      · rw [ha] at hstep ⊢
        simp only [ZMod.val_zero, h1, Nat.cast_zero, Nat.cast_one,
          mul_zero, mul_one, add_zero] at hstep ⊢
        rw [Int.ModEq] at hstep hmod2 hih ⊢
        omega

/-! ### 2. Proposition 1: Normalized pair $(g, Q)$ and Equation (2) modulo 16 -/

/-- Predicate packaging a normalized balanced Boolean function $g \in B_8$ of nonlinearity $118$
together with its associated $7$-variable quadratic Boolean function $Q \in B_7$ satisfying
$\mathrm{suppSum}(g) = e_8$, $Q(0) = 0$, and
$W_g(a, c) \equiv 4 c + 8 Q(a) \pmod{16}$ for all $(a, c) \in \mathbb{F}_2^7 \times \mathbb{F}_2$.
-/
def IsNormalized118Pair (g : BoolFun 8) (Q : BoolFun 7) : Prop :=
  BooleanFunction.IsZModBalanced g ∧
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 g = 118 ∧
    suppSum g = e8Vec ∧
    IsQuadraticBoolFun Q ∧ Q 0 = 0 ∧
    ∀ (a : Fin 7 → ZMod 2) (c : ZMod 2),
      walshTransform g (Fin.snoc a c) ≡
        4 * (c.val : ℤ) + 8 * ((Q a).val : ℤ) [ZMOD 16]

/-- Definitional formula for `IsNormalized118Pair`. -/
theorem isNormalized118Pair_def (g : BoolFun 8) (Q : BoolFun 7) :
    IsNormalized118Pair g Q =
      (BooleanFunction.IsZModBalanced g ∧
        ReedMuller.reedMullerNonlinearity (ZMod 2) 1 g = 118 ∧
        suppSum g = e8Vec ∧
        IsQuadraticBoolFun Q ∧ Q 0 = 0 ∧
        ∀ (a : Fin 7 → ZMod 2) (c : ZMod 2),
          walshTransform g (Fin.snoc a c) ≡
            4 * (c.val : ℤ) + 8 * ((Q a).val : ℤ) [ZMOD 16]) := by rfl

/-- Unfolding equivalence for `IsNormalized118Pair`. -/
@[simp, grind =] theorem isNormalized118Pair_iff (g : BoolFun 8) (Q : BoolFun 7) :
    IsNormalized118Pair g Q ↔
      BooleanFunction.IsZModBalanced g ∧
        ReedMuller.reedMullerNonlinearity (ZMod 2) 1 g = 118 ∧
        suppSum g = e8Vec ∧
        IsQuadraticBoolFun Q ∧ Q 0 = 0 ∧
        ∀ (a : Fin 7 → ZMod 2) (c : ZMod 2),
          walshTransform g (Fin.snoc a c) ≡
            4 * (c.val : ℤ) + 8 * ((Q a).val : ℤ) [ZMOD 16] := by rfl

private lemma zmod2_mul_val (a b : ZMod 2) :
    ((a * b).val : ℤ) = (a.val : ℤ) * (b.val : ℤ) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma eight_mul_int_modEq_sixteen (m : ℤ) :
    8 * m ≡ 8 * (((m : ZMod 2).val : ℤ)) [ZMOD 16] := by
  rw [show ((m : ZMod 2).val : ℤ) = m % 2 by simpa using (ZMod.val_intCast (n := 2) m),
    Int.ModEq]
  omega

private lemma eight_mul_zmod2_add_modEq_sixteen (a b : ZMod 2) :
    8 * (a.val : ℤ) + 8 * (b.val : ℤ) ≡ 8 * ((a + b).val : ℤ) [ZMOD 16] := by
  fin_cases a <;> fin_cases b <;> decide

private lemma int_modEq_sum {α : Type*} {n : ℤ} (s : Finset α) {f g : α → ℤ}
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD n]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma eight_mul_sum_zmod2_modEq_sixteen {α : Type*} (s : Finset α) (h : α → ZMod 2) :
    (∑ x ∈ s, 8 * ((h x).val : ℤ)) ≡ 8 * ((∑ x ∈ s, h x).val : ℤ) [ZMOD 16] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ih.add_left (8 * ((h a).val : ℤ))).trans
      (eight_mul_zmod2_add_modEq_sixteen (h a) (∑ x ∈ s, h x))

private lemma walshTransform_mod_sixteen_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) (ω : Fin 8 → ZMod 2) :
    walshTransform f ω ≡
      4 * (∑ i : Fin 8, (∑ x ∈ boolSupp f, ((x i).val : ℤ)) * ((ω i).val : ℤ)) +
        8 * (∑ i : Fin 8, ∑ j : Fin 8,
          if i < j then
            (∑ x ∈ boolSupp f, ((x i).val : ℤ) * ((x j).val : ℤ)) *
              (((ω i).val : ℤ) * ((ω j).val : ℤ))
          else 0) [ZMOD 16] := by
  by_cases hω : ω = 0
  · subst hω
    rw [(isZModBalanced_iff_walshTransform_zero f).mp hf]
    simp [Int.ModEq]
  · rw [walshTransform_eq_neg_256_add_four_mul_sum_val hf hω]
    have hdrop : -256 + 4 * ∑ x ∈ boolSupp f, ((dotProduct ω x).val : ℤ) ≡
        ∑ x ∈ boolSupp f, 4 * ((dotProduct ω x).val : ℤ) [ZMOD 16] := by
      rw [← Finset.mul_sum, Int.ModEq]; omega
    refine hdrop.trans ?_
    have hterm : ∀ x ∈ boolSupp f,
        4 * ((dotProduct ω x).val : ℤ) ≡
          4 * (∑ i : Fin 8, ((ω i).val : ℤ) * ((x i).val : ℤ)) +
            8 * (∑ i : Fin 8, ∑ j : Fin 8,
              if i < j then
                (((ω i).val : ℤ) * ((x i).val : ℤ)) * (((ω j).val : ℤ) * ((x j).val : ℤ))
              else 0) [ZMOD 16] := by
      intro x _
      have hxor := xor_sum_mod_four (fun i : Fin 8 ↦ ω i * x i)
      simp_rw [zmod2_mul_val] at hxor
      change ((dotProduct ω x).val : ℤ) ≡ _ [ZMOD 4] at hxor
      rw [Int.ModEq] at hxor ⊢
      omega
    have hsum := int_modEq_sum (boolSupp f) hterm
    rw [Finset.sum_add_distrib] at hsum
    simp_rw [← Finset.mul_sum] at hsum
    have h1 : (∑ x ∈ boolSupp f, ∑ i : Fin 8, ((ω i).val : ℤ) * ((x i).val : ℤ)) =
        ∑ i : Fin 8, (∑ x ∈ boolSupp f, ((x i).val : ℤ)) * ((ω i).val : ℤ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have h2 : (∑ x ∈ boolSupp f, ∑ i : Fin 8, ∑ j : Fin 8,
        if i < j then (((ω i).val : ℤ) * ((x i).val : ℤ)) * (((ω j).val : ℤ) * ((x j).val : ℤ))
        else 0) =
      ∑ i : Fin 8, ∑ j : Fin 8,
        if i < j then (∑ x ∈ boolSupp f, ((x i).val : ℤ) * ((x j).val : ℤ)) *
          (((ω i).val : ℤ) * ((ω j).val : ℤ))
        else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      · simp [hij]
    rw [← Finset.mul_sum]
    rwa [h1, h2] at hsum

private lemma isQuadraticBoolFun_quadForm {n : ℕ} (d : Fin n → ZMod 2)
    (M : Fin n → Fin n → ZMod 2) :
    IsQuadraticBoolFun (fun a : Fin n → ZMod 2 ↦
      (∑ i : Fin n, d i * a i) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then M i j * (a i * a j) else 0) := by
  rw [isQuadraticBoolFun_iff_mem_reedMullerCode]
  have hfun : (fun a : Fin n → ZMod 2 ↦
      (∑ i : Fin n, d i * a i) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then M i j * (a i * a j) else 0) =
      (∑ i : Fin n, fun a : Fin n → ZMod 2 ↦ d i * a i) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then fun a : Fin n → ZMod 2 ↦ M i j * (a i * a j) else 0 := by
    ext a
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  rw [hfun]
  refine Submodule.add_mem _ ?_ ?_
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← isQuadraticBoolFun_iff_mem_reedMullerCode, isQuadraticBoolFun_iff]
    have hlin : IsAffineBoolFun (fun a : Fin n → ZMod 2 ↦ d i * a i) :=
      (isAffineBoolFun_iff_exists_dotProduct_add_const _).mpr ⟨Pi.single i (d i), 0, by simp⟩
    exact ((isAffineBoolFun_iff _).mp hlin).trans (by omega)
  · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      rw [show (fun a : Fin n → ZMod 2 ↦ M i j * (a i * a j)) =
          M i j • (fun a : Fin n → ZMod 2 ↦ a i * a j) by ext a; simp]
      refine Submodule.smul_mem _ (M i j) ?_
      let e : Fin n → ℕ := fun k ↦ if k = i then 1 else if k = j then 1 else 0
      have he_ne : ∀ k ∉ ({i, j} : Finset (Fin n)), e k = 0 := fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [e, hk.1, hk.2]
      have hmon : (fun a : Fin n → ZMod 2 ↦ a i * a j) = TauCeti.monomialFun (ZMod 2) e := by
        ext a; rw [TauCeti.monomialFun_apply]
        rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
          (fun k _ hk ↦ by simp [he_ne k hk]), Finset.prod_pair hij.ne]
        simp [e]
      rw [hmon, TauCeti.reedMullerCode_def]
      refine Submodule.subset_span ⟨e, ?_, rfl⟩
      rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff,
        show Fintype.card (ZMod 2) = 2 from rfl]
      refine ⟨fun k ↦ by dsimp only [e]; split_ifs <;> omega, ?_⟩
      have hsum : (∑ k : Fin n, e k) = 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
          (fun k _ hk ↦ he_ne k hk), Finset.sum_pair hij.ne]
        simp [e]
      exact_mod_cast hsum.le
    · simp only [hij, ↓reduceIte]
      exact Submodule.zero_mem _

private lemma walshTransform_comp_add_right {n : ℕ} (f : BoolFun n) (d ω : Fin n → ZMod 2) :
    walshTransform (fun x ↦ f (x + d)) ω =
      zmod2SignInt (dotProduct ω d) * walshTransform f ω := by
  rw [walshTransform_def, walshTransform_def, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight d)
    (fun y ↦ zmod2SignInt (dotProduct ω d) * zmod2SignInt (f y + dotProduct ω y))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change zmod2SignInt (f (x + d) + dotProduct ω x) =
    zmod2SignInt (dotProduct ω d) * zmod2SignInt (f (x + d) + dotProduct ω (x + d))
  rw [← zmod2SignInt_add, dotProduct_add]
  congr 1
  calc
    f (x + d) + dotProduct ω x
      = f (x + d) + dotProduct ω x + (2 : ZMod 2) * dotProduct ω d := by
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
    _ = dotProduct ω d + (f (x + d) + (dotProduct ω x + dotProduct ω d)) := by ring

private lemma suppSum_comp_add_right_of_even_hammingNorm {n : ℕ} (f : BoolFun n)
    (hf : Even (hammingNorm f)) (d : Fin n → ZMod 2) :
    suppSum (fun x ↦ f (x + d)) = suppSum f := by
  have hcomp : (fun x ↦ f (x + d)) = f ∘ Equiv.addRight d := rfl
  rw [hcomp, suppSum_def, boolSupp_comp_equiv, Finset.sum_map]
  have hsymm : ∀ x : Fin n → ZMod 2, (Equiv.addRight d).symm x = x + d := fun x ↦ by
    apply (Equiv.addRight d).injective
    simp [vec_add_cancel_right]
  simp_rw [Equiv.coe_toEmbedding, hsymm]
  rw [Finset.sum_add_distrib, ← suppSum_def, Finset.sum_const, card_boolSupp_eq_hammingNorm]
  obtain ⟨k, hk⟩ := hf
  ext i
  simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hk]
  rw [show ((k + k : ℕ) : ZMod 2) = 0 by rw [Nat.cast_add, zmod2_add_self], zero_mul, add_zero]

private lemma translate_walsh_mod_sixteen_step (c q u t : ZMod 2) (w : ℤ)
    (hw : w ≡ 4 * (c.val : ℤ) + 8 * ((q + c * (u + t)).val : ℤ) [ZMOD 16]) :
    zmod2SignInt (u + c * t) * w ≡ 4 * (c.val : ℤ) + 8 * (q.val : ℤ) [ZMOD 16] := by
  refine (hw.mul_left (zmod2SignInt (u + c * t))).trans ?_
  rw [zmod2SignInt_def]
  fin_cases c <;> fin_cases q <;> fin_cases u <;> fin_cases t <;> decide

private lemma quad_and_shift_mod_sixteen_of_moments
    (X : Fin 8 → ℤ) (X₂ : Fin 8 → Fin 8 → ℤ)
    (hX_cast : ∀ k : Fin 7, (2 : ℤ) ∣ X (Fin.castSucc k))
    (hX_last : (2 : ℤ) ∣ (X (Fin.last 7) - 1)) :
    ∃ (Q : BoolFun 7) (s : Fin 7 → ZMod 2) (t : ZMod 2),
      IsQuadraticBoolFun Q ∧ Q 0 = 0 ∧
      ∀ (a : Fin 7 → ZMod 2) (c : ZMod 2),
        let ω : Fin 8 → ZMod 2 := Fin.snoc a c
        4 * (∑ i : Fin 8, X i * ((ω i).val : ℤ)) +
          8 * (∑ i : Fin 8, ∑ j : Fin 8,
            if i < j then
              X₂ i j * (((ω i).val : ℤ) * ((ω j).val : ℤ))
            else 0) ≡
          4 * (c.val : ℤ) + 8 * ((Q a + c * (dotProduct a s + t)).val : ℤ) [ZMOD 16] := by
  let dVec : Fin 7 → ZMod 2 := fun k ↦ ((X (Fin.castSucc k) / 2 : ℤ) : ZMod 2)
  let t : ZMod 2 := (((X (Fin.last 7) - 1) / 2 : ℤ) : ZMod 2)
  let M : Fin 7 → Fin 7 → ZMod 2 :=
    fun k l ↦ (X₂ (Fin.castSucc k) (Fin.castSucc l) : ZMod 2)
  let s : Fin 7 → ZMod 2 := fun k ↦ (X₂ (Fin.castSucc k) (Fin.last 7) : ZMod 2)
  let Q : BoolFun 7 := fun a ↦
    (∑ k : Fin 7, dVec k * a k) +
      ∑ k : Fin 7, ∑ l : Fin 7, if k < l then M k l * (a k * a l) else 0
  refine ⟨Q, s, t, isQuadraticBoolFun_quadForm dVec M, by simp [Q], fun a c ↦ ?_⟩
  intro ω
  have hω_cast : ∀ k : Fin 7, ω (Fin.castSucc k) = a k := fun k ↦ by simp [ω]
  have hω_last : ω (Fin.last 7) = c := rfl
  have h1 : 4 * (∑ i : Fin 8, X i * ((ω i).val : ℤ)) ≡
      4 * (c.val : ℤ) + 8 * (((∑ k : Fin 7, dVec k * a k) + c * t).val : ℤ) [ZMOD 16] := by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp_rw [hω_cast, hω_last]
    have hlin_k : ∀ k ∈ (Finset.univ : Finset (Fin 7)),
        4 * (X (Fin.castSucc k) * ((a k).val : ℤ)) ≡
          8 * (((dVec k * a k).val : ℤ)) [ZMOD 16] := by
      intro k _
      rcases hX_cast k with ⟨m, hm⟩
      rw [show 4 * (X (Fin.castSucc k) * ((a k).val : ℤ)) =
        8 * (m * ((a k).val : ℤ)) by rw [hm]; ring]
      have hcast : ((m * ((a k).val : ℤ) : ℤ) : ZMod 2) = dVec k * a k := by
        dsimp only [dVec]
        rw [show X (Fin.castSucc k) / 2 = m by omega]
        push_cast; rw [ZMod.natCast_zmod_val]
      have hmod8 := eight_mul_int_modEq_sixteen (m * ((a k).val : ℤ))
      rwa [hcast] at hmod8
    have hsum_k : 4 * (∑ k : Fin 7, X (Fin.castSucc k) * ((a k).val : ℤ)) ≡
        8 * ((∑ k : Fin 7, dVec k * a k).val : ℤ) [ZMOD 16] := by
      rw [Finset.mul_sum]
      exact (int_modEq_sum Finset.univ hlin_k).trans
        (eight_mul_sum_zmod2_modEq_sixteen Finset.univ (fun k ↦ dVec k * a k))
    rcases hX_last with ⟨mL, hmL⟩
    have hlast_mod : 4 * (X (Fin.last 7) * (c.val : ℤ)) ≡
        4 * (c.val : ℤ) + 8 * (((c * t).val : ℤ)) [ZMOD 16] := by
      rw [show 4 * (X (Fin.last 7) * (c.val : ℤ)) =
        4 * (c.val : ℤ) + 8 * (mL * (c.val : ℤ)) by
          rw [show X (Fin.last 7) = 1 + 2 * mL by omega]; ring]
      have hcast : ((mL * (c.val : ℤ) : ℤ) : ZMod 2) = c * t := by
        dsimp only [t]
        rw [show (X (Fin.last 7) - 1) / 2 = mL by omega]
        push_cast; rw [ZMod.natCast_zmod_val, mul_comm]
      have hmod8 := eight_mul_int_modEq_sixteen (mL * (c.val : ℤ))
      rw [hcast] at hmod8
      exact hmod8.add_left (4 * (c.val : ℤ))
    have hadd := eight_mul_zmod2_add_modEq_sixteen (∑ k : Fin 7, dVec k * a k) (c * t)
    have hcomb := hsum_k.add hlast_mod
    rw [Int.ModEq] at hadd hcomb ⊢; omega
  let S2 : ℤ := ∑ i : Fin 8, ∑ j : Fin 8,
    if i < j then X₂ i j * (((ω i).val : ℤ) * ((ω j).val : ℤ)) else 0
  have h2 : 8 * S2 ≡
      8 * (((∑ k : Fin 7, ∑ l : Fin 7, if k < l then M k l * (a k * a l) else 0) +
        c * dotProduct a s).val : ℤ) [ZMOD 16] := by
    have hmod8 := eight_mul_int_modEq_sixteen S2
    suffices heq : (S2 : ZMod 2) =
        (∑ k : Fin 7, ∑ l : Fin 7, if k < l then M k l * (a k * a l) else 0) +
          c * dotProduct a s by
      rwa [heq] at hmod8
    dsimp only [S2]
    rw [Fin.sum_univ_castSucc]
    have hlast_zero : (∑ j : Fin 8,
        if Fin.last 7 < j then
          X₂ (Fin.last 7) j * (((ω (Fin.last 7)).val : ℤ) * ((ω j).val : ℤ))
        else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (Fin.le_last j)))
    rw [hlast_zero, add_zero]
    have hsplit :
        (∑ k : Fin 7, ∑ j : Fin 8,
          if Fin.castSucc k < j then
            X₂ (Fin.castSucc k) j * (((ω (Fin.castSucc k)).val : ℤ) * ((ω j).val : ℤ))
          else 0) =
        (∑ k : Fin 7, ∑ l : Fin 7,
          if k < l then
            X₂ (Fin.castSucc k) (Fin.castSucc l) * (((a k).val : ℤ) * ((a l).val : ℤ))
          else 0) +
        (∑ k : Fin 7, X₂ (Fin.castSucc k) (Fin.last 7) * (((a k).val : ℤ) * (c.val : ℤ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, hω_cast, hω_last,
        ↓reduceIte]
    rw [hsplit]; push_cast; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k < l
      · simp only [hkl, ↓reduceIte, ZMod.natCast_zmod_val]; rfl
      · simp only [hkl, ↓reduceIte]
    · rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      dsimp only [s]; rw [show Fin.last 7 = (7 : Fin 8) from rfl]; ring
  have hadd := eight_mul_zmod2_add_modEq_sixteen
    ((∑ k : Fin 7, dVec k * a k) + c * t)
    ((∑ k : Fin 7, ∑ l : Fin 7, if k < l then M k l * (a k * a l) else 0) +
      c * dotProduct a s)
  have hrew : ((∑ k : Fin 7, dVec k * a k) + c * t) +
      ((∑ k : Fin 7, ∑ l : Fin 7, if k < l then M k l * (a k * a l) else 0) +
        c * dotProduct a s) =
      Q a + c * (dotProduct a s + t) := by
    dsimp only [Q]; ring
  rw [hrew] at hadd
  have h12 := h1.add h2
  rw [Int.ModEq] at h12 hadd ⊢; omega

/-- If there exists a balanced $8$-variable Boolean function $f \in B_8$ with
$\mathrm{nl}(f) = 118$, then there exist $g \in B_8$ and $Q \in B_7$ satisfying
`IsNormalized118Pair g Q`. -/
theorem exists_isNormalized118Pair_of_nonlinearity_118 {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f)
    (hnl : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 118) :
    ∃ (g : BoolFun 8) (Q : BoolFun 7), IsNormalized118Pair g Q := by
  obtain ⟨f₁, hf₁_bal, hf₁_nl, hf₁_supp⟩ := exists_suppSum_eq_e8Vec_of_nonlinearity_118 hf hnl
  have hX_cast : ∀ k : Fin 7,
      (2 : ℤ) ∣ (∑ x ∈ boolSupp f₁, ((x (Fin.castSucc k)).val : ℤ)) := by
    intro k
    have hmod := sum_zmod2_val_modEq_two (boolSupp f₁) (fun x ↦ x (Fin.castSucc k))
    have hsupp_k : (∑ x ∈ boolSupp f₁, x (Fin.castSucc k)) = 0 := by
      rw [← suppSum_apply, hf₁_supp, e8Vec_def]
      exact Pi.single_eq_of_ne (Fin.castSucc_ne_last k) 1
    rw [hsupp_k, ZMod.val_zero, Int.ofNat_zero] at hmod
    exact Int.modEq_zero_iff_dvd.mp hmod
  have hX_last :
      (2 : ℤ) ∣ ((∑ x ∈ boolSupp f₁, ((x (Fin.last 7)).val : ℤ)) - 1) := by
    have hmod := sum_zmod2_val_modEq_two (boolSupp f₁) (fun x ↦ x (Fin.last 7))
    have hsupp_last : (∑ x ∈ boolSupp f₁, x (Fin.last 7)) = 1 := by
      rw [← suppSum_apply, hf₁_supp, e8Vec_def, Pi.single_eq_same]
    rw [hsupp_last, ZMod.val_one] at hmod
    exact Int.modEq_iff_dvd.mp hmod.symm
  obtain ⟨Q, s, t, hQ_quad, hQ_zero, hQ_cong⟩ :=
    quad_and_shift_mod_sixteen_of_moments
      (fun i ↦ ∑ x ∈ boolSupp f₁, ((x i).val : ℤ))
      (fun i j ↦ ∑ x ∈ boolSupp f₁, ((x i).val : ℤ) * ((x j).val : ℤ))
      hX_cast hX_last
  have hf₁_cong : ∀ (a : Fin 7 → ZMod 2) (c : ZMod 2),
      walshTransform f₁ (Fin.snoc a c) ≡
        4 * (c.val : ℤ) + 8 * ((Q a + c * (dotProduct a s + t)).val : ℤ) [ZMOD 16] :=
    fun a c ↦ (walshTransform_mod_sixteen_of_isZModBalanced_eight hf₁_bal (Fin.snoc a c)).trans
      (hQ_cong a c)
  let d : Fin 8 → ZMod 2 := Fin.snoc s t
  let g : BoolFun 8 := fun x ↦ f₁ (x + d)
  have hg_bal : BooleanFunction.IsZModBalanced g :=
    (isZModBalanced_comp_equiv f₁ (Equiv.addRight d)).mpr hf₁_bal
  have hg_nl : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 g = 118 := by
    have hmax : maxAbsWalsh g = maxAbsWalsh f₁ := by
      rw [maxAbsWalsh_def, maxAbsWalsh_def]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun ω _ ↦ ?_
      change (walshTransform (fun x ↦ f₁ (x + d)) ω).natAbs = (walshTransform f₁ ω).natAbs
      rw [walshTransform_comp_add_right, Int.natAbs_mul]
      have h1 : (zmod2SignInt (dotProduct ω d)).natAbs = 1 := by
        rcases zmod2_eq_zero_or_one (dotProduct ω d) with h | h <;> simp [h]
      rw [h1, one_mul]
    have hrel1 := two_mul_reedMullerNonlinearity_add_maxAbsWalsh g
    have hrel2 := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f₁
    omega
  have hg_supp : suppSum g = e8Vec := by
    have heven : Even (hammingNorm f₁) := by
      have hwt : hammingNorm f₁ = 128 := by
        simpa using (isZModBalanced_iff_hammingNorm (by omega) f₁).mp hf₁_bal
      rw [hwt]; decide
    rw [suppSum_comp_add_right_of_even_hammingNorm f₁ heven d, hf₁_supp]
  refine ⟨g, Q, hg_bal, hg_nl, hg_supp, hQ_quad, hQ_zero, fun a c ↦ ?_⟩
  change walshTransform (fun x ↦ f₁ (x + d)) (Fin.snoc a c) ≡ _ [ZMOD 16]
  rw [walshTransform_comp_add_right, dotProduct_snoc]
  exact translate_walsh_mod_sixteen_step c (Q a) (dotProduct a s) t
    (walshTransform f₁ (Fin.snoc a c)) (hf₁_cong a c)

/-! ### 3. Table 1 Walsh value distribution and spectrum counts $h_i$ -/

/-- Under `IsNormalized118Pair g Q`, every Walsh coefficient of $g$ has absolute value at most
$20$. -/
theorem abs_walshTransform_le_twenty_of_isNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) (ω : Fin 8 → ZMod 2) :
    |walshTransform g ω| ≤ 20 := by
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh g
  have hnl := ((isNormalized118Pair_iff g Q).mp h).2.1
  have hmax : maxAbsWalsh g = 20 := by omega
  have hle : (walshTransform g ω).natAbs ≤ 20 :=
    hmax ▸ natAbs_walshTransform_le_maxAbsWalsh g ω
  rw [← Int.natCast_natAbs]
  exact_mod_cast hle

/-- Under `IsNormalized118Pair g Q`, if $Q(a) = 0$ then
$W_g(a, 0) \in \{-16, 0, 16\}$. -/
theorem walshTransform_snoc_zero_mem_of_quad_eq_zero {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) {a : Fin 7 → ZMod 2} (ha : Q a = 0) :
    walshTransform g (Fin.snoc a 0) ∈ ({-16, 0, 16} : Finset ℤ) := by
  have habs := abs_walshTransform_le_twenty_of_isNormalized118Pair h (Fin.snoc a 0)
  have hmod := ((isNormalized118Pair_iff g Q).mp h).2.2.2.2.2 a 0
  rw [ha, ZMod.val_zero] at hmod
  rw [Int.ModEq] at hmod; rw [abs_le] at habs
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- Under `IsNormalized118Pair g Q`, if $Q(a) = 0$ then
$W_g(a, 1) \in \{-12, 4, 20\}$. -/
theorem walshTransform_snoc_one_mem_of_quad_eq_zero {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) {a : Fin 7 → ZMod 2} (ha : Q a = 0) :
    walshTransform g (Fin.snoc a 1) ∈ ({-12, 4, 20} : Finset ℤ) := by
  have habs := abs_walshTransform_le_twenty_of_isNormalized118Pair h (Fin.snoc a 1)
  have hmod := ((isNormalized118Pair_iff g Q).mp h).2.2.2.2.2 a 1
  rw [ha, ZMod.val_zero, ZMod.val_one] at hmod
  rw [Int.ModEq] at hmod; rw [abs_le] at habs
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- Under `IsNormalized118Pair g Q`, if $Q(a) = 1$ then
$W_g(a, 0) \in \{-8, 8\}$. -/
theorem walshTransform_snoc_zero_mem_of_quad_eq_one {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) {a : Fin 7 → ZMod 2} (ha : Q a = 1) :
    walshTransform g (Fin.snoc a 0) ∈ ({-8, 8} : Finset ℤ) := by
  have habs := abs_walshTransform_le_twenty_of_isNormalized118Pair h (Fin.snoc a 0)
  have hmod := ((isNormalized118Pair_iff g Q).mp h).2.2.2.2.2 a 0
  rw [ha, ZMod.val_zero, ZMod.val_one] at hmod
  rw [Int.ModEq] at hmod; rw [abs_le] at habs
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- Under `IsNormalized118Pair g Q`, if $Q(a) = 1$ then
$W_g(a, 1) \in \{-20, -4, 12\}$. -/
theorem walshTransform_snoc_one_mem_of_quad_eq_one {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) {a : Fin 7 → ZMod 2} (ha : Q a = 1) :
    walshTransform g (Fin.snoc a 1) ∈ ({-20, -4, 12} : Finset ℤ) := by
  have habs := abs_walshTransform_le_twenty_of_isNormalized118Pair h (Fin.snoc a 1)
  have hmod := ((isNormalized118Pair_iff g Q).mp h).2.2.2.2.2 a 1
  rw [ha, ZMod.val_one] at hmod
  rw [Int.ModEq] at hmod; rw [abs_le] at habs
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The spectrum count $h_i = |\{\omega \in \mathbb{F}_2^8 : |W_g(\omega)| = 4i\}|$ of Walsh
coefficients of $g \in B_8$ having absolute value $4i$. -/
def walshCount (g : BoolFun 8) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun ω : Fin 8 → ZMod 2 ↦ |walshTransform g ω| = 4 * (i : ℤ))).card

/-- Definitional formula for `walshCount`. -/
theorem walshCount_def (g : BoolFun 8) (i : ℕ) :
    walshCount g i =
      (Finset.univ.filter
        (fun ω : Fin 8 → ZMod 2 ↦ |walshTransform g ω| = 4 * (i : ℤ))).card := by rfl

/-- Split the cardinality of a filtered subset of `Fin 8 → ZMod 2` along the last coordinate
via `Fin.snoc · 0` and `Fin.snoc · 1`. -/
theorem card_filter_fin8_snoc (P : (Fin 8 → ZMod 2) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun a : Fin 7 → ZMod 2 ↦ P (Fin.snoc a 0))).card +
        (Finset.univ.filter (fun a : Fin 7 → ZMod 2 ↦ P (Fin.snoc a 1))).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact sum_fin_succ_snoc (fun ω ↦ if P ω then (1 : ℕ) else 0)

private lemma walshTransform_snoc_one_ne_zero_of_isNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) (a : Fin 7 → ZMod 2) :
    walshTransform g (Fin.snoc a 1) ≠ 0 := by
  rcases zmod2_eq_zero_or_one (Q a) with hq | hq <;>
    [have hm := walshTransform_snoc_one_mem_of_quad_eq_zero h hq;
      have hm := walshTransform_snoc_one_mem_of_quad_eq_one h hq] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;> omega

/-- Under `IsNormalized118Pair g Q`, all zero Walsh coefficients of $g$ occur among $W_g(a, 0)$:
$h_0 = |\{a \in \mathbb{F}_2^7 : W_g(a, 0) = 0\}|$. -/
theorem walshCount_zero_eq_card_snoc_zero {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    walshCount g 0 =
      (Finset.univ.filter (fun a : Fin 7 → ZMod 2 ↦
        walshTransform g (Fin.snoc a 0) = 0)).card := by
  rw [walshCount_def, card_filter_fin8_snoc]
  simp only [Nat.cast_zero, mul_zero, abs_eq_zero]
  have hempty : (Finset.univ.filter (fun a : Fin 7 → ZMod 2 ↦
      walshTransform g (Fin.snoc a 1) = 0)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun a _ ↦
      walshTransform_snoc_one_ne_zero_of_isNormalized118Pair h a
  rw [hempty, Finset.card_empty, add_zero]

/-- For any balanced $g \in B_8$, $h_0 \ge 1$ (since $W_g(0) = 0$). -/
theorem one_le_walshCount_zero {g : BoolFun 8} (hg : BooleanFunction.IsZModBalanced g) :
    1 ≤ walshCount g 0 := by
  rw [walshCount_def, Finset.one_le_card]
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩⟩
  rw [(isZModBalanced_iff_walshTransform_zero g).mp hg]
  simp

private lemma abs_walshTransform_snoc_zero_ne_four_of_isNormalized118Pair {g : BoolFun 8}
    {Q : BoolFun 7} (h : IsNormalized118Pair g Q) (a : Fin 7 → ZMod 2) :
    |walshTransform g (Fin.snoc a 0)| ≠ 4 := by
  intro habs; rw [abs_eq (by norm_num)] at habs
  rcases zmod2_eq_zero_or_one (Q a) with hq | hq <;>
    [have hm := walshTransform_snoc_zero_mem_of_quad_eq_zero h hq;
      have hm := walshTransform_snoc_zero_mem_of_quad_eq_one h hq] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;> omega

/-- Under `IsNormalized118Pair g Q`, all Walsh coefficients of $g$ of magnitude $4$ occur among
$W_g(a, 1)$: $h_1 = |\{a \in \mathbb{F}_2^7 : |W_g(a, 1)| = 4\}|$. -/
theorem walshCount_one_eq_card_snoc_one {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    walshCount g 1 =
      (Finset.univ.filter (fun a : Fin 7 → ZMod 2 ↦
        |walshTransform g (Fin.snoc a 1)| = 4)).card := by
  rw [walshCount_def, card_filter_fin8_snoc]
  simp only [Nat.cast_one, mul_one]
  have hempty : (Finset.univ.filter (fun a : Fin 7 → ZMod 2 ↦
      |walshTransform g (Fin.snoc a 0)| = 4)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun a _ ↦
      abs_walshTransform_snoc_zero_ne_four_of_isNormalized118Pair h a
  rw [hempty, Finset.card_empty, zero_add]

private lemma abs_walshTransform_snoc_zero_eq_eight_iff_quad_eq_one {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) (a : Fin 7 → ZMod 2) :
    |walshTransform g (Fin.snoc a 0)| = 8 ↔ Q a = 1 := by
  rcases zmod2_eq_zero_or_one (Q a) with h0 | h1
  · have hm := walshTransform_snoc_zero_mem_of_quad_eq_zero h h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    refine ⟨fun habs ↦ by rw [abs_eq (by norm_num)] at habs; omega,
      fun h1 ↦ False.elim (by rw [h0] at h1; revert h1; decide)⟩
  · have hm := walshTransform_snoc_zero_mem_of_quad_eq_one h h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact ⟨fun _ ↦ h1, fun _ ↦ by rw [abs_eq (by norm_num)]; omega⟩

private lemma abs_walshTransform_snoc_one_ne_eight_of_isNormalized118Pair {g : BoolFun 8}
    {Q : BoolFun 7} (h : IsNormalized118Pair g Q) (a : Fin 7 → ZMod 2) :
    |walshTransform g (Fin.snoc a 1)| ≠ 8 := by
  intro habs; rw [abs_eq (by norm_num)] at habs
  rcases zmod2_eq_zero_or_one (Q a) with hq | hq <;>
    [have hm := walshTransform_snoc_one_mem_of_quad_eq_zero h hq;
      have hm := walshTransform_snoc_one_mem_of_quad_eq_one h hq] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;> omega

/-- Under `IsNormalized118Pair g Q`, the number $h_2$ of Walsh coefficients of $g$ of magnitude
$8$ equals the Hamming weight $\mathrm{wt}(Q)$ of $Q$. -/
theorem walshCount_two_eq_hammingNorm {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    walshCount g 2 = hammingNorm Q := by
  rw [walshCount_def, card_filter_fin8_snoc]
  norm_num only [Nat.cast_ofNat]
  have hempty : (Finset.univ.filter (fun a : Fin 7 → ZMod 2 ↦
      |walshTransform g (Fin.snoc a 1)| = 8)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun a _ ↦
      abs_walshTransform_snoc_one_ne_eight_of_isNormalized118Pair h a
  rw [hempty, Finset.card_empty, add_zero, ← card_boolSupp_eq_hammingNorm, boolSupp_def]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    abs_walshTransform_snoc_zero_eq_eight_iff_quad_eq_one h a]

end Papers.arxiv_2610_17897
