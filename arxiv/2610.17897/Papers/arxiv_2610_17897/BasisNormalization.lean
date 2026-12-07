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

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2610_17897.BoolFunBasics
public import Papers.arxiv_2610_17897.SpectralTransforms

/-!
# Support Sum, Modulo-8 Walsh Congruence, and Basis Normalization to $e_8$

This module formalizes the opening of Section 3 (lines 122–134, Equation (1)) of
arXiv:2610.17897v2 under standard Lean axioms:

* The support sum `suppSum` and eighth standard basis vector `e8Vec`,
* Equation (1) (`walshTransform_eq_neg_256_add_four_mul_card`) and its value-sum variant
  (`walshTransform_eq_neg_256_add_four_mul_sum_val`),
* Divisibility by $4$ and the modulo-$8$ Walsh congruence
  $W_f(\omega) \equiv 4 (\omega \cdot \mathrm{suppSum}(f)) \pmod 8$ for balanced $f \in B_8$,
* Non-vanishing of `suppSum f` when $f \in B_8$ is balanced with $\mathrm{nl}(f) = 118$,
* Dual linear automorphisms mapping $e_{m+1}$ to any nonzero $b \in \mathbb{F}_2^{m+1}$
  (`exists_dual_linearEquiv_single_last`), together with invariance/covariance of `boolSupp`,
  `hammingNorm`, `BooleanFunction.IsZModBalanced`, `suppSum`, `walshTransform`, `maxAbsWalsh`,
  and `ReedMuller.reedMullerNonlinearity` (via `ReedMuller.reedMullerNonlinearity_glFuncRep`),
  yielding `exists_suppSum_eq_e8Vec_of_nonlinearity_118`.

## Main declarations

* `Papers.arxiv_2610_17897.suppSum`, `Papers.arxiv_2610_17897.suppSum_def`,
  `Papers.arxiv_2610_17897.suppSum_apply`.
* `Papers.arxiv_2610_17897.e8Vec`, `Papers.arxiv_2610_17897.e8Vec_def`.
* `Papers.arxiv_2610_17897.walshTransform_eq_neg_256_add_four_mul_card`,
  `Papers.arxiv_2610_17897.walshTransform_eq_neg_256_add_four_mul_sum_val`,
  `Papers.arxiv_2610_17897.four_dvd_walshTransform_of_isZModBalanced_eight`,
  `Papers.arxiv_2610_17897.sum_zmod2_val_modEq_two`,
  `Papers.arxiv_2610_17897.walshTransform_mod_eight_of_isZModBalanced_eight`,
  `Papers.arxiv_2610_17897.suppSum_ne_zero_of_isZModBalanced_of_nonlinearity_118`.
* `Papers.arxiv_2610_17897.exists_dual_linearEquiv_single_last`,
  `Papers.arxiv_2610_17897.boolSupp_comp_equiv`,
  `Papers.arxiv_2610_17897.hammingNorm_comp_equiv`,
  `Papers.arxiv_2610_17897.isZModBalanced_comp_equiv`,
  `Papers.arxiv_2610_17897.suppSum_comp_linearEquiv`,
  `Papers.arxiv_2610_17897.walshTransform_comp_dual_linearEquiv`,
  `Papers.arxiv_2610_17897.maxAbsWalsh_comp_dual_linearEquiv`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_comp_linearEquiv`,
  `Papers.arxiv_2610_17897.exists_suppSum_eq_e8Vec_of_nonlinearity_118`.

## Source correspondence

* Section 3 opening (lines 122–134, Equation (1)) of `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Support sum, Equation (1), and modulo-8 Walsh congruence -/

/-- The support sum $b = \bigoplus_{x \in \mathrm{supp}(f)} x \in \mathbb{F}_2^n$ of an
$n$-variable Boolean function $f \in B_n$. -/
def suppSum {n : ℕ} (f : BoolFun n) : Fin n → ZMod 2 :=
  ∑ x ∈ boolSupp f, x

/-- Definitional formula for `suppSum`. -/
theorem suppSum_def {n : ℕ} (f : BoolFun n) :
    suppSum f = ∑ x ∈ boolSupp f, x := by rfl

/-- Coordinatewise evaluation of `suppSum`. -/
@[simp, grind =] theorem suppSum_apply {n : ℕ} (f : BoolFun n) (i : Fin n) :
    suppSum f i = ∑ x ∈ boolSupp f, x i := by
  rw [suppSum_def, Finset.sum_apply]

/-- The eighth standard basis vector $e_8 = (0, 0, 0, 0, 0, 0, 0, 1) \in \mathbb{F}_2^8$. -/
def e8Vec : Fin 8 → ZMod 2 :=
  Pi.single (Fin.last 7) 1

/-- Definitional formula for `e8Vec`. -/
theorem e8Vec_def : e8Vec = Pi.single (Fin.last 7) 1 := by rfl

private lemma walshTransform_eq_neg_two_mul_hammingNorm_add_four_mul_card {n : ℕ}
    (f : BoolFun n) {ω : Fin n → ZMod 2} (hω : ω ≠ 0) :
    walshTransform f ω =
      -2 * (hammingNorm f : ℤ) +
        4 * (((boolSupp f).filter (fun x ↦ dotProduct ω x = 1)).card : ℤ) := by
  rw [walshTransform_def]
  have hterm : ∀ x : Fin n → ZMod 2,
      zmod2SignInt (f x + dotProduct ω x) =
        zmod2SignInt (dotProduct ω x) -
          2 * (if f x = 1 then zmod2SignInt (dotProduct ω x) else 0) := by
    intro x
    rcases zmod2_eq_zero_or_one (f x) with hf | hf <;>
      rcases zmod2_eq_zero_or_one (dotProduct ω x) with hdot | hdot <;>
      · simp only [hf, hdot, zero_add, add_zero, zmod2_add_self, zmod2SignInt_zero,
          zmod2SignInt_one]
        norm_num
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, sum_zmod2SignInt_dotProduct,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hω h)), zero_sub, ← Finset.mul_sum,
    ← Finset.sum_filter, ← boolSupp_def]
  have hsupp : ∀ x : Fin n → ZMod 2,
      zmod2SignInt (dotProduct ω x) =
        1 - 2 * (if dotProduct ω x = 1 then (1 : ℤ) else 0) := by
    intro x; rcases zmod2_eq_zero_or_one (dotProduct ω x) with h | h <;> simp [h]
  simp_rw [hsupp]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_boolSupp_eq_hammingNorm,
    ← Finset.mul_sum, Finset.card_filter]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_sum]
  have hfilter_sum :
      (∑ x ∈ boolSupp f, (if dotProduct ω x = 1 then (1 : ℤ) else 0)) =
        ∑ x ∈ boolSupp f, ((if dotProduct ω x = 1 then (1 : ℕ) else 0 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  rw [hfilter_sum]; ring

/-- For a balanced $8$-variable Boolean function $f \in B_8$ and any nonzero
$\omega \in \mathbb{F}_2^8$, the Walsh transform satisfies
$W_f(\omega) = -256 + 4\,|\{x \in \mathrm{supp}(f) : \omega \cdot x = 1\}|$. -/
theorem walshTransform_eq_neg_256_add_four_mul_card {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) {ω : Fin 8 → ZMod 2} (hω : ω ≠ 0) :
    walshTransform f ω =
      -256 + 4 * (((boolSupp f).filter (fun x ↦ dotProduct ω x = 1)).card : ℤ) := by
  rw [walshTransform_eq_neg_two_mul_hammingNorm_add_four_mul_card f hω]
  have hwt : hammingNorm f = 128 := by
    simpa using (isZModBalanced_iff_hammingNorm (by omega) f).mp hf
  rw [hwt]; ring

private lemma card_filter_dotProduct_eq_sum_val {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) :
    (((boolSupp f).filter (fun x ↦ dotProduct ω x = 1)).card : ℤ) =
      ∑ x ∈ boolSupp f, ((dotProduct ω x).val : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rcases zmod2_eq_zero_or_one (dotProduct ω x) with h | h <;> simp [h, h1]

/-- For a balanced $8$-variable Boolean function $f \in B_8$ and any nonzero
$\omega \in \mathbb{F}_2^8$, the Walsh transform satisfies
$W_f(\omega) = -256 + 4 \sum_{x \in \mathrm{supp}(f)} (\omega \cdot x)_{\mathrm{val}}$. -/
theorem walshTransform_eq_neg_256_add_four_mul_sum_val {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) {ω : Fin 8 → ZMod 2} (hω : ω ≠ 0) :
    walshTransform f ω = -256 + 4 * ∑ x ∈ boolSupp f, ((dotProduct ω x).val : ℤ) := by
  rw [walshTransform_eq_neg_256_add_four_mul_card hf hω, card_filter_dotProduct_eq_sum_val]

/-- Every Walsh coefficient of a balanced $8$-variable Boolean function is divisible by $4$. -/
theorem four_dvd_walshTransform_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) (ω : Fin 8 → ZMod 2) :
    (4 : ℤ) ∣ walshTransform f ω := by
  by_cases hω : ω = 0
  · subst hω
    rw [(isZModBalanced_iff_walshTransform_zero f).mp hf]
    exact dvd_zero 4
  · rw [walshTransform_eq_neg_256_add_four_mul_card hf hω]
    refine ⟨-64 + (((boolSupp f).filter (fun x ↦ dotProduct ω x = 1)).card : ℤ), by ring⟩

/-- The integer sum $\sum_{x \in s} (g(x))_{\mathrm{val}}$ is congruent modulo $2$ to the integer
value of the $\mathbb{F}_2$-sum $\sum_{x \in s} g(x)$. -/
theorem sum_zmod2_val_modEq_two {α : Type*} (s : Finset α) (g : α → ZMod 2) :
    (∑ x ∈ s, (g x).val : ℤ) ≡ ((∑ x ∈ s, g x).val : ℤ) [ZMOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (ih.add_left ((g a).val : ℤ)).trans ?_
    generalize g a = u; generalize ∑ x ∈ s, g x = v
    fin_cases u <;> fin_cases v <;> decide

private lemma dotProduct_suppSum {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) :
    dotProduct ω (suppSum f) = ∑ x ∈ boolSupp f, dotProduct ω x := by
  simp only [dotProduct, suppSum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- For a balanced $8$-variable Boolean function $f \in B_8$ and any $\omega \in \mathbb{F}_2^8$,
$W_f(\omega) \equiv 4 (\omega \cdot \mathrm{suppSum}(f)) \pmod{8}$. -/
theorem walshTransform_mod_eight_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) (ω : Fin 8 → ZMod 2) :
    walshTransform f ω ≡ 4 * ((dotProduct ω (suppSum f)).val : ℤ) [ZMOD 8] := by
  by_cases hω : ω = 0
  · subst hω
    rw [(isZModBalanced_iff_walshTransform_zero f).mp hf]
    simp [Int.ModEq]
  · rw [walshTransform_eq_neg_256_add_four_mul_sum_val hf hω, dotProduct_suppSum]
    have hmod2 := sum_zmod2_val_modEq_two (boolSupp f) (fun x ↦ dotProduct ω x)
    rw [Int.ModEq] at hmod2 ⊢
    omega

/-- If $f \in B_8$ is balanced and has nonlinearity $118$, then its support sum
$\mathrm{suppSum}(f)$ is nonzero. -/
theorem suppSum_ne_zero_of_isZModBalanced_of_nonlinearity_118 {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f)
    (hnl : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 118) : suppSum f ≠ 0 := by
  intro hzero
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  have hmax : maxAbsWalsh f = 20 := by omega
  obtain ⟨ω₀, _, hω₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ω : Fin 8 → ZMod 2 ↦ (walshTransform f ω).natAbs)
  rw [← maxAbsWalsh_def, hmax] at hω₀
  have hmod := walshTransform_mod_eight_of_isZModBalanced_eight hf ω₀
  rw [hzero, dotProduct_zero, ZMod.val_zero, Int.ofNat_zero, mul_zero] at hmod
  have hdvd : (8 : ℤ) ∣ walshTransform f ω₀ := Int.modEq_zero_iff_dvd.mp hmod
  rcases hdvd with ⟨k, hk⟩
  have habs : (walshTransform f ω₀).natAbs = 20 := hω₀.symm
  omega

/-! ### 2. Dual linear automorphisms and basis normalization to $e_8$ -/

/-- For any $m \in \mathbb{N}$ and nonzero $b \in \mathbb{F}_2^{m + 1}$, there exist dual linear
automorphisms $M, M^* : \mathbb{F}_2^{m + 1} \simeqₗ[\mathbb{F}_2] \mathbb{F}_2^{m + 1}$ such that
$M(e_{m + 1}) = b$ and $\omega \cdot M(x) = M^*(\omega) \cdot x$ for all
$\omega, x \in \mathbb{F}_2^{m + 1}$. -/
theorem exists_dual_linearEquiv_single_last {m : ℕ} {b : Fin (m + 1) → ZMod 2} (hb : b ≠ 0) :
    ∃ (M M_dual : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2)),
      M (Pi.single (Fin.last m) 1) = b ∧
        ∀ ω x : Fin (m + 1) → ZMod 2, dotProduct ω (M x) = dotProduct (M_dual ω) x := by
  obtain ⟨k, hbk⟩ := Function.ne_iff.mp hb
  have hbk1 : b k = 1 := by
    rcases zmod2_eq_zero_or_one (b k) with h0 | h1
    · exact False.elim (hbk h0)
    · exact h1
  let ek : Fin (m + 1) → ZMod 2 := Pi.single k 1
  let v : Fin (m + 1) → ZMod 2 := b + ek
  have hvk : v k = 0 := by simp [v, ek, hbk1, zmod2_add_self]
  have hvb : ek + v = b := by
    ext i; simp only [Pi.add_apply, v]
    rw [add_comm (b i) (ek i), ← add_assoc, zmod2_add_self, zero_add]
  let T_fun : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2) := fun x ↦ x + x k • v
  have hT_k : ∀ x, T_fun x k = x k := fun x ↦ by simp [T_fun, hvk]
  have hT_inv : ∀ x, T_fun (T_fun x) = x := fun x ↦ by
    have hxk := hT_k x
    dsimp only [T_fun] at hxk ⊢
    rw [hxk, add_assoc, ← two_smul (ZMod 2) (x k • v)]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul, add_zero]
  let T : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    { toFun := T_fun
      map_add' := fun x y ↦ by dsimp only [T_fun]; rw [Pi.add_apply, add_smul]; abel
      map_smul' := fun c x ↦ by
        ext i; dsimp only [T_fun, RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      invFun := T_fun
      left_inv := hT_inv
      right_inv := hT_inv }
  let Td_fun : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2) :=
    fun ω ↦ ω + (dotProduct ω v) • ek
  have hTd_dot : ∀ ω, dotProduct (Td_fun ω) v = dotProduct ω v := fun ω ↦ by
    simp [Td_fun, add_dotProduct, smul_dotProduct, ek, hvk]
  have hTd_inv : ∀ ω, Td_fun (Td_fun ω) = ω := fun ω ↦ by
    have hωv := hTd_dot ω
    dsimp only [Td_fun] at hωv ⊢
    rw [hωv, add_assoc, ← two_smul (ZMod 2) (dotProduct ω v • ek)]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul, add_zero]
  let Td : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    { toFun := Td_fun
      map_add' := fun x y ↦ by dsimp only [Td_fun]; rw [add_dotProduct, add_smul]; abel
      map_smul' := fun c x ↦ by
        dsimp only [Td_fun, RingHom.id_apply]
        rw [smul_dotProduct, smul_add, smul_smul, smul_eq_mul]
      invFun := Td_fun
      left_inv := hTd_inv
      right_inv := hTd_inv }
  have hT_adj : ∀ ω x, dotProduct ω (T x) = dotProduct (Td ω) x := fun ω x ↦ by
    change dotProduct ω (x + x k • v) = dotProduct (ω + (dotProduct ω v) • ek) x
    rw [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct]
    simp [ek, smul_eq_mul, mul_comm]
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
  let P : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ
  have hP_single : P (Pi.single (Fin.last m) 1) = ek := by
    ext i
    dsimp [P, ek]
    by_cases hik : i = k
    · subst hik; simp [σ]
    · have hne : σ i ≠ Fin.last m := fun h ↦ hik (by simpa [σ] using σ.injective (h.trans
        (Equiv.swap_apply_left k (Fin.last m)).symm))
      rw [Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2) hne,
        Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2) hik]
  have hP_adj : ∀ ω x, dotProduct ω (P x) = dotProduct (P ω) x := fun ω x ↦ by
    dsimp [dotProduct, P]
    conv_rhs => rw [← Equiv.sum_comp σ (fun i ↦ ω (σ i) * x i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [σ]
  refine ⟨P.trans T, Td.trans P, ?_, fun ω x ↦ ?_⟩
  · change T (P (Pi.single (Fin.last m) 1)) = b
    rw [hP_single]
    change ek + ek k • v = b
    simp [ek, hvb]
  · change dotProduct ω (T (P x)) = dotProduct (P (Td ω)) x
    rw [hT_adj, hP_adj]

/-- Support of `f ∘ e` under a bijection `e` of $\mathbb{F}_2^n$. -/
theorem boolSupp_comp_equiv {n : ℕ} (f : BoolFun n)
    (e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2)) :
    boolSupp (f ∘ e) = (boolSupp f).map e.symm.toEmbedding := by
  ext x
  simp [mem_boolSupp_iff]

/-- Hamming weight invariance under a bijection `e` of $\mathbb{F}_2^n$. -/
theorem hammingNorm_comp_equiv {n : ℕ} (f : BoolFun n)
    (e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2)) :
    hammingNorm (f ∘ e) = hammingNorm f := by
  rw [← card_boolSupp_eq_hammingNorm, boolSupp_comp_equiv, Finset.card_map,
    card_boolSupp_eq_hammingNorm]

/-- Balancedness invariance under a bijection `e` of $\mathbb{F}_2^n$. -/
theorem isZModBalanced_comp_equiv {n : ℕ} (f : BoolFun n)
    (e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2)) :
    BooleanFunction.IsZModBalanced (f ∘ e) ↔ BooleanFunction.IsZModBalanced f := by
  rw [isZModBalanced_iff_two_mul_hammingNorm, isZModBalanced_iff_two_mul_hammingNorm,
    hammingNorm_comp_equiv]

/-- Support sum covariance under a linear automorphism `M` of $\mathbb{F}_2^n$:
`suppSum (f ∘ M) = M.symm (suppSum f)`. -/
theorem suppSum_comp_linearEquiv {n : ℕ} (f : BoolFun n)
    (M : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    suppSum (f ∘ M) = M.symm (suppSum f) := by
  have hcomp : (f ∘ (M : (Fin n → ZMod 2) → (Fin n → ZMod 2))) = f ∘ M.toEquiv := by rfl
  rw [hcomp, suppSum_def, boolSupp_comp_equiv, Finset.sum_map]
  simp [suppSum_def, map_sum]

/-- Walsh transform covariance under dual linear automorphisms `(M, M_dual)` of
$\mathbb{F}_2^n$. -/
theorem walshTransform_comp_dual_linearEquiv {n : ℕ} (f : BoolFun n)
    (M M_dual : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (h_adj : ∀ ω x : Fin n → ZMod 2, dotProduct ω (M x) = dotProduct (M_dual ω) x)
    (ω : Fin n → ZMod 2) :
    walshTransform (f ∘ M) ω = walshTransform f (M_dual.symm ω) := by
  rw [walshTransform_def, walshTransform_def]
  rw [← Equiv.sum_comp M.toEquiv (fun y ↦ zmod2SignInt (f y + dotProduct (M_dual.symm ω) y))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdot : dotProduct (M_dual.symm ω) (M x) = dotProduct ω x := by
    rw [h_adj, LinearEquiv.apply_symm_apply]
  simp [hdot]

/-- Walsh peak invariance under precomposition by a linear automorphism `M` with dual `M_dual`. -/
theorem maxAbsWalsh_comp_dual_linearEquiv {n : ℕ} (f : BoolFun n)
    (M M_dual : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (h_adj : ∀ ω x : Fin n → ZMod 2, dotProduct ω (M x) = dotProduct (M_dual ω) x) :
    maxAbsWalsh (f ∘ M) = maxAbsWalsh f := by
  rw [maxAbsWalsh_def, maxAbsWalsh_def]
  simp_rw [walshTransform_comp_dual_linearEquiv f M M_dual h_adj]
  refine le_antisymm
    (Finset.sup'_le _ _ fun ω _ ↦ Finset.le_sup'
      (f := fun u : Fin n → ZMod 2 ↦ (walshTransform f u).natAbs)
      (Finset.mem_univ (M_dual.symm ω)))
    (Finset.sup'_le _ _ fun u _ ↦ ?_)
  have h := Finset.le_sup'
    (f := fun ω : Fin n → ZMod 2 ↦ (walshTransform f (M_dual.symm ω)).natAbs)
    (s := Finset.univ) (Finset.mem_univ (M_dual u))
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

/-- Arbitrary-order Reed–Muller nonlinearity invariance under precomposition by a linear
automorphism `M` of $\mathbb{F}_2^n$, deduced via `ReedMuller.reedMullerNonlinearity_glFuncRep`. -/
theorem reedMullerNonlinearity_comp_linearEquiv {n : ℕ} (r : ℤ) (f : BoolFun n)
    (M : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) r (f ∘ M) =
      ReedMuller.reedMullerNonlinearity (ZMod 2) r f := by
  let Amat : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ M (Pi.single i 1) j
  let Bmat : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ M.symm (Pi.single i 1) j
  have hvec_basis : ∀ x : Fin n → ZMod 2, ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) = x := by
    intro x; ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hmul_A : ∀ x : Fin n → ZMod 2, x ᵥ* Amat = M x := by
    intro x; ext j
    have hMx : M x j = M (∑ i : Fin n, x i • Pi.single i (1 : ZMod 2)) j := by rw [hvec_basis]
    rw [hMx, map_sum]
    simp [Matrix.vecMul, dotProduct, Amat, Finset.sum_apply, map_smul, smul_eq_mul]
  have hmul_B : ∀ x : Fin n → ZMod 2, x ᵥ* Bmat = M.symm x := by
    intro x; ext j
    have hMx : M.symm x j = M.symm (∑ i : Fin n, x i • Pi.single i (1 : ZMod 2)) j := by
      rw [hvec_basis]
    rw [hMx, map_sum]
    simp [Matrix.vecMul, dotProduct, Bmat, Finset.sum_apply, map_smul, smul_eq_mul]
  have hAB : Amat * Bmat = 1 := by
    ext i k
    change (Amat i ᵥ* Bmat) k = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i k
    have hrow : Amat i = M (Pi.single i 1) := rfl
    rw [hrow, hmul_B, LinearEquiv.symm_apply_apply, Matrix.one_apply, Pi.single_apply]
    simp [eq_comm]
  have hBA : Bmat * Amat = 1 := by
    ext i k
    change (Bmat i ᵥ* Amat) k = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i k
    have hrow : Bmat i = M.symm (Pi.single i 1) := rfl
    rw [hrow, hmul_A, LinearEquiv.apply_symm_apply, Matrix.one_apply, Pi.single_apply]
    simp [eq_comm]
  let A : GL (Fin n) (ZMod 2) := ⟨Amat, Bmat, hAB, hBA⟩
  have hrep : TauCeti.glFuncRep (ZMod 2) n A f = f ∘ M := by
    ext x
    rw [TauCeti.glFuncRep_apply]
    exact congrArg f (hmul_A x)
  rw [← hrep]
  exact ReedMuller.reedMullerNonlinearity_glFuncRep (ZMod 2) r A f

/-- If there exists a balanced $8$-variable Boolean function $f \in B_8$ with
$\mathrm{nl}(f) = 118$, then there exists a balanced $f' \in B_8$ with $\mathrm{nl}(f') = 118$
and $\mathrm{suppSum}(f') = e_8$. -/
theorem exists_suppSum_eq_e8Vec_of_nonlinearity_118 {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f)
    (hnl : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 118) :
    ∃ f' : BoolFun 8, BooleanFunction.IsZModBalanced f' ∧
      ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f' = 118 ∧ suppSum f' = e8Vec := by
  have hb : suppSum f ≠ 0 := suppSum_ne_zero_of_isZModBalanced_of_nonlinearity_118 hf hnl
  obtain ⟨M, _, hM, _⟩ := exists_dual_linearEquiv_single_last hb
  refine ⟨f ∘ M, (isZModBalanced_comp_equiv f M.toEquiv).mpr hf,
    (reedMullerNonlinearity_comp_linearEquiv 1 f M).trans hnl, ?_⟩
  rw [suppSum_comp_linearEquiv, ← hM, LinearEquiv.symm_apply_apply, e8Vec_def]

end Papers.arxiv_2610_17897
