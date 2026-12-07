module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14380.Sparsification

import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
# Exact Locally Dense Lattices from Sparsification (Theorem 3.2)

This module formalizes Theorem 3.2 of Bennett, Hhan, Li, and
Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density", arXiv:2610.14380
(2026-10-09), including both the `q ∤ s` case (via Proposition 2.11 in `Sparsification`) and the
`q ∣ s` case noted in the remark at the end of Appendix A.

## Main declarations

- `exists_isExactLocallyDense_of_sparsification`: if $p \ge 1$, $L \subseteq \mathbb{R}^m$ is a
  rank-$n$ lattice, $t \in \mathrm{span}_{\mathbb{R}}(L) \setminus L$, $r > 0$,
  $A = A(L, t, r) < \infty$, and $G / A \ge 64$, then there exist a rank-$n$ sublattice
  $L' \le L$ and target $t'$ forming a $(p, n, \lceil G / (8 A) \rceil)$-exact locally dense
  lattice with $\kappa_p(L' + \mathbb{Z} t') \ge \lceil G / (8 A) \rceil$ (Theorem 3.2).

## Source correspondence

- Theorem 3.2: `exists_isExactLocallyDense_of_sparsification`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators Pointwise

section MainSparsification

private lemma mulVec_mem_sparsifiedSublattice_iff' {m n q : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ (fun j : Fin n ↦ B.col j)) (a : Fin n → ZMod q) (x : Fin n → ℤ) :
    B *ᵥ (fun j ↦ (x j : ℝ)) ∈ sparsifiedSublattice B a ↔
      dotProduct (fun j ↦ (x j : ZMod q)) a = 0 := by
  rw [mem_sparsifiedSublattice_iff]
  constructor
  · rintro ⟨x', hx', hdot⟩
    have h0 : B *ᵥ (fun j ↦ ((x' j - x j : ℤ) : ℝ)) = 0 := by
      have : (fun j ↦ ((x' j - x j : ℤ) : ℝ)) =
          (fun j ↦ (x' j : ℝ)) - (fun j ↦ (x j : ℝ)) := by funext j; simp
      rw [this, Matrix.mulVec_sub, hx', sub_self]
    have hsum : ∑ j : Fin n, ((x' j - x j : ℤ) : ℝ) • B.col j = 0 := by
      ext i
      have hi := congr_fun h0 i
      simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hi
    have hlin := Fintype.linearIndependent_iff.mp hB _ hsum
    have hxx : x' = x := funext fun j ↦ sub_eq_zero.mp (Int.cast_eq_zero.mp (hlin j))
    rwa [hxx] at hdot
  · intro hdot
    exact ⟨x, rfl, hdot⟩

private lemma mem_zsmul_colLattice_of_mod_q {m n q : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin n → ℤ} (hx0 : (fun j ↦ (x j : ZMod q)) = 0) :
    ∃ y ∈ colLatticeSubmodule B, B *ᵥ (fun j ↦ (x j : ℝ)) = (q : ℤ) • y := by
  have hdvd : ∀ j : Fin n, (q : ℤ) ∣ x j := fun j ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x j) q).mp (congr_fun hx0 j)
  let x' : Fin n → ℤ := fun j ↦ (hdvd j).choose
  have hx' : ∀ j, x j = (q : ℤ) * x' j := fun j ↦ (hdvd j).choose_spec
  refine ⟨B *ᵥ (fun j ↦ (x' j : ℝ)), (mem_colLatticeSubmodule_iff B _).mpr ⟨x', rfl⟩, ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp [hx' j]

private lemma mem_sup_zspan_iff' {m : ℕ} (L : Submodule ℤ (Fin m → ℝ)) (t w : Fin m → ℝ) :
    w ∈ L ⊔ Submodule.span ℤ {t} ↔ ∃ y ∈ L, ∃ k : ℤ, w = y - k • t := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, u, hu, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨k, rfl⟩ := hu
    exact ⟨y, hy, -k, by rw [neg_smul, sub_neg_eq_add]⟩
  · rintro ⟨y, hy, k, rfl⟩
    refine ⟨y, hy, (-k) • t, Submodule.smul_mem _ (-k) (Submodule.subset_span rfl), ?_⟩
    rw [neg_smul, sub_eq_add_neg]

private lemma card_Hd_ortho {n q : ℕ} [Fact q.Prime] (hn2 : 2 ≤ n)
    {dMod u : Fin n → ZMod q} (hd0 : dMod ≠ 0) (hu : ∀ c : ZMod q, u ≠ c • dMod) :
    ((Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct dMod a = 0).erase 0 |>.filter
      fun a ↦ dotProduct u a = 0).card = q ^ (n - 2) - 1 := by
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  let Hd := Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct dMod a = 0
  have hpair := card_ortho_pair_mul_eq (v := u) (w := dMod) hd0 hu
  have hfil : (Hd.filter fun a ↦ dotProduct u a = 0) =
      Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct u a = 0 ∧ dotProduct dMod a = 0 := by
    ext a; simp [Hd, and_comm]
  rw [← hfil] at hpair
  have hqn : q ^ n = q ^ 2 * q ^ (n - 2) := by rw [← pow_add, Nat.add_sub_cancel' hn2]
  rw [hqn, mul_comm (q ^ 2)] at hpair
  have hcard : (Hd.filter fun a ↦ dotProduct u a = 0).card = q ^ (n - 2) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hqpos 2) hpair
  have h0 : (0 : Fin n → ZMod q) ∈ Hd.filter fun a ↦ dotProduct u a = 0 := by simp [Hd]
  have heq : (Hd.erase 0).filter (fun a ↦ dotProduct u a = 0) =
      (Hd.filter fun a ↦ dotProduct u a = 0).erase 0 := by
    ext a; simp [Hd, and_assoc]
  rw [heq, Finset.card_erase_of_mem h0, hcard]

private lemma card_z_affine {n q : ℕ} [Fact q.Prime] (hn1 : 1 ≤ n)
    {a : Fin n → ZMod q} (ha : a ≠ 0) (b : ZMod q) :
    (Finset.univ.filter fun zM : Fin n → ZMod q ↦ dotProduct zM a = b).card = q ^ (n - 1) := by
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin n, a j0 ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  let z0 : Fin n → ZMod q := Pi.single j0 (b * (a j0)⁻¹)
  have hz0 : dotProduct z0 a = b := by
    simp [z0, dotProduct, Pi.single_apply, mul_assoc, inv_mul_cancel₀ hj0]
  have hbij : (Finset.univ.filter fun zM : Fin n → ZMod q ↦ dotProduct zM a = b).card =
      (Finset.univ.filter fun zM : Fin n → ZMod q ↦ dotProduct a zM = 0).card := by
    refine Finset.card_bij (fun zM _ ↦ zM - z0) ?_ ?_ ?_
    · intro zM hzM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzM ⊢
      rw [dotProduct_comm, sub_dotProduct, hzM, hz0, sub_self]
    · intro _ _ _ _ heq; exact sub_left_inj.mp heq
    · intro w hw
      refine ⟨w + z0, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [add_dotProduct, dotProduct_comm w a, hw, zero_add, hz0]
  rw [hbij]
  have h1 := card_ortho_mul_eq (v := a) ha
  have hqn : q ^ n = q * q ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
  rw [hqn, mul_comm q] at h1
  exact Nat.eq_of_mul_eq_mul_right hqpos h1

private lemma dvd_chebyshev_low_count {n q G : ℕ} [Fact q.Prime] (hn2 : 2 ≤ n) (hG : 1 ≤ G)
    {dMod : Fin n → ZMod q} (hd0 : dMod ≠ 0) {xMod : Fin G → (Fin n → ZMod q)}
    (hdiff : ∀ i j : Fin G, i ≠ j → ∀ c : ZMod q, xMod i - xMod j ≠ c • dMod) :
    let Hd0 := (Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct dMod a = 0).erase 0
    let Ω0 := Hd0 ×ˢ (Finset.univ : Finset (Fin n → ZMod q))
    let X : (Fin n → ZMod q) × (Fin n → ZMod q) → ℝ :=
      fun ω ↦ ∑ i : Fin G, if dotProduct (xMod i - ω.2) ω.1 = 0 then 1 else 0
    ((Ω0.filter fun ω ↦ X ω ≤ (G : ℝ) / (2 * (q : ℝ))).card : ℝ) ≤
      (4 * (q : ℝ) / (G : ℝ)) * (Ω0.card : ℝ) := by
  classical
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have hqposR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  let Hd := Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct dMod a = 0
  let Hd0 := Hd.erase 0
  let Ω0 := Hd0 ×ˢ (Finset.univ : Finset (Fin n → ZMod q))
  let ind : Fin G → (Fin n → ZMod q) × (Fin n → ZMod q) → ℝ :=
    fun i ω ↦ if dotProduct (xMod i - ω.2) ω.1 = 0 then 1 else 0
  let X : (Fin n → ZMod q) × (Fin n → ZMod q) → ℝ := fun ω ↦ ∑ i : Fin G, ind i ω
  have hHd_card : Hd.card = q ^ (n - 1) := by
    have h1 := card_ortho_mul_eq (v := dMod) hd0
    have hqn : q ^ n = q * q ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    rw [hqn, mul_comm q] at h1
    exact Nat.eq_of_mul_eq_mul_right hqpos h1
  have h0_Hd : (0 : Fin n → ZMod q) ∈ Hd := by simp [Hd]
  have hHd0_card : Hd0.card = q ^ (n - 1) - 1 := by
    rw [Finset.card_erase_of_mem h0_Hd, hHd_card]
  have hΩ0_card : Ω0.card = Hd0.card * q ^ n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, ZMod.card]
  have hsum_ind : ∀ i : Fin G, ∑ ω ∈ Ω0, ind i ω = (Hd0.card * q ^ (n - 1) : ℝ) := by
    intro i
    rw [Finset.sum_product]
    have hinner : ∀ a ∈ Hd0, ∑ zM : Fin n → ZMod q, ind i (a, zM) = (q ^ (n - 1) : ℝ) := by
      intro a ha
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      have hfilt :
          (Finset.univ.filter fun zM : Fin n → ZMod q ↦ dotProduct (xMod i - zM) a = 0) =
          Finset.univ.filter fun zM : Fin n → ZMod q ↦ dotProduct zM a = dotProduct (xMod i) a := by
        ext zM
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_dotProduct, sub_eq_zero]
        exact eq_comm
      have hsum_eq : ∑ zM : Fin n → ZMod q, ind i (a, zM) =
          ((Finset.univ.filter fun zM : Fin n → ZMod q ↦
            dotProduct (xMod i - zM) a = 0).card : ℝ) := by
        simp [ind, Finset.sum_boole]
      rw [hsum_eq, hfilt, card_z_affine (by omega) ha0 (dotProduct (xMod i) a)]
      push_cast; rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hsum_pair : ∀ i j : Fin G, i ≠ j →
      ∑ ω ∈ Ω0, ind i ω * ind j ω = (((q ^ (n - 2) - 1 : ℕ) : ℝ) * (q ^ (n - 1) : ℝ)) := by
    intro i j hij
    rw [Finset.sum_product]
    have hinner : ∀ a ∈ Hd0, ∑ zM : Fin n → ZMod q, ind i (a, zM) * ind j (a, zM) =
        if dotProduct (xMod i - xMod j) a = 0 then (q ^ (n - 1) : ℝ) else 0 := by
      intro a ha
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      by_cases hdiff' : dotProduct (xMod i - xMod j) a = 0
      · simp only [hdiff', ↓reduceIte]
        have hdot_eq : dotProduct (xMod i) a = dotProduct (xMod j) a := by
          rw [sub_dotProduct, sub_eq_zero] at hdiff'; exact hdiff'
        have hterm : ∀ zM : Fin n → ZMod q,
            ind i (a, zM) * ind j (a, zM) =
              if dotProduct zM a = dotProduct (xMod i) a then 1 else 0 := fun zM ↦ by
          dsimp only [ind]
          rw [sub_dotProduct, sub_dotProduct, hdot_eq]
          by_cases h : dotProduct (xMod j) a - dotProduct zM a = 0
          · have heq : dotProduct zM a = dotProduct (xMod j) a := (sub_eq_zero.mp h).symm
            simp only [heq, sub_self, ↓reduceIte, mul_one]
          · have hne : dotProduct zM a ≠ dotProduct (xMod j) a :=
              fun h' ↦ h (sub_eq_zero.mpr h'.symm)
            simp only [h, hne, ↓reduceIte, zero_mul]
        simp_rw [hterm, Finset.sum_boole]
        rw [card_z_affine (by omega) ha0 (dotProduct (xMod i) a)]
        push_cast; rfl
      · simp only [hdiff', ↓reduceIte]
        refine Finset.sum_eq_zero fun zM _ ↦ ?_
        by_cases hi : dotProduct (xMod i - zM) a = 0
        · have hj : dotProduct (xMod j - zM) a ≠ 0 := by
            intro hj; apply hdiff'; rw [sub_dotProduct] at hi hj ⊢; linear_combination hi - hj
          dsimp only [ind]
          simp only [hj, ↓reduceIte, mul_zero]
        · dsimp only [ind]
          simp only [hi, ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_Hd_ortho hn2 hd0 (hdiff i j hij)]
  have hsum_X : ∑ ω ∈ Ω0, X ω = (G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) := by
    calc ∑ ω ∈ Ω0, X ω
        = ∑ i : Fin G, ∑ ω ∈ Ω0, ind i ω := Finset.sum_comm
      _ = ∑ _i : Fin G, (Hd0.card * q ^ (n - 1) : ℝ) := Finset.sum_congr rfl fun i _ ↦ hsum_ind i
      _ = (G : ℝ) * (Hd0.card * q ^ (n - 1) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) := by
          rw [hΩ0_card, Nat.cast_mul, Nat.cast_pow]
          have hqn : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
          rw [hqn]; field_simp [hqposR.ne']
  have hpair_le :
      ((q ^ (n - 2) - 1 : ℕ) : ℝ) * (q ^ (n - 1) : ℝ) ≤ (Ω0.card : ℝ) / (q : ℝ) ^ 2 := by
    rw [hΩ0_card, hHd0_card, Nat.cast_mul, Nat.cast_pow]
    have hpow_pos1 : 1 ≤ q ^ (n - 1) := Nat.one_le_pow _ _ hqpos
    have hpow_pos2 : 1 ≤ q ^ (n - 2) := Nat.one_le_pow _ _ hqpos
    rw [Nat.cast_sub hpow_pos2, Nat.cast_sub hpow_pos1, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    have hqn1 : (q : ℝ) * (q : ℝ) ^ (n - 2) = (q : ℝ) ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hqn : (q : ℝ) * (q : ℝ) ^ (n - 1) = (q : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [le_div_iff₀ (pow_pos hqposR 2)]
    have h1 : ((q : ℝ) ^ (n - 2) - 1) * (q : ℝ) ^ (n - 1) * (q : ℝ) ^ 2 =
        ((q : ℝ) ^ (n - 1) - (q : ℝ)) * (q : ℝ) ^ n := by
      calc ((q : ℝ) ^ (n - 2) - 1) * (q : ℝ) ^ (n - 1) * (q : ℝ) ^ 2
          = ((q : ℝ) * (q : ℝ) ^ (n - 2) - (q : ℝ)) * ((q : ℝ) * (q : ℝ) ^ (n - 1)) := by ring
        _ = ((q : ℝ) ^ (n - 1) - (q : ℝ)) * (q : ℝ) ^ n := by rw [hqn1, hqn]
    rw [h1]
    have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
    have hqn_nn : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
    nlinarith
  have hsum_Xsq : ∑ ω ∈ Ω0, (X ω) ^ 2 ≤
      (G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) +
        ((G : ℝ) * ((G : ℝ) - 1)) * ((Ω0.card : ℝ) / (q : ℝ) ^ 2) := by
    have hsq_exp : ∀ ω, (X ω) ^ 2 =
        ∑ i : Fin G, ind i ω + ∑ i : Fin G, ∑ j ∈ Finset.univ.erase i, ind i ω * ind j ω := by
      intro ω
      have h1 : (X ω) ^ 2 = ∑ i : Fin G, ∑ j : Fin G, ind i ω * ind j ω := by
        simp only [X, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [h1]
      have hsplit : ∀ i : Fin G, ∑ j : Fin G, ind i ω * ind j ω =
          ind i ω + ∑ j ∈ Finset.univ.erase i, ind i ω * ind j ω := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1; dsimp only [ind]; split_ifs <;> norm_num
      simp_rw [hsplit, Finset.sum_add_distrib]
    simp_rw [hsq_exp]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ ω ∈ Ω0, ∑ i : Fin G, ind i ω = ∑ ω ∈ Ω0, X ω := rfl
    rw [h1, hsum_X]
    refine add_le_add le_rfl ?_
    have hswap : (∑ ω ∈ Ω0, ∑ i : Fin G, ∑ j ∈ Finset.univ.erase i, ind i ω * ind j ω) =
        ∑ i : Fin G, ∑ j ∈ Finset.univ.erase i, ∑ ω ∈ Ω0, ind i ω * ind j ω := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hswap]
    have hbound : ∑ i : Fin G, ∑ j ∈ Finset.univ.erase i, ∑ ω ∈ Ω0, ind i ω * ind j ω ≤
        ∑ i : Fin G, ∑ _j ∈ Finset.univ.erase i, ((Ω0.card : ℝ) / (q : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
      rw [hsum_pair i j (Finset.ne_of_mem_erase hj).symm]
      exact hpair_le
    refine hbound.trans_eq ?_
    have hinner : ∀ i : Fin G, ∑ _j ∈ Finset.univ.erase i, ((Ω0.card : ℝ) / (q : ℝ) ^ 2) =
        ((G : ℝ) - 1) * ((Ω0.card : ℝ) / (q : ℝ) ^ 2) := fun i ↦ by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hG, Nat.cast_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  let m0 : ℝ := (G : ℝ) / (q : ℝ)
  let S_low := Ω0.filter fun ω ↦ X ω ≤ (G : ℝ) / (2 * (q : ℝ))
  have hvar_sum : ∑ ω ∈ Ω0, (X ω - m0) ^ 2 ≤ (G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) := by
    have hexp : ∑ ω ∈ Ω0, (X ω - m0) ^ 2 =
        (∑ ω ∈ Ω0, (X ω) ^ 2) - 2 * m0 * (∑ ω ∈ Ω0, X ω) + (Ω0.card : ℝ) * m0 ^ 2 := by
      have hterm : ∀ ω, (X ω - m0) ^ 2 = (X ω) ^ 2 - 2 * m0 * X ω + m0 ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hsum_X]
    have hcancel :
        ((G : ℝ) * ((G : ℝ) - 1)) * ((Ω0.card : ℝ) / (q : ℝ) ^ 2) -
          2 * m0 * ((G : ℝ) * (Ω0.card : ℝ) / (q : ℝ)) + (Ω0.card : ℝ) * m0 ^ 2 =
          -(G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) ^ 2 := by
      dsimp only [m0]; field_simp [hqposR.ne']; ring
    have hneg : -(G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) ^ 2 ≤ 0 := by
      have hnn : 0 ≤ (G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) ^ 2 := by positivity
      calc -(G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) ^ 2
          = -((G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) ^ 2) := by ring
        _ ≤ 0 := neg_nonpos.mpr hnn
    linarith
  have hSlow_bound : (S_low.card : ℝ) * (m0 / 2) ^ 2 ≤ (G : ℝ) * (Ω0.card : ℝ) / (q : ℝ) := by
    have h1 : (S_low.card : ℝ) * (m0 / 2) ^ 2 ≤ ∑ ω ∈ S_low, (X ω - m0) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ω hω ↦ ?_
      have hle : X ω ≤ m0 / 2 := by
        have := (Finset.mem_filter.mp hω).2
        dsimp only [m0]; linarith [show (G : ℝ) / (2 * (q : ℝ)) = (G : ℝ) / (q : ℝ) / 2 by ring]
      have hdiff' : m0 / 2 ≤ m0 - X ω := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) hdiff' 2
      linarith [show (X ω - m0) ^ 2 = (m0 - X ω) ^ 2 by ring]
    exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ sq_nonneg _)).trans hvar_sum)
  have hm0_pos : 0 < m0 := div_pos (Nat.cast_pos.mpr hG) hqposR
  have hden : 0 < (m0 / 2) ^ 2 := by positivity
  have h := (le_div_iff₀ hden).mpr hSlow_bound
  have hrhs : ((G : ℝ) * (Ω0.card : ℝ) / (q : ℝ)) / (m0 / 2) ^ 2 =
      (4 * (q : ℝ) / (G : ℝ)) * (Ω0.card : ℝ) := by
    dsimp only [m0]
    have hGne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hqposR.ne', hGne]; ring
  rwa [hrhs] at h

/-- Remark at the end of Appendix A (`q ∣ s`): when `a` ranges uniformly over the nonzero vectors
of the hyperplane `H_d = {a : Fin n → ZMod q | ⟨d, a⟩ = 0}` (`n ≥ 2`) and `z` ranges uniformly
over `(ZMod q)^n`, there exists `(a, z)` yielding a `(p, n, ⌈G / (8 A)⌉)`-exact locally dense
sublattice. -/
private theorem exists_exactLocallyDense_of_sparsification_dvd {p : ℝ} (hp : 1 ≤ p)
    {m n q s : ℕ} [Fact q.Prime] (hqOdd : Odd q) {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : LinearIndependent ℝ (fun j : Fin n ↦ B.col j))
    {t : Fin m → ℝ} (ht_not : t ∉ colLatticeSubmodule B) {r : ℝ} (hr : 0 < r)
    (hAfin : (annoyingSet p (colLatticeSubmodule B) t r).Finite)
    (hq_lo : 2 * annoyingCount p (colLatticeSubmodule B) t r < q)
    (hq_hi : q < 4 * annoyingCount p (colLatticeSubmodule B) t r)
    (hGA : 64 * annoyingCount p (colLatticeSubmodule B) t r ≤
      goodCount p (colLatticeSubmodule B) t r)
    (hs_pos : 0 < s) (hs_min : ∀ z : ℕ, 0 < z → (z : ℤ) • t ∈ colLatticeSubmodule B → s ≤ z)
    {d : Fin n → ℤ} (hd : B *ᵥ (fun j ↦ (d j : ℝ)) = (s : ℤ) • t)
    (hdvd : q ∣ s) :
    ∃ (L' : Submodule ℤ (Fin m → ℝ)) (t' : Fin m → ℝ),
      L' ≤ colLatticeSubmodule B ∧
      IsExactLocallyDense p n (Nat.ceil ((goodCount p (colLatticeSubmodule B) t r : ℝ) /
        (8 * (annoyingCount p (colLatticeSubmodule B) t r : ℝ)))) L' t' := by
  classical
  have hp0 : 0 < p := by linarith
  have hqPrime : q.Prime := Fact.out
  have hqpos : 0 < q := hqPrime.pos
  have hqposR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  have hq3 : 3 ≤ q := by
    have h2 := hqPrime.two_le; obtain ⟨k, hk⟩ := hqOdd; omega
  set L := colLatticeSubmodule B
  set M := L ⊔ Submodule.span ℤ {t}
  set A := annoyingCount p L t r
  set G := goodCount p L t r
  have hA_ge1 : 1 ≤ A := one_le_annoyingCount hp0 hr hAfin
  have hqA : A < q := by omega
  have hG_ge64 : 64 ≤ G := by omega
  have hL_rank : IsRankLattice n L := isRankLattice_colLatticeSubmodule hB
  have hstL : (s : ℤ) • t ∈ L := (mem_colLatticeSubmodule_iff B _).mpr ⟨d, hd⟩
  have hM_lat : IsLattice M := isLattice_sup_zspan_of_pos_zsmul_mem hL_rank.isLattice
    (Nat.cast_pos.mpr hs_pos) hstL
  have hA_eq_M : A = openBallCount p (M : Set (Fin m → ℝ)) r :=
    annoyingCount_eq_openBallCount_sup p L t r
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · have hLbot : L = ⊥ := by
        rw [eq_bot_iff]; rintro v hv
        obtain ⟨x, rfl⟩ := (mem_colLatticeSubmodule_iff B v).mp hv
        simp [Matrix.mulVec_empty]
      have hst0 : (s : ℤ) • t = 0 := by rwa [hLbot, Submodule.mem_bot] at hstL
      have ht0 : t = 0 := by
        have hR : (s : ℝ) • t = 0 := by
          rwa [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at hst0
        exact (smul_eq_zero.mp hR).resolve_left (Nat.cast_ne_zero.mpr hs_pos.ne')
      exact ht_not (ht0 ▸ L.zero_mem)
    · have hG_le2 : G ≤ 2 := by
        let b0 : Fin m → ℝ := B.col 0
        have hb0_ne : b0 ≠ 0 := hB.ne_zero 0
        have hb0_pos : 0 < lpNorm p b0 := (lpNorm_pos_iff hp0).mpr hb0_ne
        have ht_span : t ∈ Submodule.span ℝ (Set.range fun j : Fin 1 ↦ B.col j) := by
          have hst : (s : ℝ) • t = (d 0 : ℝ) • b0 := by
            have h1 : (s : ℝ) • t = (s : ℤ) • t := by
              rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
            rw [h1, ← hd]
            ext i; simp [Matrix.mulVec, dotProduct, b0, Matrix.col, mul_comm]
          have ht_eq : t = ((d 0 : ℝ) / (s : ℝ)) • b0 := by
            have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
            have h2 := congr_arg (fun v ↦ (s : ℝ)⁻¹ • v) hst
            simp only [inv_smul_smul₀ hsR, smul_smul] at h2
            rwa [div_eq_inv_mul]
          rw [ht_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        obtain ⟨α, hα⟩ : ∃ α : ℝ, t = α • b0 := by
          rw [Set.range_unique, Submodule.mem_span_singleton] at ht_span
          exact ht_span.imp fun c hc ↦ hc.symm
        let c0 : ℝ := r / lpNorm p b0
        have hsub : goodSet p L t r ⊆ {(α + c0) • b0, (α - c0) • b0} := by
          intro v hv
          obtain ⟨hvL, hvr⟩ := mem_goodSet.mp hv
          obtain ⟨x, rfl⟩ := (mem_colLatticeSubmodule_iff B v).mp hvL
          have hveq : B *ᵥ (fun j : Fin 1 ↦ (x j : ℝ)) = (x 0 : ℝ) • b0 := by
            ext i; simp [Matrix.mulVec, dotProduct, b0, Matrix.col, mul_comm]
          rw [hveq, hα, ← sub_smul, lpNorm_smul hp0] at hvr
          have habs : |(x 0 : ℝ) - α| = c0 := eq_div_of_mul_eq hb0_pos.ne' hvr
          rw [hveq]
          rcases (abs_eq (div_pos hr hb0_pos).le).mp habs with hpos | hneg
          · left; congr 1; linarith
          · right; congr 1; linarith
        dsimp only [G]
        rw [goodCount_def]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
      omega
  let dMod : Fin n → ZMod q := fun j ↦ (d j : ZMod q)
  have hdMod_ne0 : dMod ≠ 0 := by
    intro hd0
    obtain ⟨y, hyL, hBy⟩ := mem_zsmul_colLattice_of_mod_q hd0
    obtain ⟨s', hs'⟩ := hdvd
    have hs'_pos : 0 < s' := by
      rcases Nat.eq_zero_or_pos s' with rfl | hpos
      · simp at hs'; omega
      · exact hpos
    have hsy : (q : ℤ) • ((s' : ℤ) • t) = (q : ℤ) • y := by
      rw [← mul_smul, ← Nat.cast_mul, ← hs', ← hd, hBy]
    have hst' : (s' : ℤ) • t = y := by
      have hR : (q : ℝ) • ((s' : ℤ) • t) = (q : ℝ) • y := by
        simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] using hsy
      exact smul_right_injective (Fin m → ℝ) hqposR.ne' hR
    have hle := hs_min s' hs'_pos (hst' ▸ hyL)
    nlinarith
  have hord_eq : ∀ k : ℤ, k • t ∈ L → (s : ℤ) ∣ k := fun k hk ↦ by
    have hmod_mem : (k % (s : ℤ)) • t ∈ L := by
      have hdiv := Int.mul_ediv_add_emod k (s : ℤ)
      have heq : (k % (s : ℤ)) • t = k • t - (k / (s : ℤ)) • ((s : ℤ) • t) := by
        rw [← mul_smul, ← sub_smul]; congr 1; linarith
      rw [heq]; exact L.sub_mem hk (L.smul_mem _ hstL)
    have hrem_nn : 0 ≤ k % (s : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hs_pos.ne')
    have hrem_lt : k % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hs_pos)
    have hrem0 : k % (s : ℤ) = 0 := by
      by_contra hne
      have hpos_nat : 0 < (k % (s : ℤ)).toNat := by omega
      have hmem_nat : (((k % (s : ℤ)).toNat : ℤ) • t) ∈ L := by
        rwa [Int.toNat_of_nonneg hrem_nn]
      have hge := hs_min (k % (s : ℤ)).toNat hpos_nat hmem_nat
      omega
    exact Int.dvd_of_emod_eq_zero hrem0
  let Hd : Finset (Fin n → ZMod q) := Finset.univ.filter fun a ↦ dotProduct dMod a = 0
  have hHd_card : Hd.card = q ^ (n - 1) := by
    have h1 := card_ortho_mul_eq (v := dMod) hdMod_ne0
    have hqn : q ^ n = q * q ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ']
    rw [hqn, mul_comm q] at h1
    exact Nat.eq_of_mul_eq_mul_right hqpos h1
  let Ω := Hd ×ˢ (Finset.univ : Finset (Fin n → ZMod q))
  let liftZ : (Fin n → ZMod q) → (Fin n → ℤ) := fun zM j ↦ ((zM j).val : ℤ)
  have hliftZ_cast : ∀ (zM : Fin n → ZMod q) (j : Fin n), ((liftZ zM j : ℤ) : ZMod q) = zM j :=
    fun zM j ↦ by simp [liftZ]
  have hst'_mem : ∀ ω ∈ Ω,
      (s : ℤ) • shiftedTarget B t (liftZ ω.2) ∈ sparsifiedSublattice B ω.1 := by
    rintro ⟨a, zM⟩ hω
    have ha_dot : dotProduct dMod a = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hω).1).2
    have heq : (s : ℤ) • shiftedTarget B t (liftZ zM) =
        B *ᵥ (fun j ↦ ((d - (s : ℤ) • liftZ zM) j : ℝ)) := by
      have hsub : B *ᵥ (fun j ↦ ((d - (s : ℤ) • liftZ zM) j : ℝ)) =
          B *ᵥ (fun j ↦ (d j : ℝ)) - (s : ℝ) • (B *ᵥ (fun j ↦ (liftZ zM j : ℝ))) := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; congr 1; funext j; simp
      rw [hsub, hd, ← Int.cast_smul_eq_zsmul ℝ (s : ℤ) t, Int.cast_natCast,
        ← Int.cast_smul_eq_zsmul ℝ (s : ℤ) (shiftedTarget B t (liftZ zM)), Int.cast_natCast,
        shiftedTarget_def]
      exact smul_sub (s : ℝ) t (B *ᵥ (fun j ↦ (liftZ zM j : ℝ)))
    rw [heq, mulVec_mem_sparsifiedSublattice_iff' hB]
    have hs0 : ((s : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff s q).mpr hdvd
    have hvec : (fun j ↦ (((d - (s : ℤ) • liftZ zM) j : ℤ) : ZMod q)) = dMod := by
      funext j
      simp only [dMod, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
        hs0, zero_mul, sub_zero]
    rw [hvec, ha_dot]
  let Hd0 : Finset (Fin n → ZMod q) := Hd.erase 0
  have h0_Hd : (0 : Fin n → ZMod q) ∈ Hd := by simp [Hd]
  have hHd0_card : Hd0.card = q ^ (n - 1) - 1 := by
    rw [Finset.card_erase_of_mem h0_Hd, hHd_card]
  have hHd0_pos : 0 < Hd0.card := by
    have : 2 ≤ q ^ (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      calc 2 ≤ q := by omega
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (n - 1) := Nat.pow_le_pow_right hqpos h1
    omega
  let Ω0 := Hd0 ×ˢ (Finset.univ : Finset (Fin n → ZMod q))
  have hΩ0_card : Ω0.card = Hd0.card * q ^ n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, ZMod.card]
  have hΩ0_sub : Ω0 ⊆ Ω := Finset.product_subset_product (Finset.erase_subset _ _) Finset.Subset.rfl
  have hΩ0_pos : (0 : ℝ) < (Ω0.card : ℝ) := by
    rw [hΩ0_card]; exact Nat.cast_pos.mpr (mul_pos hHd0_pos (pow_pos hqpos n))
  let A2 : Set (Fin m → ℝ) := annoyingSet p L t r \ {0}
  have hA2_fin : A2.Finite := hAfin.sdiff
  have h0_mem : (0 : Fin m → ℝ) ∈ annoyingSet p L t r := zero_mem_annoyingSet hp0 L t hr
  have hA2_card : hA2_fin.toFinset.card + 1 = A := by
    dsimp only [A]
    rw [annoyingCount_def, ← Set.ncard_eq_toFinset_card A2 hA2_fin]
    exact Set.ncard_sdiff_singleton_add_one h0_mem hAfin
  have hbad_w : ∀ w ∈ hA2_fin.toFinset,
      q * (Ω0.filter fun ω ↦ w ∈ sparsifiedSublattice B ω.1 ⊔
          Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)}).card ≤ Ω0.card := by
    intro w hwS
    have hwA2 : w ∈ A2 := hA2_fin.mem_toFinset.mp hwS
    have hw0 : w ≠ 0 := hwA2.2
    have hwA : w ∈ annoyingSet p L t r := hwA2.1
    rw [mem_annoyingSet] at hwA
    have hwnorm : lpNorm p w < r := hwA.2
    obtain ⟨y0, hy0L, k0, hw_eq0⟩ := hwA.1
    let k : ℤ := k0 % (s : ℤ)
    have hk_nn : 0 ≤ k := Int.emod_nonneg k0 (Int.natCast_ne_zero.mpr hs_pos.ne')
    have hk_lt : k < (s : ℤ) := Int.emod_lt_of_pos k0 (Nat.cast_pos.mpr hs_pos)
    let y : Fin m → ℝ := y0 - (k0 / (s : ℤ)) • ((s : ℤ) • t)
    have hyL : y ∈ L := L.sub_mem hy0L (L.smul_mem _ hstL)
    have hw_eq : w = y - k • t := by
      have hdiv := Int.mul_ediv_add_emod k0 (s : ℤ)
      rw [hw_eq0]; dsimp only [y, k]; rw [← mul_smul, sub_sub, ← add_smul]; congr 2; linarith
    obtain ⟨x, hx_eq⟩ := (mem_colLatticeSubmodule_iff B y).mp hyL
    have hmem_iff : ∀ ω ∈ Ω0,
        w ∈ sparsifiedSublattice B ω.1 ⊔ Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)} ↔
          dotProduct (fun j ↦ ((x j : ZMod q) - (k : ZMod q) * ω.2 j)) ω.1 = 0 := by
      intro ω hω
      have hst'_ω := hst'_mem ω (hΩ0_sub hω)
      have hw_shift : w = B *ᵥ (fun j ↦ ((x - k • liftZ ω.2) j : ℝ)) -
          k • shiftedTarget B t (liftZ ω.2) := by
        have hsub : B *ᵥ (fun j ↦ ((x - k • liftZ ω.2) j : ℝ)) =
            B *ᵥ (fun j ↦ (x j : ℝ)) - (k : ℝ) • (B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ))) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
          congr 1; funext j; simp
        rw [hsub, Int.cast_smul_eq_zsmul ℝ, hx_eq, hw_eq, shiftedTarget_def, smul_sub]
        abel
      have hstep1 :
          w ∈ sparsifiedSublattice B ω.1 ⊔ Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)} ↔
            B *ᵥ (fun j ↦ ((x - k • liftZ ω.2) j : ℝ)) ∈ sparsifiedSublattice B ω.1 := by
        constructor
        · intro hwM'
          obtain ⟨y', hy'L', e0, hw_e0⟩ :=
            (mem_sup_zspan_iff' (sparsifiedSublattice B ω.1) _ w).mp hwM'
          let e : ℤ := e0 % (s : ℤ)
          have he_nn : 0 ≤ e := Int.emod_nonneg e0 (Int.natCast_ne_zero.mpr hs_pos.ne')
          have he_lt : e < (s : ℤ) := Int.emod_lt_of_pos e0 (Nat.cast_pos.mpr hs_pos)
          let y1 : Fin m → ℝ := y' - (e0 / (s : ℤ)) • ((s : ℤ) • shiftedTarget B t (liftZ ω.2))
          have hy1L' : y1 ∈ sparsifiedSublattice B ω.1 :=
            (sparsifiedSublattice B ω.1).sub_mem hy'L'
              ((sparsifiedSublattice B ω.1).smul_mem _ hst'_ω)
          have hw_e : w = y1 - e • shiftedTarget B t (liftZ ω.2) := by
            have hdiv := Int.mul_ediv_add_emod e0 (s : ℤ)
            rw [hw_e0]; dsimp only [y1, e]; rw [← mul_smul, sub_sub, ← add_smul]; congr 2; linarith
          have hdiff_eq : B *ᵥ (fun j ↦ ((x - k • liftZ ω.2) j : ℝ)) - y1 =
              (k - e) • shiftedTarget B t (liftZ ω.2) := by
            rw [sub_smul]
            have : B *ᵥ (fun j ↦ ((x - k • liftZ ω.2) j : ℝ)) -
                k • shiftedTarget B t (liftZ ω.2) = y1 - e • shiftedTarget B t (liftZ ω.2) :=
              hw_shift.symm.trans hw_e
            exact eq_sub_of_add_eq (by linear_combination this)
          have hBzL : B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ)) ∈ L :=
            (mem_colLatticeSubmodule_iff B _).mpr ⟨_, rfl⟩
          have hke_t : (k - e) • t ∈ L := by
            have h1 : (k - e) • shiftedTarget B t (liftZ ω.2) ∈ L := by
              rw [← hdiff_eq]
              exact L.sub_mem ((mem_colLatticeSubmodule_iff B _).mpr ⟨_, rfl⟩)
                (sparsifiedSublattice_le_colLattice B ω.1 hy1L')
            have h2 : (k - e) • t = (k - e) • shiftedTarget B t (liftZ ω.2) +
                (k - e) • (B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ))) := by
              rw [shiftedTarget_def, smul_sub]; abel
            rw [h2]; exact L.add_mem h1 (L.smul_mem _ hBzL)
          have hke0 : k = e := by
            obtain ⟨c, hc⟩ := hord_eq (k - e) hke_t
            have hc0 : c = 0 := by nlinarith
            rw [hc0, mul_zero] at hc
            linarith
          have hsub0 : B *ᵥ (fun j ↦ ((x - k • liftZ ω.2) j : ℝ)) - y1 = 0 := by
            rw [hdiff_eq, hke0, sub_self, zero_smul]
          rwa [sub_eq_zero.mp hsub0]
        · intro hmem
          rw [mem_sup_zspan_iff']
          exact ⟨_, hmem, k, hw_shift⟩
      rw [hstep1, mulVec_mem_sparsifiedSublattice_iff' hB]
      have hvec_eq : (fun j ↦ (((x - k • liftZ ω.2) j : ℤ) : ZMod q)) =
          fun j ↦ ((x j : ZMod q) - (k : ZMod q) * ω.2 j) := by
        funext j; simp [hliftZ_cast]
      rw [hvec_eq]
    by_cases hk0 : (k : ZMod q) = 0
    · let xMod : Fin n → ZMod q := fun j ↦ (x j : ZMod q)
      have hx_indep : ∀ c : ZMod q, xMod ≠ c • dMod := by
        intro c hc
        obtain ⟨k', hk'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k q).mp hk0
        obtain ⟨s', hs'⟩ := hdvd
        let cZ : ℤ := c.val
        have hdiff0 : (fun j ↦ ((x - cZ • d) j : ZMod q)) = 0 := by
          funext j
          have hj := congr_fun hc j
          have hcZ : (cZ : ZMod q) = c := by simp [cZ]
          simp only [xMod, dMod, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub,
            Int.cast_mul, hcZ] at hj ⊢
          exact sub_eq_zero.mpr hj
        obtain ⟨u, huL, hBu⟩ := mem_zsmul_colLattice_of_mod_q hdiff0
        let vM : Fin m → ℝ := u + (cZ * (s' : ℤ) - k') • t
        have hvM : vM ∈ M :=
          M.add_mem ((le_sup_left : L ≤ M) huL)
            ((le_sup_right : Submodule.span ℤ {t} ≤ M)
              (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        have hwu : w = (q : ℤ) • vM := by
          have hBx : B *ᵥ (fun j ↦ (x j : ℝ)) =
              cZ • (B *ᵥ (fun j ↦ (d j : ℝ))) + (q : ℤ) • u := by
            have h1 : B *ᵥ (fun j ↦ ((x - cZ • d) j : ℝ)) =
                B *ᵥ (fun j ↦ (x j : ℝ)) - (cZ : ℝ) • (B *ᵥ (fun j ↦ (d j : ℝ))) := by
              rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
              congr 1; funext j; simp
            rw [h1, Int.cast_smul_eq_zsmul ℝ] at hBu
            exact eq_add_of_sub_eq' hBu
          rw [hw_eq, ← hx_eq, hBx, hd]
          dsimp only [vM]
          have h1 : (q : ℤ) • (cZ * (s' : ℤ)) • t = cZ • (s : ℤ) • t := by
            rw [← mul_smul, ← mul_smul, hs', Nat.cast_mul]
            congr 1; ring
          have h2 : (q : ℤ) • k' • t = k • t := by
            rw [← mul_smul, ← hk']
          have h3 : (q : ℤ) • vM = (q : ℤ) • u + (cZ • (s : ℤ) • t - k • t) := by
            dsimp only [vM]
            rw [smul_add, sub_smul, smul_sub, h1, h2]
          rw [h3]
          abel
        have hv0 : vM ≠ 0 := fun h ↦ hw0 (by rw [hwu, h, smul_zero])
        have hqnorm : lpNorm p ((q : ℝ) • vM) ≤ r := by
          rw [← Int.cast_natCast (R := ℝ) q, Int.cast_smul_eq_zsmul ℝ, ← hwu]
          exact hwnorm.le
        have h2q := two_mul_sub_one_le_openBallCount_of_mem_smul hp hM_lat hqpos hvM hv0 hqnorm
        rw [← hA_eq_M] at h2q
        omega
      have hfil_eq :
          (Ω0.filter fun ω ↦ w ∈ sparsifiedSublattice B ω.1 ⊔
              Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)}) =
          (Hd0.filter fun a ↦ dotProduct xMod a = 0) ×ˢ
            (Finset.univ : Finset (Fin n → ZMod q)) := by
        ext ⟨a, zM⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, Ω0]
        constructor
        · rintro ⟨ha, hmem⟩
          refine ⟨ha, ?_⟩
          have h1 := (hmem_iff (a, zM) (Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩)).mp hmem
          simpa [xMod, hk0] using h1
        · rintro ⟨ha, hdot⟩
          refine ⟨ha, (hmem_iff (a, zM) (Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩)).mpr ?_⟩
          simpa [xMod, hk0] using hdot
      rw [hfil_eq, Finset.card_product, Finset.card_univ, Fintype.card_pi_const, ZMod.card,
        hΩ0_card, card_Hd_ortho hn_ge2 hdMod_ne0 hx_indep, hHd0_card, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have hqn1 : q * q ^ (n - 2) = q ^ (n - 1) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have hpow_pos : 1 ≤ q ^ (n - 2) := Nat.one_le_pow _ _ hqpos
      zify [hpow_pos, show 1 ≤ q ^ (n - 1) by exact Nat.one_le_pow _ _ hqpos]
      have hqn1Z : (q : ℤ) * (q : ℤ) ^ (n - 2) = (q : ℤ) ^ (n - 1) := by exact_mod_cast hqn1
      nlinarith
    · have hfiber : ∀ a ∈ Hd0,
          (Finset.univ.filter fun zM : Fin n → ZMod q ↦
            dotProduct (fun j ↦ ((x j : ZMod q) - (k : ZMod q) * zM j)) a = 0).card =
            q ^ (n - 1) := by
        intro a ha
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        have heq_fil :
            (Finset.univ.filter fun zM : Fin n → ZMod q ↦
              dotProduct (fun j ↦ ((x j : ZMod q) - (k : ZMod q) * zM j)) a = 0) =
            (Finset.univ.filter fun zM : Fin n → ZMod q ↦
              dotProduct zM a = (k : ZMod q)⁻¹ * dotProduct (fun j ↦ (x j : ZMod q)) a) := by
          ext zM
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsplit : dotProduct (fun j ↦ ((x j : ZMod q) - (k : ZMod q) * zM j)) a =
              dotProduct (fun j ↦ (x j : ZMod q)) a - (k : ZMod q) * dotProduct zM a := by
            change dotProduct ((fun j ↦ (x j : ZMod q)) - (k : ZMod q) • zM) a = _
            rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
          rw [hsplit, sub_eq_zero]
          constructor
          · intro h1; rw [h1, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
          · intro h1; rw [h1, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
        rw [heq_fil]
        exact card_z_affine (by omega) ha0 _
      have hcard_eq :
          (Ω0.filter fun ω ↦ w ∈ sparsifiedSublattice B ω.1 ⊔
              Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)}).card =
            Hd0.card * q ^ (n - 1) := by
        have h1 :
            (Ω0.filter fun ω ↦ w ∈ sparsifiedSublattice B ω.1 ⊔
                Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)}).card =
            ∑ a ∈ Hd0, (Finset.univ.filter fun zM : Fin n → ZMod q ↦
              dotProduct (fun j ↦ ((x j : ZMod q) - (k : ZMod q) * zM j)) a = 0).card := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun zM _ ↦ ?_
          simp only [hmem_iff (a, zM) (Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩)]
        rw [h1, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
      rw [hcard_eq, hΩ0_card]
      have hqn : q * q ^ (n - 1) = q ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]
      have hcalc : q * (Hd0.card * q ^ (n - 1)) = Hd0.card * q ^ n := by
        calc q * (Hd0.card * q ^ (n - 1))
            = Hd0.card * (q * q ^ (n - 1)) := by ring
          _ = Hd0.card * q ^ n := by rw [hqn]
      exact hcalc.le
  have hGfin : (goodSet p L t r).Finite := finite_goodSet hp hL_rank.isLattice t r
  have hGcard : hGfin.toFinset.card = G := by
    dsimp only [G]
    rw [goodCount_def, Set.ncard_eq_toFinset_card _ hGfin]
  let eG : Fin G ≃ hGfin.toFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hGcard])).symm
  let v : Fin G → (Fin m → ℝ) := fun i ↦ (eG i).1
  have hv_good : ∀ i : Fin G, v i ∈ L ∧ lpNorm p (v i - t) = r := fun i ↦
    mem_goodSet.mp (hGfin.mem_toFinset.mp (eG i).2)
  have hv_inj : Function.Injective v := fun i₁ i₂ h ↦ eG.injective (Subtype.ext h)
  let x : Fin G → (Fin n → ℤ) := fun i ↦
    ((mem_colLatticeSubmodule_iff B (v i)).mp (hv_good i).1).choose
  have hx_eq : ∀ i : Fin G, B *ᵥ (fun j ↦ (x i j : ℝ)) = v i := fun i ↦
    ((mem_colLatticeSubmodule_iff B (v i)).mp (hv_good i).1).choose_spec
  let xMod : Fin G → (Fin n → ZMod q) := fun i j ↦ (x i j : ZMod q)
  have hdiff_indep : ∀ i j : Fin G, i ≠ j → ∀ c : ZMod q, xMod i - xMod j ≠ c • dMod := by
    intro i j hij c hc
    obtain ⟨s', hs'⟩ := hdvd
    let cZ : ℤ := c.val
    have hvec0 : (fun l ↦ (((x i - x j) - cZ • d) l : ZMod q)) = 0 := by
      funext l
      have hl := congr_fun hc l
      have hcZ : (cZ : ZMod q) = c := by simp [cZ]
      simp only [xMod, dMod, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
        Int.cast_mul, hcZ] at hl ⊢
      exact sub_eq_zero.mpr hl
    obtain ⟨u, huL, hBu⟩ := mem_zsmul_colLattice_of_mod_q hvec0
    have hdiff_v : v i - v j = (q : ℤ) • (u + (cZ * (s' : ℤ)) • t) := by
      have h1 : B *ᵥ (fun l ↦ (((x i - x j) - cZ • d) l : ℝ)) =
          (v i - v j) - cZ • ((s : ℤ) • t) := by
        rw [← hx_eq i, ← hx_eq j, ← hd]
        have hsub1 : B *ᵥ (fun l ↦ ((x i - x j) l : ℝ)) =
            B *ᵥ (fun l ↦ (x i l : ℝ)) - B *ᵥ (fun l ↦ (x j l : ℝ)) := by
          rw [← Matrix.mulVec_sub]; congr 1; funext l; simp
        have hsub2 : B *ᵥ (fun l ↦ (((x i - x j) - cZ • d) l : ℝ)) =
            B *ᵥ (fun l ↦ ((x i - x j) l : ℝ)) - (cZ : ℝ) • (B *ᵥ (fun l ↦ (d l : ℝ))) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
          congr 1; funext l; simp
        rw [hsub2, hsub1, Int.cast_smul_eq_zsmul ℝ]
      rw [h1] at hBu
      have h2 : v i - v j = cZ • ((s : ℤ) • t) + (q : ℤ) • u := by
        have hsub_add := eq_add_of_sub_eq hBu
        rw [add_comm] at hsub_add
        exact hsub_add
      rw [h2, smul_add, ← mul_smul, ← mul_smul]
      have h3 : (q : ℤ) * (cZ * (s' : ℤ)) = cZ * (s : ℤ) := by
        rw [hs', Nat.cast_mul]; ring
      rw [h3, add_comm]
    have hdep_M : ∃ k' : ℤ, ∃ w' ∈ M, v i - t = k' • (v j - t) + (q : ℤ) • w' := by
      refine ⟨1, u + (cZ * (s' : ℤ)) • t,
        M.add_mem ((le_sup_left : L ≤ M) huL)
          ((le_sup_right : Submodule.span ℤ {t} ≤ M)
            (Submodule.smul_mem _ _ (Submodule.subset_span rfl))),
        ?_⟩
      rw [one_smul, ← hdiff_v]; abel
    have hne_pos : v i - t ≠ v j - t := fun heq ↦ hij (hv_inj (sub_left_inj.mp heq))
    have hne_neg : v i - t ≠ -(v j - t) := by
      intro hneg
      have h2tL : (2 : ℤ) • t ∈ L := by
        have heq : (2 : ℤ) • t = v i + v j := by
          rw [two_smul]
          funext l
          have hl := congr_fun hneg l
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hl ⊢
          linarith
        rw [heq]; exact L.add_mem (hv_good i).1 (hv_good j).1
      have hle2 := hs_min 2 (by norm_num) h2tL
      have hq_le_s : q ≤ s := by
        have hs'_pos : 0 < s' := by
          rcases Nat.eq_zero_or_pos s' with rfl | hpos
          · simp at hs'; omega
          · exact hpos
        nlinarith
      omega
    have hqle := le_openBallCount_of_sub_smul_mem_smul hp hM_lat hr
      (M.sub_mem ((le_sup_left : L ≤ M) (hv_good j).1)
        ((le_sup_right : Submodule.span ℤ {t} ≤ M) (Submodule.subset_span rfl)))
      (hv_good i).2 (hv_good j).2 hne_pos hne_neg hq3 hqOdd hdep_M
    rw [← hA_eq_M] at hqle
    omega
  let ind : Fin G → (Fin n → ZMod q) × (Fin n → ZMod q) → ℝ :=
    fun i ω ↦ if dotProduct (xMod i - ω.2) ω.1 = 0 then 1 else 0
  let X : (Fin n → ZMod q) × (Fin n → ZMod q) → ℝ := fun ω ↦ ∑ i : Fin G, ind i ω
  let S_low : Finset ((Fin n → ZMod q) × (Fin n → ZMod q)) :=
    Ω0.filter fun ω ↦ X ω ≤ (G : ℝ) / (2 * (q : ℝ))
  have hSlow_le : (S_low.card : ℝ) ≤ (4 * (q : ℝ) / (G : ℝ)) * (Ω0.card : ℝ) :=
    dvd_chebyshev_low_count hn_ge2 (by omega : 1 ≤ G) hdMod_ne0 hdiff_indep
  let S_bad : Finset ((Fin n → ZMod q) × (Fin n → ZMod q)) :=
    hA2_fin.toFinset.biUnion fun w ↦
      Ω0.filter fun ω ↦ w ∈ sparsifiedSublattice B ω.1 ⊔
        Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)}
  have hSbad_le : (S_bad.card : ℝ) ≤ (((A : ℝ) - 1) / (q : ℝ)) * (Ω0.card : ℝ) := by
    have h1 : S_bad.card ≤ ∑ w ∈ hA2_fin.toFinset,
        (Ω0.filter fun ω ↦ w ∈ sparsifiedSublattice B ω.1 ⊔
          Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)}).card := Finset.card_biUnion_le
    have h2 : (q : ℝ) * (S_bad.card : ℝ) ≤ ((A : ℝ) - 1) * (Ω0.card : ℝ) := by
      have hnat : q * S_bad.card ≤ hA2_fin.toFinset.card * Ω0.card := by
        calc q * S_bad.card
            ≤ q * ∑ w ∈ hA2_fin.toFinset,
                (Ω0.filter fun ω ↦ w ∈ sparsifiedSublattice B ω.1 ⊔
                  Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)}).card :=
                Nat.mul_le_mul_left q h1
          _ = ∑ w ∈ hA2_fin.toFinset, q *
                (Ω0.filter fun ω ↦ w ∈ sparsifiedSublattice B ω.1 ⊔
                  Submodule.span ℤ {shiftedTarget B t (liftZ ω.2)}).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _w ∈ hA2_fin.toFinset, Ω0.card := Finset.sum_le_sum hbad_w
          _ = hA2_fin.toFinset.card * Ω0.card := by rw [Finset.sum_const, smul_eq_mul]
      have hR : (q : ℝ) * (S_bad.card : ℝ) ≤ (hA2_fin.toFinset.card : ℝ) * (Ω0.card : ℝ) := by
        exact_mod_cast hnat
      have hcard_eq : (hA2_fin.toFinset.card : ℝ) = (A : ℝ) - 1 := by
        have : (hA2_fin.toFinset.card : ℝ) + 1 = (A : ℝ) := by exact_mod_cast hA2_card
        linarith
      rwa [hcard_eq] at hR
    rw [div_mul_eq_mul_div, le_div_iff₀' hqposR]
    exact h2
  have hunion_lt : ((S_bad ∪ S_low).card : ℝ) < (Ω0.card : ℝ) := by
    have h1 : ((S_bad ∪ S_low).card : ℝ) ≤ (S_bad.card : ℝ) + (S_low.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S_bad S_low
    have hA_R : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_ge1
    have hG_R : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_loR : 2 * (A : ℝ) < (q : ℝ) := by exact_mod_cast hq_lo
    have hq_hiR : (q : ℝ) < 4 * (A : ℝ) := by exact_mod_cast hq_hi
    have hGA_R : 64 * (A : ℝ) ≤ (G : ℝ) := by exact_mod_cast hGA
    have hf1 : ((A : ℝ) - 1) / (q : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hqposR two_pos]; linarith
    have hf2 : 4 * (q : ℝ) / (G : ℝ) < 1 / 4 := by
      rw [div_lt_div_iff₀ hG_R (by norm_num)]; linarith
    have hsum_lt : ((A : ℝ) - 1) / (q : ℝ) + 4 * (q : ℝ) / (G : ℝ) < 1 := by linarith
    calc ((S_bad ∪ S_low).card : ℝ)
        ≤ (S_bad.card : ℝ) + (S_low.card : ℝ) := h1
      _ ≤ (((A : ℝ) - 1) / (q : ℝ) + 4 * (q : ℝ) / (G : ℝ)) * (Ω0.card : ℝ) := by
          linarith [hSbad_le, hSlow_le]
      _ < 1 * (Ω0.card : ℝ) := mul_lt_mul_of_pos_right hsum_lt hΩ0_pos
      _ = (Ω0.card : ℝ) := one_mul _
  have hex_good : ∃ ω ∈ Ω0, ω ∉ S_bad ∧ ω ∉ S_low := by
    by_contra hno
    push Not at hno
    have hsub : Ω0 ⊆ S_bad ∪ S_low := fun ω hω ↦ by
      rw [Finset.mem_union]
      by_cases h1 : ω ∈ S_bad
      · exact Or.inl h1
      · exact Or.inr (hno ω hω h1)
    have hle : (Ω0.card : ℝ) ≤ ((S_bad ∪ S_low).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  obtain ⟨ω, hω0, hω_not_bad, hω_not_low⟩ := hex_good
  let L' := sparsifiedSublattice B ω.1
  let t' := shiftedTarget B t (liftZ ω.2)
  have hL'_rank : IsRankLattice n L' := isRankLattice_sparsifiedSublattice hqpos hB ω.1
  have hM'_le_M : L' ⊔ Submodule.span ℤ {t'} ≤ M := by
    refine sup_le ((sparsifiedSublattice_le_colLattice B ω.1).trans le_sup_left) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have h_tM : t ∈ M := (le_sup_right : Submodule.span ℤ {t} ≤ M) (Submodule.subset_span rfl)
    have h_BzL : B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ)) ∈ L :=
      (mem_colLatticeSubmodule_iff B _).mpr ⟨_, rfl⟩
    dsimp only [t']; rw [shiftedTarget_def]
    exact M.sub_mem h_tM ((le_sup_left : L ≤ M) h_BzL)
  have hno_short : ∀ w ∈ L' ⊔ Submodule.span ℤ {t'}, w ≠ 0 → r ≤ lpNorm p w := by
    intro w hwM' hw0
    by_contra hlt
    push Not at hlt
    have hwA2 : w ∈ A2 :=
      ⟨(annoyingSet_eq_openBall_sup p L t r).symm ▸ ⟨hM'_le_M hwM', hlt⟩, hw0⟩
    apply hω_not_bad
    exact Finset.mem_biUnion.mpr ⟨w, hA2_fin.mem_toFinset.mpr hwA2,
      Finset.mem_filter.mpr ⟨hω0, hwM'⟩⟩
  have hX_gt : (G : ℝ) / (8 * (A : ℝ)) < X ω := by
    have hnot : ¬ X ω ≤ (G : ℝ) / (2 * (q : ℝ)) := fun hle ↦
      hω_not_low (Finset.mem_filter.mpr ⟨hω0, hle⟩)
    push Not at hnot
    have hG_R : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_R : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_ge1
    have hq_hiR : (q : ℝ) < 4 * (A : ℝ) := by exact_mod_cast hq_hi
    have hden1 : (0 : ℝ) < 2 * (q : ℝ) := by positivity
    have h2q_lt : 2 * (q : ℝ) < 8 * (A : ℝ) := by linarith
    have hlt : (G : ℝ) / (8 * (A : ℝ)) < (G : ℝ) / (2 * (q : ℝ)) :=
      div_lt_div_of_pos_left hG_R hden1 h2q_lt
    exact hlt.trans hnot
  have hX_pos : 0 < X ω := lt_trans (by positivity) hX_gt
  have hex_close : ∃ u ∈ L', lpNorm p (u - t') = r := by
    have hex_i : ∃ i : Fin G, ind i ω ≠ 0 := by
      by_contra h; push Not at h
      have : X ω = 0 := Finset.sum_eq_zero fun i _ ↦ h i
      linarith
    obtain ⟨i, hi⟩ := hex_i
    have hdot : dotProduct (xMod i - ω.2) ω.1 = 0 := by
      by_contra hne
      apply hi
      dsimp only [ind]
      simp only [hne, ↓reduceIte]
    let u := v i - B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ))
    have huL' : u ∈ L' := by
      have heq : u = B *ᵥ (fun j ↦ ((x i - liftZ ω.2) j : ℝ)) := by
        dsimp only [u]; rw [← hx_eq i, ← Matrix.mulVec_sub]; congr 1; funext j; simp
      rw [heq, mulVec_mem_sparsifiedSublattice_iff' hB]
      have hvec : (fun j ↦ (((x i - liftZ ω.2) j : ℤ) : ZMod q)) = xMod i - ω.2 := by
        funext j; simp [xMod, hliftZ_cast]
      rwa [hvec]
    refine ⟨u, huL', ?_⟩
    have hdiff : u - t' = v i - t := by
      dsimp only [u, t']; rw [shiftedTarget_def]; abel
    rw [hdiff, (hv_good i).2]
  have ht'_not : t' ∉ L' := by
    intro ht'L'
    have htL : t ∈ L := by
      have h1 : t = t' + B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ)) := by
        dsimp only [t']; rw [shiftedTarget_def]; abel
      rw [h1]
      exact L.add_mem (sparsifiedSublattice_le_colLattice B ω.1 ht'L')
        ((mem_colLatticeSubmodule_iff B _).mpr ⟨_, rfl⟩)
    exact ht_not htL
  have hdist_eq : distToLattice p t' L' = r := by
    apply le_antisymm
    · obtain ⟨u, huL', hur⟩ := hex_close
      exact (distToLattice_le_lpNorm_sub p t' huL').trans_eq hur
    · obtain ⟨u, huL', hur⟩ := exists_mem_lpNorm_sub_eq_distToLattice hp t' hL'_rank.isLattice
      rw [← hur]
      have hmem : u - t' ∈ L' ⊔ Submodule.span ℤ {t'} :=
        Submodule.sub_mem _ ((le_sup_left : L' ≤ L' ⊔ Submodule.span ℤ {t'}) huL')
          ((le_sup_right : Submodule.span ℤ {t'} ≤ L' ⊔ Submodule.span ℤ {t'})
            (Submodule.subset_span rfl))
      have hne0 : u - t' ≠ 0 := fun h0 ↦ ht'_not ((sub_eq_zero.mp h0) ▸ huL')
      exact hno_short (u - t') hmem hne0
  have hcvp_ge : X ω ≤ ((cvpSet p t' L').ncard : ℝ) := by
    let S_hit : Finset (Fin G) := Finset.univ.filter fun i ↦ dotProduct (xMod i - ω.2) ω.1 = 0
    have hX_eq_card : X ω = (S_hit.card : ℝ) := by
      change (∑ i : Fin G, if dotProduct (xMod i - ω.2) ω.1 = 0 then (1 : ℝ) else 0) = _
      rw [Finset.sum_boole]
    rw [hX_eq_card]
    norm_cast
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun i : Fin G ↦ v i - B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ)))
      ?_ ?_ (cvpSet_finite hp t' hL'_rank.isLattice)
    · intro i hi
      have hdot : dotProduct (xMod i - ω.2) ω.1 = 0 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have huL' : v i - B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ)) ∈ L' := by
        have heq : v i - B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ)) =
            B *ᵥ (fun j ↦ ((x i - liftZ ω.2) j : ℝ)) := by
          rw [← hx_eq i, ← Matrix.mulVec_sub]; congr 1; funext j; simp
        rw [heq, mulVec_mem_sparsifiedSublattice_iff' hB]
        have hvec : (fun j ↦ (((x i - liftZ ω.2) j : ℤ) : ZMod q)) = xMod i - ω.2 := by
          funext j; simp [xMod, hliftZ_cast]
        rwa [hvec]
      rw [cvpSet_def]
      refine ⟨huL', ?_⟩
      have hdiff : (v i - B *ᵥ (fun j ↦ (liftZ ω.2 j : ℝ))) - t' = v i - t := by
        dsimp only [t']; rw [shiftedTarget_def]; abel
      rw [hdiff, (hv_good i).2, hdist_eq]
    · intro i₁ _ i₂ _ heq
      exact hv_inj (sub_left_inj.mp heq)
  refine ⟨L', t', sparsifiedSublattice_le_colLattice B ω.1, ?_⟩
  rw [isExactLocallyDense_def]
  refine ⟨hp, by omega, hL'_rank, ht'_not, ?_, ?_, ?_⟩
  · exact Nat.ceil_le.mpr (hX_gt.le.trans hcvp_ge)
  · rw [hdist_eq]
    obtain ⟨w, hwL', hw0, hwnorm⟩ :=
      exists_mem_lpNorm_eq_minDist hp0 hL'_rank.isLattice (hL'_rank.ne_bot (by omega))
    rw [← hwnorm]
    exact hno_short w ((le_sup_left : L' ≤ L' ⊔ Submodule.span ℤ {t'}) hwL') hw0
  · intro k
    by_cases hkL' : k • t' ∈ L'
    · exact Or.inl hkL'
    · right
      rw [hdist_eq]
      obtain ⟨u, huL', hur⟩ := exists_mem_lpNorm_sub_eq_distToLattice hp (k • t') hL'_rank.isLattice
      rw [← hur]
      have hmem : u - k • t' ∈ L' ⊔ Submodule.span ℤ {t'} :=
        Submodule.sub_mem _ ((le_sup_left : L' ≤ L' ⊔ Submodule.span ℤ {t'}) huL')
          ((le_sup_right : Submodule.span ℤ {t'} ≤ L' ⊔ Submodule.span ℤ {t'})
            (Submodule.smul_mem _ k (Submodule.subset_span rfl)))
      have hne0 : u - k • t' ≠ 0 := fun h0 ↦ hkL' ((sub_eq_zero.mp h0) ▸ huL')
      exact hno_short (u - k • t') hmem hne0

/-- **Theorem 3.2 (`thm:sparsification`, Exact locally dense lattice from sparsification)**:
fix `p ≥ 1`, a rank-`n` lattice `L ⊆ ℝ^m`, `t ∈ span_ℝ(L) \ L`, and `r > 0` with finite
`A = annoyingCount p L t r` and `G = goodCount p L t r`. If `64 * A ≤ G`, then there exist a
rank-`n` sublattice `L' ≤ L` and a target `t'` forming a `(p, n, ⌈G / (8 A)⌉)`-exact locally dense
lattice, and consequently `κ_p(L' + ℤ t') ≥ ⌈G / (8 A)⌉`. -/
theorem exists_isExactLocallyDense_of_sparsification {p : ℝ} (hp : 1 ≤ p) {m n : ℕ}
    {L : Submodule ℤ (Fin m → ℝ)} (hL : IsRankLattice n L) {t : Fin m → ℝ}
    (ht_span : t ∈ Submodule.span ℝ (L : Set (Fin m → ℝ))) (ht_not : t ∉ L)
    {r : ℝ} (hr : 0 < r) (hAfin : (annoyingSet p L t r).Finite)
    (hGA : 64 * annoyingCount p L t r ≤ goodCount p L t r) :
    ∃ (L' : Submodule ℤ (Fin m → ℝ)) (t' : Fin m → ℝ),
      L' ≤ L ∧
      IsExactLocallyDense p n
        (Nat.ceil ((goodCount p L t r : ℝ) / (8 * (annoyingCount p L t r : ℝ)))) L' t' ∧
      Nat.ceil ((goodCount p L t r : ℝ) / (8 * (annoyingCount p L t r : ℝ))) ≤
        kissingNumber p (L' ⊔ Submodule.span ℤ {t'}) := by
  classical
  have hp0 : 0 < p := by linarith
  set A := annoyingCount p L t r
  set G := goodCount p L t r
  have hA_ge1 : 1 ≤ A := one_le_annoyingCount hp0 hr hAfin
  have hG_ge64 : 64 ≤ G := by omega
  obtain ⟨B, hB, rfl⟩ := exists_basisMatrix_of_isRankLattice hL
  obtain ⟨q, hqPrime, hq_lo, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * A) (by omega)
  have hq_hi : q < 4 * A := by
    rcases lt_or_eq_of_le hq_le with hlt | heq
    · omega
    · exfalso
      have h2dvd : 2 ∣ q := ⟨2 * A, by omega⟩
      rcases hqPrime.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2 <;> omega
  have hqOdd : Odd q := hqPrime.odd_of_ne_two (by omega)
  have : Fact q.Prime := ⟨hqPrime⟩
  obtain ⟨⟨z0, hz0_pos, hz0_mem⟩, _⟩ :=
    exists_pos_zsmul_mem_and_isLattice_of_finite_annoyingSet hp hL.isLattice ht_span hr hAfin
  have hex_nat : ∃ k : ℕ, 0 < k ∧ (k : ℤ) • t ∈ colLatticeSubmodule B :=
    ⟨z0.toNat, by omega, by rwa [Int.toNat_of_nonneg hz0_pos.le]⟩
  let s : ℕ := Nat.find hex_nat
  have hs_spec : 0 < s ∧ (s : ℤ) • t ∈ colLatticeSubmodule B := Nat.find_spec hex_nat
  have hs_pos : 0 < s := hs_spec.1
  have hs_min : ∀ z : ℕ, 0 < z → (z : ℤ) • t ∈ colLatticeSubmodule B → s ≤ z := fun z hz hzm ↦
    Nat.find_min' hex_nat ⟨hz, hzm⟩
  obtain ⟨d, hd⟩ := (mem_colLatticeSubmodule_iff B _).mp hs_spec.2
  have hex_LD : ∃ (L' : Submodule ℤ (Fin m → ℝ)) (t' : Fin m → ℝ),
      L' ≤ colLatticeSubmodule B ∧
      IsExactLocallyDense p n (Nat.ceil ((G : ℝ) / (8 * (A : ℝ)))) L' t' := by
    by_cases hdvd : q ∣ s
    · exact exists_exactLocallyDense_of_sparsification_dvd hp hqOdd hB ht_not hr hAfin
        hq_lo hq_hi hGA hs_pos hs_min hd hdvd
    · have hs_ne0 : (s : ZMod q) ≠ 0 := fun h0 ↦ hdvd ((ZMod.natCast_eq_zero_iff s q).mp h0)
      let sStar : ℤ := ((s : ZMod q)⁻¹).val
      have hsStar : ((s : ℤ) * sStar : ZMod q) = 1 := by
        have hcast : ((sStar : ℤ) : ZMod q) = (s : ZMod q)⁻¹ := by
          dsimp only [sStar]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        calc (((s : ℤ) : ZMod q)) * ((sStar : ℤ) : ZMod q)
            = (s : ZMod q) * (s : ZMod q)⁻¹ := by rw [Int.cast_natCast, hcast]
          _ = 1 := mul_inv_cancel₀ hs_ne0
      obtain ⟨hPart0, hPart1, hPart2⟩ :=
        sparsification_shift_bounds hp hqOdd hB ht_not hr hAfin (by omega)
          hs_pos hs_min hd hdvd hsStar
      let z : Fin n → ℤ := sStar • d
      let t' := shiftedTarget B t z
      let L' : (Fin n → ZMod q) → Submodule ℤ (Fin m → ℝ) := fun a ↦ sparsifiedSublattice B a
      let μ := uniformZModMeasure q n
      let E1 : Set (Fin n → ZMod q) := {a | minDist p (L' a ⊔ Submodule.span ℤ {t'}) < r}
      let E2 : Set (Fin n → ZMod q) :=
        {a | (closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * (G : ℝ) / (q : ℝ)}
      have hP1 : μ.real E1 ≤ ((A : ℝ) - 1) / (q : ℝ) := hPart1
      have hP2 : μ.real E2 < (8 * (q : ℝ)) / (G : ℝ) := by
        have h := hPart2 (1 / 2) (by norm_num) (by omega)
        have hqposR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqPrime.pos
        have hGposR : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrhs : ((if s = 2 then (2 : ℝ) else 1) * (q : ℝ)) / ((1 / 2 : ℝ) ^ 2 * (G : ℝ)) ≤
            (8 * (q : ℝ)) / (G : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hGposR]
          split_ifs <;> nlinarith
        exact h.trans_le hrhs
      have hsum_lt1 : μ.real (E1 ∪ E2) < 1 := by
        have hA_R : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_ge1
        have hG_R : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (by omega)
        have hq_R : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqPrime.pos
        have hq_loR : 2 * (A : ℝ) < (q : ℝ) := by exact_mod_cast hq_lo
        have hq_hiR : (q : ℝ) < 4 * (A : ℝ) := by exact_mod_cast hq_hi
        have hGA_R : 64 * (A : ℝ) ≤ (G : ℝ) := by exact_mod_cast hGA
        have hf1 : ((A : ℝ) - 1) / (q : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hq_R two_pos]; linarith
        have hf2 : 8 * (q : ℝ) / (G : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hG_R two_pos]; linarith
        exact (measureReal_union_le E1 E2).trans_lt (by linarith)
      have hex_a : ∃ a : Fin n → ZMod q, a ∉ E1 ∧ a ∉ E2 := by
        by_contra hno
        push Not at hno
        have huniv : E1 ∪ E2 = Set.univ := by
          ext a; simp only [Set.mem_union, Set.mem_univ, iff_true]
          by_cases h1 : a ∈ E1
          · exact Or.inl h1
          · exact Or.inr (hno a h1)
        have h1 : μ.real (E1 ∪ E2) = 1 := by
          rw [huniv, uniformZModMeasure_real_apply, Set.ncard_univ, Nat.card_pi]
          simp [ZMod.card]
        linarith
      obtain ⟨a, ha1, ha2⟩ := hex_a
      have hmin_ge : r ≤ minDist p (L' a ⊔ Submodule.span ℤ {t'}) := not_lt.mp ha1
      have hcnt_gt : (G : ℝ) / (2 * (q : ℝ)) <
          (closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) := by
        have hnot : ¬ (closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) ≤
            (1 - (1 / 2 : ℝ)) * (G : ℝ) / (q : ℝ) := ha2
        have h := not_le.mp hnot
        have heq : (1 - (1 / 2 : ℝ)) * (G : ℝ) / (q : ℝ) = (G : ℝ) / (2 * (q : ℝ)) := by ring
        rwa [heq] at h
      have hcnt_gt_GA : (G : ℝ) / (8 * (A : ℝ)) <
          (closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) := by
        have hG_R : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (by omega)
        have hq_hiR : (q : ℝ) < 4 * (A : ℝ) := by exact_mod_cast hq_hi
        have hq_R : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqPrime.pos
        exact (div_lt_div_of_pos_left hG_R (by positivity) (by linarith)).trans hcnt_gt
      have hL'a := (hPart0 a).1
      have hno_short : ∀ w ∈ L' a ⊔ Submodule.span ℤ {t'}, w ≠ 0 → r ≤ lpNorm p w :=
        fun w hw hw0 ↦ hmin_ge.trans (minDist_le_lpNorm p hw hw0)
      have ht'_not : t' ∉ L' a := by
        intro hmem
        have htL : t ∈ colLatticeSubmodule B := by
          have h1 : t = t' + B *ᵥ (fun j ↦ (z j : ℝ)) := by
            dsimp only [t']; rw [shiftedTarget_def]; abel
          rw [h1]
          exact (colLatticeSubmodule B).add_mem (sparsifiedSublattice_le_colLattice B a hmem)
            ((mem_colLatticeSubmodule_iff B _).mpr ⟨z, rfl⟩)
        exact ht_not htL
      have hcnt_pos : 0 < closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r := by
        have : (0 : ℝ) <
            (closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r : ℝ) :=
          lt_trans (by positivity) hcnt_gt_GA
        exact_mod_cast this
      have hball_eq_cvp :
          {w ∈ (fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ)) | lpNorm p w ≤ r} =
            (fun v ↦ v - t') '' cvpSet p t' (L' a) := by
        have hex_mem : ∃ v ∈ L' a, lpNorm p (v - t') ≤ r := by
          have hcnt_pos' := hcnt_pos
          rw [closedBallCount_def] at hcnt_pos'
          have hne := (Set.ncard_pos (by
            have hfin_pre := finite_inter_lpBall hp hL'a.isLattice t' r
            refine (hfin_pre.image (fun v ↦ v - t')).subset ?_
            rintro w ⟨⟨v, hv, rfl⟩, hle⟩; exact ⟨v, ⟨hv, hle⟩, rfl⟩)).mp hcnt_pos'
          obtain ⟨w, ⟨v, hv, rfl⟩, hle⟩ := hne
          exact ⟨v, hv, hle⟩
        have hdist_eq : distToLattice p t' (L' a) = r := by
          apply le_antisymm
          · obtain ⟨v, hv, hle⟩ := hex_mem
            exact (distToLattice_le_lpNorm_sub p t' hv).trans hle
          · obtain ⟨v, hv, hveq⟩ := exists_mem_lpNorm_sub_eq_distToLattice hp t' hL'a.isLattice
            rw [← hveq]
            exact hno_short (v - t')
              (Submodule.sub_mem _ ((le_sup_left : L' a ≤ L' a ⊔ Submodule.span ℤ {t'}) hv)
                ((le_sup_right : Submodule.span ℤ {t'} ≤ L' a ⊔ Submodule.span ℤ {t'})
                  (Submodule.subset_span rfl)))
              (fun h0 ↦ ht'_not ((sub_eq_zero.mp h0) ▸ hv))
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_image, cvpSet_def, SetLike.mem_coe, hdist_eq]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hle⟩
          have hge : r ≤ lpNorm p (v - t') :=
            hno_short (v - t')
              (Submodule.sub_mem _ ((le_sup_left : L' a ≤ L' a ⊔ Submodule.span ℤ {t'}) hv)
                ((le_sup_right : Submodule.span ℤ {t'} ≤ L' a ⊔ Submodule.span ℤ {t'})
                  (Submodule.subset_span rfl)))
              (fun h0 ↦ ht'_not ((sub_eq_zero.mp h0) ▸ hv))
          exact ⟨v, ⟨hv, le_antisymm hle hge⟩, rfl⟩
        · rintro ⟨v, ⟨hv, heq⟩, rfl⟩
          exact ⟨⟨v, hv, rfl⟩, heq.le⟩
      have hdist_eq : distToLattice p t' (L' a) = r := by
        have hne : (cvpSet p t' (L' a)).Nonempty := by
          have hcard_eq : closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r =
              (cvpSet p t' (L' a)).ncard := by
            rw [closedBallCount_def, hball_eq_cvp,
              Set.ncard_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)]
          rw [hcard_eq] at hcnt_pos
          exact (Set.ncard_pos (cvpSet_finite hp t' hL'a.isLattice)).mp hcnt_pos
        obtain ⟨v, hv⟩ := hne
        rw [cvpSet_def] at hv
        obtain ⟨hvL', hv_eq⟩ := hv
        have hv_ball :
            v - t' ∈ {w ∈ (fun u ↦ u - t') '' (L' a : Set (Fin m → ℝ)) | lpNorm p w ≤ r} := by
          rw [hball_eq_cvp]
          refine ⟨v, ?_, rfl⟩
          rw [cvpSet_def]
          exact ⟨hvL', hv_eq⟩
        have hge : r ≤ lpNorm p (v - t') :=
          hno_short (v - t')
            (Submodule.sub_mem _ ((le_sup_left : L' a ≤ L' a ⊔ Submodule.span ℤ {t'}) hvL')
              ((le_sup_right : Submodule.span ℤ {t'} ≤ L' a ⊔ Submodule.span ℤ {t'})
                (Submodule.subset_span rfl)))
            (fun h0 ↦ ht'_not ((sub_eq_zero.mp h0) ▸ hvL'))
        rw [← hv_eq]
        exact le_antisymm hv_ball.2 hge
      have hcvp_card : (cvpSet p t' (L' a)).ncard =
          closedBallCount p ((fun v ↦ v - t') '' (L' a : Set (Fin m → ℝ))) r := by
        rw [closedBallCount_def, hball_eq_cvp,
          Set.ncard_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)]
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hLbot : colLatticeSubmodule B = ⊥ := by
          rw [eq_bot_iff]; rintro v hv
          obtain ⟨x, rfl⟩ := (mem_colLatticeSubmodule_iff B v).mp hv
          simp [Matrix.mulVec_empty]
        have hstMem : (s : ℤ) • t ∈ colLatticeSubmodule B := hs_spec.2
        have hst0 : (s : ℤ) • t = 0 := by rwa [hLbot, Submodule.mem_bot] at hstMem
        have ht0 : t = 0 := by
          have hR : (s : ℝ) • t = 0 := by
            rwa [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at hst0
          exact (smul_eq_zero.mp hR).resolve_left (Nat.cast_ne_zero.mpr hs_pos.ne')
        exact ht_not (ht0 ▸ (colLatticeSubmodule B).zero_mem)
      refine ⟨L' a, t', sparsifiedSublattice_le_colLattice B a, ?_⟩
      rw [isExactLocallyDense_def]
      refine ⟨hp, hn1, hL'a, ht'_not, ?_, ?_, ?_⟩
      · rw [hcvp_card]
        exact Nat.ceil_le.mpr hcnt_gt_GA.le
      · rw [hdist_eq]
        obtain ⟨w, hwL', hw0, hwnorm⟩ :=
          exists_mem_lpNorm_eq_minDist hp0 hL'a.isLattice (hL'a.ne_bot hn1)
        rw [← hwnorm]
        exact hno_short w ((le_sup_left : L' a ≤ L' a ⊔ Submodule.span ℤ {t'}) hwL') hw0
      · intro k
        by_cases hkL' : k • t' ∈ L' a
        · exact Or.inl hkL'
        · right
          rw [hdist_eq]
          obtain ⟨u, huL', hur⟩ :=
            exists_mem_lpNorm_sub_eq_distToLattice hp (k • t') hL'a.isLattice
          rw [← hur]
          exact hno_short (u - k • t')
            (Submodule.sub_mem _ ((le_sup_left : L' a ≤ L' a ⊔ Submodule.span ℤ {t'}) huL')
              ((le_sup_right : Submodule.span ℤ {t'} ≤ L' a ⊔ Submodule.span ℤ {t'})
                (Submodule.smul_mem _ k (Submodule.subset_span rfl))))
            (fun h0 ↦ hkL' ((sub_eq_zero.mp h0) ▸ huL'))
  obtain ⟨L', t', hle, hLD⟩ := hex_LD
  exact ⟨L', t', hle, hLD, (kissingNumber_sup_zspan_ge_of_isExactLocallyDense hLD).2.2⟩

end MainSparsification

end Papers.arxiv_2610_14380
