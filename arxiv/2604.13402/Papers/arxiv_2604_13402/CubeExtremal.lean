module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Xu, "Affine Subspace Statistics in
   the Hypercube", arXiv:2604.13402 (v1), https://arxiv.org/abs/2604.13402v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13402.Prelims

import Papers.arxiv_2604_13402.HalfIntersection
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Extremal Axis-Aligned Subcube Statistics ($\lambda(d, s) = 1$)

This module formalizes the Goldwasser–Hansen / Alon–Axenovich–Goldwasser characterization of
$\lambda(d, s) = 1$ cited in Zixuan Xu's *Affine Subspace Statistics in the Hypercube*
(`arXiv:2604.13402v1`).

## Main declarations

- `subcubeLimit_zero`, `subcubeLimit_two_pow`: boundary values $\lambda(d, 0) = 1$ and
  $\lambda(d, 2^d) = 1$.
- `subcubeLimit_eq_one_iff`: characterization $\lambda(d, s) = 1 \iff s \in \{0, 2^{d-1}, 2^d\}$
  for $d \ge 2$ and $s \le 2^d$ via the parity construction and Hamming-weight Fourier vanishing.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Section 1.1 (`\label{thm:AAG}` Item 1 / `\label{item:s=1}`):
    `subcubeLimit_eq_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13402

open Filter
open scoped Topology BigOperators

private lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma subcubeOfFree_mem_subcubeFinset {n d : ℕ} (T : Finset (Fin n)) (hT : T.card = d)
    (g : {i : Fin n // i ∉ T} → Bool) :
    (⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩ : Subcube (Fin n)) ∈
      subcubeFinset n d := by
  classical
  let c : Subcube (Fin n) := ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩
  rw [mem_subcubeFinset, ← (Subcube.isFiniteDim_of_finite c).card_freeFinset]
  have hfree : (Subcube.isFiniteDim_of_finite c).freeFinset = T := by
    ext i
    rw [Subcube.mem_freeFinset_iff]
    change (if hi : i ∈ T then none else some (g ⟨i, hi⟩)) = none ↔ i ∈ T
    split_ifs with hi
    · exact iff_of_true rfl hi
    · exact iff_of_false (by simp) hi
  rw [hfree, hT]

private lemma subcubeStat_evenWeightHyperplane {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    subcubeStat n d (2 ^ (d - 1)) (evenWeightHyperplane n) = 1 := by
  classical
  have hpos : (0 : ℝ) < (subcubeFinset n d).card := Nat.cast_pos.mpr (card_subcubeFinset_pos hdn)
  rw [subcubeStat_eq_div, div_eq_one_iff_eq hpos.ne']
  have hfilt :
      (subcubeFinset n d).filter
          (fun c ↦ (evenWeightHyperplane n ∩ subcubeToF2 n c).card = 2 ^ (d - 1)) =
        subcubeFinset n d := by
    refine Finset.filter_true_of_mem fun c hc ↦ ?_
    have hfree_pos : 0 < (Subcube.isFiniteDim_of_finite c).freeFinset.card := by
      rw [(Subcube.isFiniteDim_of_finite c).card_freeFinset, mem_subcubeFinset.mp hc]; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hfree_pos
    have hc_none : c i₀ = none := (Subcube.mem_freeFinset_iff _).mp hi₀
    let flip : F2Vec n → F2Vec n := fun x i ↦ if i = i₀ then x i + 1 else x i
    have hflip_inv : ∀ x, flip (flip x) = x := fun x ↦ funext fun i ↦ by
      dsimp only [flip]; split_ifs
      · rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
      · rfl
    have hflip_sub : ∀ x, x ∈ subcubeToF2 n c → flip x ∈ subcubeToF2 n c := fun x hx ↦ by
      rw [mem_subcubeToF2_iff_forall] at hx ⊢
      intro i b hci
      have hne : i ≠ i₀ := fun h ↦ by rw [h, hc_none] at hci; cases hci
      simpa [flip, hne] using hx i b hci
    have hflip_par : ∀ x, ∑ i : Fin n, flip x i = (∑ i : Fin n, x i) + 1 := fun x ↦ by
      have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ flip x i) (Finset.mem_univ i₀)
      have hxsum := Finset.add_sum_erase Finset.univ (fun i ↦ x i) (Finset.mem_univ i₀)
      have hrest : ∑ i ∈ Finset.univ.erase i₀, flip x i = ∑ i ∈ Finset.univ.erase i₀, x i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [flip, (Finset.mem_erase.mp hi).1]
      rw [← hsum, ← hxsum, hrest]; simp only [flip, ↓reduceIte]; ring
    have hflip_not_par :
        ∀ x, x ∈ evenWeightHyperplane n ↔ flip x ∉ evenWeightHyperplane n := fun x ↦ by
      simp only [mem_evenWeightHyperplane, hflip_par]
      rcases zmod2_cases (∑ i : Fin n, x i) with h | h <;>
        simp [h, show (1 : ZMod 2) + 1 = 0 by decide]
    let A₁ := evenWeightHyperplane n ∩ subcubeToF2 n c
    let A₂ := subcubeToF2 n c \ A₁
    have hbij : A₁.card = A₂.card := by
      refine Finset.card_bij (fun x _ ↦ flip x) ?_ (fun x₁ _ x₂ _ h ↦ ?_) ?_
      · intro x hx; rw [Finset.mem_inter] at hx; rw [Finset.mem_sdiff, Finset.mem_inter]
        exact ⟨hflip_sub x hx.2, fun h' ↦ (hflip_not_par x).mp hx.1 h'.1⟩
      · rw [← hflip_inv x₁, ← hflip_inv x₂, h]
      · intro y hy; rw [Finset.mem_sdiff, Finset.mem_inter] at hy
        exact ⟨flip y, Finset.mem_inter.mpr ⟨by
          by_contra hnot; exact hy.2 ⟨(hflip_not_par y).mpr hnot, hy.1⟩, hflip_sub y hy.1⟩,
          hflip_inv y⟩
    have hsum_card : A₁.card + A₂.card = 2 ^ d := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset Finset.inter_subset_right, card_subcubeToF2_of_mem hc]
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_add, pow_one, mul_comm]
    rw [hpow, ← hbij] at hsum_card; change A₁.card = 2 ^ (d - 1); omega
  rw [hfilt]

private lemma zmodFourier_sum_eq {n : ℕ} (f : F2Vec n → ℝ) (ξ : F2Vec n) :
    BooleanFunction.zmodFourier f ξ =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : F2Vec n, f x * BooleanFunction.zmod2Sign (dotProduct x ξ) := by
  rw [BooleanFunction.zmodFourier_apply, Fintype.card_fin]
  congr 1; exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

private lemma zmodFourier_inversion_eq {n : ℕ} (f : F2Vec n → ℝ) (x : F2Vec n) :
    f x = ∑ ξ : F2Vec n, BooleanFunction.zmodFourier f ξ *
      BooleanFunction.zmod2Sign (dotProduct x ξ) := by
  rw [← BooleanFunction.zmodFourier_inversion f x]
  exact (Finset.sum_congr (by ext ξ; simp) fun _ _ ↦ rfl).symm

private lemma zmodFourier_zmod2Sign_dotProduct {n : ℕ} (η ξ : F2Vec n) :
    BooleanFunction.zmodFourier (fun x ↦ BooleanFunction.zmod2Sign (dotProduct x η)) ξ =
      if ξ = η then 1 else 0 := by
  classical
  rw [zmodFourier_sum_eq]
  have hsum :
      ∑ x : F2Vec n, BooleanFunction.zmod2Sign (dotProduct x η) *
          BooleanFunction.zmod2Sign (dotProduct x ξ) =
        ∑ x : F2Vec n, BooleanFunction.zmod2Sign (dotProduct x (η + ξ)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← BooleanFunction.zmod2Sign_add, dotProduct_add]
  rw [hsum]
  split_ifs with h
  · have hzero : ∀ x : F2Vec n, dotProduct x (η + ξ) = 0 := fun x ↦ by
      have h2 : η + ξ = 0 := by
        ext i; rw [h]; rcases zmod2_cases (η i) with hη | hη <;>
          simp [hη, show (1 : ZMod 2) + 1 = 0 by decide]
      rw [h2, dotProduct_zero]
    simp_rw [hzero, BooleanFunction.zmod2Sign_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hcard : (Fintype.card (F2Vec n) : ℝ) = (2 : ℝ) ^ n := by rw [card_f2Vec]; push_cast; rfl
    rw [hcard, inv_mul_cancel₀ (by positivity)]
  · let φ : Module.Dual (ZMod 2) (F2Vec n) :=
      { toFun := fun x ↦ dotProduct x (η + ξ)
        map_add' := fun x y ↦ add_dotProduct x y (η + ξ)
        map_smul' := fun c x ↦ by simp [smul_dotProduct, mul_add] }
    have hne : η + ξ ≠ 0 := fun h0 ↦ h <| funext fun i ↦ by
      have hi := congr_fun h0 i
      rcases zmod2_cases (η i) with ha | ha <;> rcases zmod2_cases (ξ i) with hb | hb <;>
        simp_all [show (1 : ZMod 2) + 1 = 0 by decide]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, (η + ξ) i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hφ : φ ≠ 0 := fun h0 ↦ by
      have h1 := LinearMap.congr_fun h0 (Pi.single i₀ (1 : ZMod 2))
      change dotProduct (Pi.single i₀ (1 : ZMod 2)) (η + ξ) = 0 at h1
      rw [single_dotProduct, one_mul] at h1; exact hi₀ h1
    have hz : ∑ x : F2Vec n, BooleanFunction.zmod2Sign (dotProduct x (η + ξ)) = 0 :=
      BooleanFunction.sum_zmod2Sign_eq_zero_of_ne hφ
    rw [hz, mul_zero]

private lemma zmodFourier_mul_zmod2Sign {n : ℕ} (a g : F2Vec n → ℝ) (v : F2Vec n)
    (ha : ∀ x, a x = BooleanFunction.zmod2Sign (dotProduct x v)) (ξ : F2Vec n) :
    BooleanFunction.zmodFourier (fun x ↦ a x * g x) ξ = BooleanFunction.zmodFourier g (v + ξ) := by
  rw [zmodFourier_sum_eq, zmodFourier_sum_eq]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ha x, mul_right_comm, ← BooleanFunction.zmod2Sign_add, ← dotProduct_add, mul_comm]

private lemma hammingNorm_add_le {n : ℕ} (a b : F2Vec n) :
    hammingNorm (a + b) ≤ hammingNorm a + hammingNorm b := by
  simpa [hammingDist_eq_hammingNorm, show -a = a from funext fun i ↦ by
    rcases zmod2_cases (a i) with h | h <;> simp [h, show -(1 : ZMod 2) = 1 by decide]] using
    hammingDist_triangle a 0 b

private lemma hammingNorm_allOnes_add {n : ℕ} (ξ : F2Vec n) :
    hammingNorm ((fun _ ↦ (1 : ZMod 2)) + ξ) = n - hammingNorm ξ := by
  have h1 : Finset.univ.filter (fun i : Fin n ↦ ((1 : ZMod 2) + ξ i) ≠ 0) =
      Finset.univ.filter (fun i : Fin n ↦ ¬ ξ i ≠ 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
    rcases zmod2_cases (ξ i) with h | h <;> simp [h, show (1 : ZMod 2) + 1 = 0 by decide]
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ ξ i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at hadd
  change (Finset.univ.filter (fun i : Fin n ↦ ((1 : ZMod 2) + ξ i) ≠ 0)).card =
    n - (Finset.univ.filter (fun i : Fin n ↦ ξ i ≠ 0)).card
  rw [h1]; omega

private lemma subcubePartition_sum {n : ℕ} (T : Finset (Fin n)) (F : F2Vec n → ℝ) :
    ∑ x : F2Vec n, F x =
      ∑ g : {i : Fin n // i ∉ T} → Bool,
        ∑ x ∈ subcubeToF2 n ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩, F x := by
  classical
  let c : ({i : Fin n // i ∉ T} → Bool) → Subcube (Fin n) :=
    fun g ↦ ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩
  let ψ : F2Vec n → ({i : Fin n // i ∉ T} → Bool) :=
    fun x i ↦ BooleanFunction.boolEquivZMod2.symm (x i.1)
  have hfib : ∀ g : {i : Fin n // i ∉ T} → Bool,
      Finset.univ.filter (fun x : F2Vec n ↦ ψ x = g) = subcubeToF2 n (c g) := fun g ↦ by
    ext x; rw [Finset.mem_filter, mem_subcubeToF2_iff_forall]
    simp only [Finset.mem_univ, true_and, funext_iff, ψ, c]
    refine ⟨fun hx i b hci ↦ ?_, fun hx ⟨i, hi⟩ ↦ by
      rw [hx i (g ⟨i, hi⟩) (by simp [hi]),
        BooleanFunction.boolEquivZMod2.symm_apply_apply]⟩
    change (if hi : i ∈ T then none else some (g ⟨i, hi⟩)) = some b at hci
    by_cases hi : i ∈ T
    · simp [hi] at hci
    · simp only [hi, ↓reduceDIte] at hci
      rw [Option.some.inj hci.symm, ← hx ⟨i, hi⟩,
        BooleanFunction.boolEquivZMod2.apply_symm_apply]
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (F2Vec n))) (g := ψ) (f := F)]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [hfib g]

private lemma zmodFourier_all_subcubes_zero {d s : ℕ} (hd : 1 ≤ d)
    (A : Finset (F2Vec (3 * d)))
    (hA : ∀ c ∈ subcubeFinset (3 * d) d, (A ∩ subcubeToF2 (3 * d) c).card = s) :
    let h : F2Vec (3 * d) → ℝ := fun x ↦ if x ∈ A then -1 else 1
    BooleanFunction.zmodFourier h 0 = 1 - (s : ℝ) / (2 : ℝ) ^ (d - 1) ∧
      ∀ ξ : F2Vec (3 * d), 1 ≤ hammingNorm ξ → hammingNorm ξ ≤ 2 * d →
        BooleanFunction.zmodFourier h ξ = 0 := by
  classical
  intro h
  have hsub_sum : ∀ c ∈ subcubeFinset (3 * d) d,
      ∑ x ∈ subcubeToF2 (3 * d) c, h x = (2 : ℝ) ^ d - 2 * (s : ℝ) := fun c hc ↦ by
    have hpt : ∀ x : F2Vec (3 * d),
        h x = (1 : ℝ) - 2 * (if x ∈ A then (1 : ℝ) else 0) := fun x ↦ by
      dsimp only [h]; split_ifs <;> norm_num
    have hinter : (subcubeToF2 (3 * d) c).filter (· ∈ A) = A ∩ subcubeToF2 (3 * d) c := by
      ext x; simp [and_comm]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Finset.sum_boole, card_subcubeToF2_of_mem hc]
    rw [hinter, hA c hc]; push_cast; rfl
  have hzero : BooleanFunction.zmodFourier h 0 = 1 - (s : ℝ) / (2 : ℝ) ^ (d - 1) := by
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (3 * d))))
      (by rw [Finset.card_univ, Fintype.card_fin]; omega : d ≤ (Finset.univ : Finset _).card)
    rw [zmodFourier_sum_eq]
    have hsum0 : ∑ x : F2Vec (3 * d), h x * BooleanFunction.zmod2Sign (dotProduct x 0) =
        ∑ x : F2Vec (3 * d), h x := Finset.sum_congr rfl fun x _ ↦ by simp
    rw [hsum0, subcubePartition_sum T h]
    have hconst :
        ∑ g : {i : Fin (3 * d) // i ∉ T} → Bool,
            ∑ x ∈ subcubeToF2 (3 * d) ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩, h x =
          ((2 : ℝ) ^ (3 * d - d)) * ((2 : ℝ) ^ d - 2 * (s : ℝ)) := by
      have hterm : ∀ g : {i : Fin (3 * d) // i ∉ T} → Bool,
          ∑ x ∈ subcubeToF2 (3 * d) ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩, h x =
            (2 : ℝ) ^ d - 2 * (s : ℝ) := fun g ↦
        hsub_sum _ (subcubeOfFree_mem_subcubeFinset T hT g)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe, hT, Fintype.card_fin]
      push_cast; rfl
    have hpow1 : (2 : ℝ) ^ (3 * d) = (2 : ℝ) ^ (3 * d - d) * (2 : ℝ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpow2 : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_add, pow_one, mul_comm]
    have h2ne : (2 : ℝ) ^ (3 * d - d) ≠ 0 := by positivity
    have h2dne : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
    rw [hconst, hpow1, hpow2]; field_simp [h2ne, h2dne]
  refine ⟨hzero, fun ξ hξ1 hξ2 ↦ ?_⟩
  let S : Finset (Fin (3 * d)) := Finset.univ.filter (fun i ↦ ξ i ≠ 0)
  have hScard : S.card = hammingNorm ξ := rfl
  have hcompl_ge : d ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]; omega
  obtain ⟨T, hTsub, hT⟩ := Finset.exists_subset_card_eq hcompl_ge
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hScard]; omega : 0 < S.card)
  have hi₀_notT : i₀ ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTsub h)).2 hi₀
  have hξi₀ : ξ i₀ = 1 := (zmod2_cases (ξ i₀)).resolve_left (Finset.mem_filter.mp hi₀).2
  have hTξ : ∀ i ∈ T, ξ i = 0 := fun i hi ↦ by
    by_contra hne
    exact (Finset.mem_sdiff.mp (hTsub hi)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  rw [zmodFourier_sum_eq,
    subcubePartition_sum T (fun x ↦ h x * BooleanFunction.zmod2Sign (dotProduct x ξ))]
  let φ : ({i : Fin (3 * d) // i ∉ T} → Bool) → ZMod 2 :=
    fun g ↦ ∑ i : {i : Fin (3 * d) // i ∉ T}, BooleanFunction.boolEquivZMod2 (g i) * ξ i.1
  have hdot_const : ∀ (g : {i : Fin (3 * d) // i ∉ T} → Bool) (x : F2Vec (3 * d)),
      x ∈ subcubeToF2 (3 * d) ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩ →
        dotProduct x ξ = φ g := fun g x hx ↦ by
    rw [mem_subcubeToF2_iff_forall] at hx
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (3 * d)))
      (fun i ↦ i ∉ T) (fun i ↦ x i * ξ i)
    have hT0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∉ T), x i * ξ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, not_not] at hi; rw [hTξ i hi.2, mul_zero]
    rw [dotProduct, ← hsplit, hT0, add_zero]
    refine (Finset.sum_bij (fun i _ ↦ i.1)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ by rw [hx i.1 (g i) (by simp [i.2])]).symm
  have hinner : ∀ g : {i : Fin (3 * d) // i ∉ T} → Bool,
      (∑ x ∈ subcubeToF2 (3 * d) ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩,
          h x * BooleanFunction.zmod2Sign (dotProduct x ξ)) =
        ((2 : ℝ) ^ d - 2 * (s : ℝ)) * BooleanFunction.zmod2Sign (φ g) := fun g ↦ by
    calc ∑ x ∈ subcubeToF2 (3 * d) ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩,
          h x * BooleanFunction.zmod2Sign (dotProduct x ξ)
        = (∑ x ∈ subcubeToF2 (3 * d) ⟨fun i ↦ if hi : i ∈ T then none else some (g ⟨i, hi⟩)⟩,
            h x) * BooleanFunction.zmod2Sign (φ g) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ by rw [hdot_const g x hx]
      _ = ((2 : ℝ) ^ d - 2 * (s : ℝ)) * BooleanFunction.zmod2Sign (φ g) := by
          rw [hsub_sum _ (subcubeOfFree_mem_subcubeFinset T hT g)]
  let flipG : ({i : Fin (3 * d) // i ∉ T} → Bool) ≃ ({i : Fin (3 * d) // i ∉ T} → Bool) :=
    { toFun := fun g j ↦ if j = ⟨i₀, hi₀_notT⟩ then !(g j) else g j
      invFun := fun g j ↦ if j = ⟨i₀, hi₀_notT⟩ then !(g j) else g j
      left_inv := fun g ↦ funext fun j ↦ by dsimp only; split_ifs <;> simp
      right_inv := fun g ↦ funext fun j ↦ by dsimp only; split_ifs <;> simp }
  have hφ_flip : ∀ g, φ (flipG g) = φ g + 1 := fun g ↦ by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset {i : Fin (3 * d) // i ∉ T})
      (fun j ↦ BooleanFunction.boolEquivZMod2 (flipG g j) * ξ j.1)
      (Finset.mem_univ ⟨i₀, hi₀_notT⟩)
    have h2 := Finset.add_sum_erase (Finset.univ : Finset {i : Fin (3 * d) // i ∉ T})
      (fun j ↦ BooleanFunction.boolEquivZMod2 (g j) * ξ j.1)
      (Finset.mem_univ ⟨i₀, hi₀_notT⟩)
    have hrest :
        ∑ j ∈ Finset.univ.erase ⟨i₀, hi₀_notT⟩,
            BooleanFunction.boolEquivZMod2 (flipG g j) * ξ j.1 =
          ∑ j ∈ Finset.univ.erase ⟨i₀, hi₀_notT⟩,
            BooleanFunction.boolEquivZMod2 (g j) * ξ j.1 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [flipG, (Finset.mem_erase.mp hj).1]
    change ∑ j, BooleanFunction.boolEquivZMod2 (flipG g j) * ξ j.1 =
      (∑ j, BooleanFunction.boolEquivZMod2 (g j) * ξ j.1) + 1
    rw [← h1, ← h2, hrest]
    simp only [flipG, Equiv.coe_fn_mk, ↓reduceIte, BooleanFunction.boolEquivZMod2_not,
      hξi₀, mul_one]
    ring
  have hsum_sign :
      ∑ g : {i : Fin (3 * d) // i ∉ T} → Bool, BooleanFunction.zmod2Sign (φ g) = 0 := by
    have heq := Fintype.sum_equiv flipG (fun g ↦ BooleanFunction.zmod2Sign (φ g))
      (fun g ↦ -BooleanFunction.zmod2Sign (φ g)) fun g ↦ by
      rw [hφ_flip, BooleanFunction.zmod2Sign_add, BooleanFunction.zmod2Sign_one, mul_neg_one,
        neg_neg]
    rw [Finset.sum_neg_distrib] at heq; linarith
  simp_rw [hinner, ← Finset.mul_sum, hsum_sign, mul_zero]

/-- Exact boundary value $\lambda(d, 0) = 1$. -/
theorem subcubeLimit_zero (d : ℕ) : subcubeLimit d 0 = 1 := by
  classical
  refine le_antisymm (subcubeLimit_le_one d 0) (le_ciInf fun k ↦ ?_)
  have heq : subcubeStat (d + k) d 0 (∅ : Finset (F2Vec (d + k))) = 1 := by
    have hpos : (0 : ℝ) < (subcubeFinset (d + k) d).card :=
      Nat.cast_pos.mpr (card_subcubeFinset_pos (Nat.le_add_right d k))
    rw [subcubeStat_eq_div, div_eq_one_iff_eq hpos.ne']
    rw [Finset.filter_true_of_mem fun _ _ ↦ by simp]
  exact heq ▸ subcubeStat_le_maxSubcubeStat (d + k) d 0 ∅

/-- Exact boundary value $\lambda(d, 2^d) = 1$. -/
theorem subcubeLimit_two_pow (d : ℕ) : subcubeLimit d (2 ^ d) = 1 := by
  rw [← subcubeLimit_compl (le_rfl : 2 ^ d ≤ 2 ^ d), Nat.sub_self]
  exact subcubeLimit_zero d

/-- Characterization of $\lambda(d, s) = 1$ (Alon–Axenovich–Goldwasser, Theorem 1.7 Item 1):
for $d \ge 2$ and $s \le 2^d$, $\lambda(d, s) = 1$ if and only if $s \in \{0, 2^{d-1}, 2^d\}$. -/
theorem subcubeLimit_eq_one_iff {d s : ℕ} (hd : 2 ≤ d) (hs : s ≤ 2 ^ d) :
    subcubeLimit d s = 1 ↔ s = 0 ∨ s = 2 ^ (d - 1) ∨ s = 2 ^ d := by
  classical
  constructor
  · intro hlim
    have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
    have hmax1 : maxSubcubeStat (3 * d) d s = 1 :=
      le_antisymm (maxSubcubeStat_le_one (3 * d) d s)
        (hlim ▸ subcubeLimit_le_maxSubcubeStat (by omega : d ≤ 3 * d))
    obtain ⟨A, hA_eq⟩ := exists_eq_maxSubcubeStat (3 * d) d s
    rw [← hA_eq] at hmax1
    have hpos : 0 < (subcubeFinset (3 * d) d).card := card_subcubeFinset_pos (by omega)
    have hcard_eq :
        ((subcubeFinset (3 * d) d).filter (fun c ↦ (A ∩ subcubeToF2 (3 * d) c).card = s)).card =
          (subcubeFinset (3 * d) d).card := by
      rw [subcubeStat_eq_div, div_eq_one_iff_eq (Nat.cast_pos.mpr hpos).ne'] at hmax1
      exact_mod_cast hmax1
    have hfilt_eq :
        (subcubeFinset (3 * d) d).filter (fun c ↦ (A ∩ subcubeToF2 (3 * d) c).card = s) =
          subcubeFinset (3 * d) d :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
    have hA_all : ∀ c ∈ subcubeFinset (3 * d) d, (A ∩ subcubeToF2 (3 * d) c).card = s := by
      intro c hc
      rw [← hfilt_eq] at hc
      exact (Finset.mem_filter.mp hc).2
    let h : F2Vec (3 * d) → ℝ := fun x ↦ if x ∈ A then -1 else 1
    obtain ⟨hc₀, hvanish⟩ := zmodFourier_all_subcubes_zero hd1 A hA_all
    let c₀ : ℝ := BooleanFunction.zmodFourier h 0
    let allOnes : F2Vec (3 * d) := fun _ ↦ 1
    let S_lt : Finset (F2Vec (3 * d)) := Finset.univ.filter (fun η ↦ hammingNorm η < d)
    let P : F2Vec (3 * d) → ℝ := fun x ↦
      ∑ η ∈ S_lt, BooleanFunction.zmodFourier h (allOnes + η) *
        BooleanFunction.zmod2Sign (dotProduct x η)
    have hdecomp : ∀ x : F2Vec (3 * d),
        h x = c₀ + BooleanFunction.zmod2Sign (dotProduct x allOnes) * P x := fun x ↦ by
      rw [zmodFourier_inversion_eq h x]
      let g : F2Vec (3 * d) → ℝ := fun ξ ↦
        BooleanFunction.zmodFourier h ξ * BooleanFunction.zmod2Sign (dotProduct x ξ)
      have hpart0 := Finset.add_sum_erase (Finset.univ : Finset (F2Vec (3 * d))) g
        (Finset.mem_univ (0 : F2Vec (3 * d)))
      have hg0 : g 0 = c₀ := by simp [g, c₀]
      have herase_split :
          ∑ ξ ∈ Finset.univ.erase (0 : F2Vec (3 * d)), g ξ =
            ∑ ξ ∈ (Finset.univ.erase (0 : F2Vec (3 * d))).filter (fun ξ ↦ 2 * d < hammingNorm ξ),
              g ξ := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0)
          (fun ξ ↦ 2 * d < hammingNorm ξ)]
        have hmid0 :
            ∑ ξ ∈ (Finset.univ.erase (0 : F2Vec (3 * d))).filter
                (fun ξ ↦ ¬ 2 * d < hammingNorm ξ), g ξ = 0 := by
          refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
          rw [Finset.mem_filter, Finset.mem_erase] at hξ
          have hξ0 : BooleanFunction.zmodFourier h ξ = 0 :=
            hvanish ξ (hammingNorm_pos_iff.mpr hξ.1.1) (by omega)
          simp [g, hξ0]
        rw [hmid0, add_zero]
      have hbij_gt :
          ∑ ξ ∈ (Finset.univ.erase (0 : F2Vec (3 * d))).filter (fun ξ ↦ 2 * d < hammingNorm ξ),
              g ξ =
            BooleanFunction.zmod2Sign (dotProduct x allOnes) * P x := by
        have haa : ∀ z : F2Vec (3 * d), allOnes + (allOnes + z) = z := fun z ↦ funext fun i ↦ by
          simp [allOnes, ← add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun ξ _ ↦ allOnes + ξ)
          (fun ξ hξ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Finset.mem_filter] at hξ; rw [hammingNorm_allOnes_add]; omega⟩)
          (fun ξ₁ _ ξ₂ _ heq ↦ by
            have h' := congrArg (fun z ↦ allOnes + z) heq; rwa [haa, haa] at h')
          (fun η hη ↦ by
            rw [Finset.mem_filter] at hη
            have hgt : 2 * d < hammingNorm (allOnes + η) := by rw [hammingNorm_allOnes_add]; omega
            have hne0 : allOnes + η ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hgt; omega
            exact ⟨allOnes + η, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨hne0, Finset.mem_univ _⟩, hgt⟩, haa η⟩)
          (fun ξ _ ↦ by
            change BooleanFunction.zmodFourier h ξ * BooleanFunction.zmod2Sign (dotProduct x ξ) =
              BooleanFunction.zmod2Sign (dotProduct x allOnes) *
                (BooleanFunction.zmodFourier h (allOnes + (allOnes + ξ)) *
                  BooleanFunction.zmod2Sign (dotProduct x (allOnes + ξ)))
            rw [haa]
            conv_lhs => arg 2; rw [← haa ξ, dotProduct_add, BooleanFunction.zmod2Sign_add]
            ring)
      rw [← hpart0, hg0, herase_split, hbij_gt]
    have hsq_eq : ∀ x : F2Vec (3 * d),
        (2 * c₀) • P x =
          BooleanFunction.zmod2Sign (dotProduct x allOnes) * (1 - c₀ ^ 2 - P x ^ 2) := fun x ↦ by
      have hxsq : h x ^ 2 = 1 := by dsimp only [h]; split_ifs <;> norm_num
      have hsignsq : BooleanFunction.zmod2Sign (dotProduct x allOnes) ^ 2 = 1 := by
        rw [sq, BooleanFunction.zmod2Sign_mul_self]
      rw [hdecomp x] at hxsq
      have hexp : 2 * c₀ * BooleanFunction.zmod2Sign (dotProduct x allOnes) * P x =
          1 - c₀ ^ 2 - P x ^ 2 := by
        calc 2 * c₀ * BooleanFunction.zmod2Sign (dotProduct x allOnes) * P x
            = (c₀ + BooleanFunction.zmod2Sign (dotProduct x allOnes) * P x) ^ 2 -
                c₀ ^ 2 - BooleanFunction.zmod2Sign (dotProduct x allOnes) ^ 2 * P x ^ 2 := by ring
          _ = 1 - c₀ ^ 2 - P x ^ 2 := by rw [hxsq, hsignsq]; ring
      have hmul := congrArg (fun t ↦ BooleanFunction.zmod2Sign (dotProduct x allOnes) * t) hexp
      rw [← hmul, smul_eq_mul]
      calc (2 * c₀) * P x
          = (BooleanFunction.zmod2Sign (dotProduct x allOnes) *
              BooleanFunction.zmod2Sign (dotProduct x allOnes)) * (2 * c₀ * P x) := by
            rw [BooleanFunction.zmod2Sign_mul_self, one_mul]
        _ = BooleanFunction.zmod2Sign (dotProduct x allOnes) *
              (2 * c₀ * BooleanFunction.zmod2Sign (dotProduct x allOnes) * P x) := by ring
    have hfour_P : ∀ ξ : F2Vec (3 * d),
        BooleanFunction.zmodFourier P ξ =
          if ξ ∈ S_lt then BooleanFunction.zmodFourier h (allOnes + ξ) else 0 := fun ξ ↦ by
      rw [zmodFourier_sum_eq]
      have hswap :
          ∑ x : F2Vec (3 * d), P x * BooleanFunction.zmod2Sign (dotProduct x ξ) =
            ∑ η ∈ S_lt, BooleanFunction.zmodFourier h (allOnes + η) *
              ∑ x : F2Vec (3 * d), BooleanFunction.zmod2Sign (dotProduct x η) *
                BooleanFunction.zmod2Sign (dotProduct x ξ) := by
        simp_rw [P, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hswap, Finset.mul_sum]
      have hterm : ∀ η ∈ S_lt,
          ((2 : ℝ) ^ (3 * d))⁻¹ *
              (BooleanFunction.zmodFourier h (allOnes + η) *
                ∑ x : F2Vec (3 * d), BooleanFunction.zmod2Sign (dotProduct x η) *
                  BooleanFunction.zmod2Sign (dotProduct x ξ)) =
            if ξ = η then BooleanFunction.zmodFourier h (allOnes + η) else 0 := fun η _ ↦ by
        have hf := zmodFourier_zmod2Sign_dotProduct η ξ
        rw [zmodFourier_sum_eq] at hf; rw [mul_left_comm, hf]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      by_cases hξ : ξ ∈ S_lt
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hξ).elim), Finset.sum_eq_single ξ]
        · exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
        · intro η _ hne; exact ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim
        · intro hno; exact (hno hξ).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (hξ h).elim]
        exact Finset.sum_eq_zero fun η hη ↦ ite_eq_right_iff.mpr fun h ↦ (hξ (h ▸ hη)).elim
    have hfour_Psq_vanish : ∀ ζ : F2Vec (3 * d), 2 * d < hammingNorm ζ →
        BooleanFunction.zmodFourier (fun x ↦ P x ^ 2) ζ = 0 := fun ζ hζ ↦ by
      rw [zmodFourier_sum_eq]
      have hexp :
          ∑ x : F2Vec (3 * d), P x ^ 2 * BooleanFunction.zmod2Sign (dotProduct x ζ) =
            ∑ η₁ ∈ S_lt, ∑ η₂ ∈ S_lt,
              BooleanFunction.zmodFourier h (allOnes + η₁) *
                BooleanFunction.zmodFourier h (allOnes + η₂) *
                ∑ x : F2Vec (3 * d), BooleanFunction.zmod2Sign (dotProduct x (η₁ + η₂)) *
                  BooleanFunction.zmod2Sign (dotProduct x ζ) := by
        have hpt : ∀ x : F2Vec (3 * d),
            P x ^ 2 * BooleanFunction.zmod2Sign (dotProduct x ζ) =
              ∑ η₁ ∈ S_lt, ∑ η₂ ∈ S_lt,
                BooleanFunction.zmodFourier h (allOnes + η₁) *
                  BooleanFunction.zmodFourier h (allOnes + η₂) *
                  (BooleanFunction.zmod2Sign (dotProduct x (η₁ + η₂)) *
                    BooleanFunction.zmod2Sign (dotProduct x ζ)) := fun x ↦ by
          rw [sq]; dsimp only [P]; rw [Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun η₁ _ ↦ Finset.sum_congr rfl fun η₂ _ ↦ ?_
          rw [dotProduct_add, BooleanFunction.zmod2Sign_add]; ring
        simp_rw [hpt]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η₂ _ ↦ ?_; rw [Finset.mul_sum]
      rw [hexp, Finset.mul_sum]; refine Finset.sum_eq_zero fun η₁ hη₁ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun η₂ hη₂ ↦ ?_
      have hwt1 : hammingNorm η₁ < d := (Finset.mem_filter.mp hη₁).2
      have hwt2 : hammingNorm η₂ < d := (Finset.mem_filter.mp hη₂).2
      have hne : ζ ≠ η₁ + η₂ := fun heq ↦ by have := heq ▸ hammingNorm_add_le η₁ η₂; omega
      have hf := zmodFourier_zmod2Sign_dotProduct (η₁ + η₂) ζ
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zmodFourier_sum_eq] at hf
      rw [mul_left_comm, hf, mul_zero]
    have hfour_2cP_zero : ∀ ξ : F2Vec (3 * d),
        BooleanFunction.zmodFourier (fun x ↦ (2 * c₀) • P x) ξ = 0 := fun ξ ↦ by
      by_cases hξ : ξ ∈ S_lt
      · have heq_fn : (fun x ↦ (2 * c₀) • P x) =
            (fun x ↦ BooleanFunction.zmod2Sign (dotProduct x allOnes) * (1 - c₀ ^ 2 - P x ^ 2)) :=
          funext hsq_eq
        rw [heq_fn, zmodFourier_mul_zmod2Sign _ _ allOnes (fun _ ↦ rfl) ξ]
        have hwt_ξ : hammingNorm ξ < d := (Finset.mem_filter.mp hξ).2
        have hwt_ζ : 2 * d < hammingNorm (allOnes + ξ) := by
          rw [hammingNorm_allOnes_add]; omega
        have hζ0 : allOnes + ξ ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt_ζ; omega
        have hc_vanish :
            BooleanFunction.zmodFourier (fun _ : F2Vec (3 * d) ↦ 1 - c₀ ^ 2) (allOnes + ξ) = 0 := by
          have hf := zmodFourier_zmod2Sign_dotProduct (0 : F2Vec (3 * d)) (allOnes + ξ)
          rw [ite_eq_right_iff.mpr (fun h ↦ (hζ0 h).elim), zmodFourier_sum_eq] at hf
          rw [zmodFourier_sum_eq]
          have hsum_c :
              ∑ x : F2Vec (3 * d),
                  (1 - c₀ ^ 2) * BooleanFunction.zmod2Sign (dotProduct x (allOnes + ξ)) =
                (1 - c₀ ^ 2) * ∑ x : F2Vec (3 * d),
                  BooleanFunction.zmod2Sign (dotProduct x 0) *
                    BooleanFunction.zmod2Sign (dotProduct x (allOnes + ξ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp
          rw [hsum_c, mul_left_comm, hf, mul_zero]
        have hsplit_fn : (fun x : F2Vec (3 * d) ↦ 1 - c₀ ^ 2 - P x ^ 2) =
            (fun _ ↦ 1 - c₀ ^ 2) + (-1 : ℝ) • (fun x ↦ P x ^ 2) := by
          ext x; simp [sub_eq_add_neg]
        rw [hsplit_fn, BooleanFunction.zmodFourier_add, hc_vanish, zero_add,
          BooleanFunction.zmodFourier_smul, hfour_Psq_vanish _ hwt_ζ, mul_zero]
      · change BooleanFunction.zmodFourier ((2 * c₀) • P) ξ = 0
        rw [BooleanFunction.zmodFourier_smul, hfour_P ξ,
          ite_eq_right_iff.mpr (fun h ↦ (hξ h).elim), mul_zero]
    have h2cP_zero : ∀ x : F2Vec (3 * d), 2 * c₀ * P x = 0 := fun x ↦ by
      have hinv := (BooleanFunction.zmodFourier_inversion (fun y ↦ (2 * c₀) • P y) x).symm
      simp_rw [hfour_2cP_zero, zero_mul, Finset.sum_const_zero] at hinv; simpa using hinv
    rcases eq_or_ne c₀ 0 with hc0 | hc0
    · have hs_eq : (s : ℝ) = (2 : ℝ) ^ (d - 1) := by
        have hdiv : (s : ℝ) / (2 : ℝ) ^ (d - 1) = 1 := by
          linarith [hc0, show c₀ = 1 - (s : ℝ) / (2 : ℝ) ^ (d - 1) from hc₀]
        exact (div_eq_one_iff_eq (by positivity : (2 : ℝ) ^ (d - 1) ≠ 0)).mp hdiv
      exact Or.inr (Or.inl (by exact_mod_cast hs_eq))
    · have hP0 : ∀ x : F2Vec (3 * d), P x = 0 :=
        fun x ↦ (mul_eq_zero.mp (h2cP_zero x)).resolve_left (mul_ne_zero two_ne_zero hc0)
      have hx0 : h 0 = c₀ := by rw [hdecomp 0, hP0 0, mul_zero, add_zero]
      have hcsq : c₀ ^ 2 = 1 := by rw [← hx0]; dsimp only [h]; split_ifs <;> norm_num
      rcases sq_eq_one_iff.mp hcsq with hc1 | hc1
      · have hs_eq : (s : ℝ) = 0 := by
          have h0 : 1 - (s : ℝ) / (2 : ℝ) ^ (d - 1) = 1 := hc₀.symm.trans hc1
          exact (div_eq_zero_iff.mp (by linarith : (s : ℝ) / (2 : ℝ) ^ (d - 1) = 0)).resolve_right
            (by positivity)
        exact Or.inl (by exact_mod_cast hs_eq)
      · have hs_eq : (s : ℝ) = 2 * (2 : ℝ) ^ (d - 1) := by
          have h0 : 1 - (s : ℝ) / (2 : ℝ) ^ (d - 1) = -1 := hc₀.symm.trans hc1
          exact (div_eq_iff (by positivity : (2 : ℝ) ^ (d - 1) ≠ 0)).mp
            (by linarith : (s : ℝ) / (2 : ℝ) ^ (d - 1) = 2)
        have hpow_nat : 2 ^ d = 2 * 2 ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_add, pow_one, mul_comm]
        have hs_nat : s = 2 ^ d := by
          rw [hpow_nat]
          exact_mod_cast (by push_cast; exact hs_eq : (s : ℝ) = ((2 * 2 ^ (d - 1) : ℕ) : ℝ))
        exact Or.inr (Or.inr hs_nat)
  · rintro (rfl | rfl | hsd)
    · exact subcubeLimit_zero d
    · have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
      refine le_antisymm (subcubeLimit_le_one d (2 ^ (d - 1))) (le_ciInf fun k ↦ ?_)
      exact (subcubeStat_evenWeightHyperplane hd1 (Nat.le_add_right d k)) ▸
        subcubeStat_le_maxSubcubeStat (d + k) d (2 ^ (d - 1)) (evenWeightHyperplane (d + k))
    · rw [hsd]; exact subcubeLimit_two_pow d

end Papers.arxiv_2604_13402
