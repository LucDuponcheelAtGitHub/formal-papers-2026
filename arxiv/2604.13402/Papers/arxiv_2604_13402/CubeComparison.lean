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

public import Papers.arxiv_2604_13402.CubeExtremal
public import Papers.arxiv_2604_13402.CubeTuran

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Cube Comparison Bounds (Alon–Axenovich–Goldwasser Theorem)

This module completes the formalization of the Alon–Axenovich–Goldwasser comparison bounds for
the axis-aligned subcube intersection statistic $\lambda(d, s)$ cited in Zixuan Xu's
*Affine Subspace Statistics in the Hypercube* (`arXiv:2604.13402v1`), building on
`CubeExtremal` (Item 1) and `CubeTuran` (Item 2).

## Main declarations

- `pow_one_sub_two_pow_neg_le_subcubeLimit_one`, `tendsto_pow_one_sub_two_pow_neg`,
  `exists_o_one_le_subcubeLimit_one`: probabilistic lower bound
  $(1 - 2^{-d})^{2^d - 1} \le \lambda(d, 1)$ and its asymptotic limit $e^{-1}$.
- `nonsingularNonzeroProb_le_subcubeLimit`: random nonzero-column matrix lower bound
  $c_d \le \lambda(d, s)$ for $1 \le d$ and $s \le 2^d$.
- `flatRankLimit_le_subcubeLimit`: rank-probability lower bound $c(d, k) \le \lambda(d, s)$ for
  $s = j \cdot 2^k \le 2^d$.
- `alon_axenovich_goldwasser`: unified statement of Items 1–5 for all $d \ge 2$.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Section 1.1 (`\label{thm:AAG}` Items 1–5):
    - Item 1 (`CubeExtremal`): `subcubeLimit_eq_one_iff`.
    - Item 2 (`CubeTuran`): `maxSubcubeStat_add_two_le_turan`, `subcubeLimit_le_turan`.
    - Item 3: `pow_one_sub_two_pow_neg_le_subcubeLimit_one`, `tendsto_pow_one_sub_two_pow_neg`,
      `exists_o_one_le_subcubeLimit_one`.
    - Item 4: `nonsingularNonzeroProb_le_subcubeLimit`.
    - Item 5: `flatRankLimit_le_subcubeLimit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13402

open Filter
open scoped Topology BigOperators

section ItemThree

private lemma sum_powerset_binomial {α : Type*} (T : Finset α) (p q : ℝ) :
    ∑ B ∈ T.powerset, p ^ B.card * q ^ (T.card - B.card) = (p + q) ^ T.card := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun B hB1 hB2 ↦ by
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB2
        exact ha ((Finset.mem_powerset.mp hB1) (Finset.mem_insert_self a C))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := fun B₁ hB₁ B₂ hB₂ heq ↦ by
      have ha1 : a ∉ B₁ := fun h ↦ ha (Finset.mem_powerset.mp hB₁ h)
      have ha2 : a ∉ B₂ := fun h ↦ ha (Finset.mem_powerset.mp hB₂ h)
      ext x; by_cases hx : x = a
      · exact iff_of_false (hx ▸ ha1) (hx ▸ ha2)
      · simpa [Finset.mem_insert, hx] using Finset.ext_iff.mp heq x
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha]
    have h1 : ∑ B ∈ s.powerset, p ^ B.card * q ^ (s.card + 1 - B.card) =
        q * (p + q) ^ s.card := by
      rw [← ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hle : B.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
      rw [show s.card + 1 - B.card = (s.card - B.card) + 1 by omega, pow_succ]; ring
    have h2 : ∑ B ∈ s.powerset, p ^ (insert a B).card * q ^ (s.card + 1 - (insert a B).card) =
        p * (p + q) ^ s.card := by
      rw [← ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
      have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
      rw [Finset.card_insert_of_notMem haB, Nat.add_sub_add_right, pow_succ]; ring
    rw [h1, h2, pow_succ]; ring

private lemma sum_powerset_inter_one {α : Type*} [DecidableEq α] (U Q : Finset α) {p q : ℝ}
    (hpq : p + q = 1) :
    ∑ A ∈ U.powerset, p ^ A.card * q ^ (U.card - A.card) = 1 ∧
      (Q ⊆ U →
        ∑ A ∈ U.powerset,
            (if (A ∩ Q).card = 1 then p ^ A.card * q ^ (U.card - A.card) else 0) =
          (Q.card : ℝ) * p * q ^ (Q.card - 1)) := by
  classical
  refine ⟨by rw [sum_powerset_binomial, hpq, one_pow], fun hQU ↦ ?_⟩
  have hinter : ∀ {B C : Finset α}, B ⊆ Q → C ⊆ U \ Q → (B ∪ C) ∩ Q = B := fun hB hC ↦ by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxQ⟩ ↦ hx.elim id fun hxC ↦ ((Finset.mem_sdiff.mp (hC hxC)).2 hxQ).elim,
      fun hxB ↦ ⟨Or.inl hxB, hB hxB⟩⟩
  have hsdiff : ∀ {B C : Finset α}, B ⊆ Q → C ⊆ U \ Q → (B ∪ C) \ Q = C := fun hB hC ↦ by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hxQ⟩ ↦ hx.elim (fun hxB ↦ (hxQ (hB hxB)).elim) id,
      fun hxC ↦ ⟨Or.inr hxC, (Finset.mem_sdiff.mp (hC hxC)).2⟩⟩
  have hbij :
      ∑ A ∈ U.powerset, (if (A ∩ Q).card = 1 then p ^ A.card * q ^ (U.card - A.card) else 0) =
        ∑ BC ∈ Q.powerset ×ˢ (U \ Q).powerset,
          (if BC.1.card = 1 then
            (p ^ BC.1.card * q ^ (Q.card - BC.1.card)) *
              (p ^ BC.2.card * q ^ ((U \ Q).card - BC.2.card)) else 0) := by
    refine (Finset.sum_bij (fun BC _ ↦ BC.1 ∪ BC.2) ?_ ?_ ?_ ?_).symm
    · intro BC hBC; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hBC
      exact Finset.mem_powerset.mpr
        (Finset.union_subset (hBC.1.trans hQU) (hBC.2.trans Finset.sdiff_subset))
    · intro BC₁ hBC₁ BC₂ hBC₂ heq
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hBC₁ hBC₂
      exact Prod.ext
        ((hinter hBC₁.1 hBC₁.2).symm.trans
          ((congrArg (fun S ↦ S ∩ Q) heq).trans (hinter hBC₂.1 hBC₂.2)))
        ((hsdiff hBC₁.1 hBC₁.2).symm.trans
          ((congrArg (fun S ↦ S \ Q) heq).trans (hsdiff hBC₂.1 hBC₂.2)))
    · intro A hA; rw [Finset.mem_powerset] at hA
      refine ⟨(A ∩ Q, A \ Q), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
        Finset.inter_subset_right, Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff hA Finset.Subset.rfl)⟩, ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · intro BC hBC; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hBC
      have hdisj : Disjoint BC.1 BC.2 :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (hBC.2 hx2)).2 (hBC.1 hx1)
      have hUcard : Q.card + (U \ Q).card = U.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQU,
          Nat.add_sub_cancel' (Finset.card_le_card hQU)]
      have hB1 : BC.1.card ≤ Q.card := Finset.card_le_card hBC.1
      have hC2 : BC.2.card ≤ (U \ Q).card := Finset.card_le_card hBC.2
      rw [hinter hBC.1 hBC.2, Finset.card_union_of_disjoint hdisj]
      split_ifs
      · rw [pow_add, show U.card - (BC.1.card + BC.2.card) =
            (Q.card - BC.1.card) + ((U \ Q).card - BC.2.card) by omega, pow_add]; ring
      · rfl
  rw [hbij, Finset.sum_product]
  have hfactor :
      ∑ B ∈ Q.powerset, ∑ C ∈ (U \ Q).powerset,
          (if B.card = 1 then (p ^ B.card * q ^ (Q.card - B.card)) *
            (p ^ C.card * q ^ ((U \ Q).card - C.card)) else 0) =
        (∑ B ∈ Q.powerset, if B.card = 1 then p ^ B.card * q ^ (Q.card - B.card) else 0) *
          (∑ C ∈ (U \ Q).powerset, p ^ C.card * q ^ ((U \ Q).card - C.card)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> simp [Finset.mul_sum]
  rw [hfactor, sum_powerset_binomial, hpq, one_pow, mul_one]
  have hfilt : Q.powerset.filter (fun B ↦ B.card = 1) = Q.powersetCard 1 := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [← Finset.sum_filter, hfilt]
  have hconst : ∑ B ∈ Q.powersetCard 1, p ^ B.card * q ^ (Q.card - B.card) =
      ∑ _B ∈ Q.powersetCard 1, p * q ^ (Q.card - 1) :=
    Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2, pow_one]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Nat.choose_one_right, nsmul_eq_mul]; ring

/-- Probabilistic lower bound (Alon–Axenovich–Goldwasser, Theorem 1.7 Item 3):
`(1 - 2 ^ (-d)) ^ (2 ^ d - 1) ≤ subcubeLimit d 1` for every `d : ℕ`. -/
theorem pow_one_sub_two_pow_neg_le_subcubeLimit_one (d : ℕ) :
    (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (2 ^ d - 1) ≤ subcubeLimit d 1 := by
  classical
  refine le_ciInf fun k ↦ ?_
  let n := d + k; let p : ℝ := (2 : ℝ) ^ (-(d : ℤ)); let q : ℝ := 1 - p
  have hpq : p + q = 1 := by dsimp only [q]; ring
  have hq0 : 0 ≤ q := by
    have : p ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega); dsimp only [q]; linarith
  let U : Finset (F2Vec n) := Finset.univ
  let w : Finset (F2Vec n) → ℝ := fun A ↦ p ^ A.card * q ^ (U.card - A.card)
  have hw0 : ∀ A : Finset (F2Vec n), 0 ≤ w A :=
    fun A ↦ mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hq0 _)
  have hsum_w : ∑ A ∈ U.powerset, w A = 1 := (sum_powerset_inter_one U (∅ : Finset _) hpq).1
  have hsub_val : ∀ c ∈ subcubeFinset n d,
      ∑ A ∈ U.powerset, (if (A ∩ subcubeToF2 n c).card = 1 then w A else 0) =
        (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (2 ^ d - 1) := fun c hc ↦ by
    have hpow_mul : ((2 ^ d : ℕ) : ℝ) * p = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) d,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    rw [(sum_powerset_inter_one U (subcubeToF2 n c) hpq).2 (Finset.subset_univ _),
      card_subcubeToF2_of_mem hc, hpow_mul, one_mul]
  have hden_pos : (0 : ℝ) < (subcubeFinset n d).card :=
    Nat.cast_pos.mpr (card_subcubeFinset_pos (Nat.le_add_right d k))
  have havg : (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (2 ^ d - 1) =
      ∑ A ∈ U.powerset, w A * subcubeStat n d 1 A := by
    have hswap :
        ∑ A ∈ U.powerset, w A * subcubeStat n d 1 A =
          ((subcubeFinset n d).card : ℝ)⁻¹ *
            ∑ c ∈ subcubeFinset n d,
              ∑ A ∈ U.powerset, (if (A ∩ subcubeToF2 n c).card = 1 then w A else 0) := by
      simp_rw [subcubeStat_eq_div, div_eq_mul_inv, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring
    rw [hswap, Finset.sum_congr rfl hsub_val, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hden_pos.ne', one_mul]
  calc (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (2 ^ d - 1)
      = ∑ A ∈ U.powerset, w A * subcubeStat n d 1 A := havg
    _ ≤ ∑ A ∈ U.powerset, w A * maxSubcubeStat n d 1 := Finset.sum_le_sum fun A _ ↦
        mul_le_mul_of_nonneg_left (subcubeStat_le_maxSubcubeStat n d 1 A) (hw0 A)
    _ = maxSubcubeStat n d 1 := by rw [← Finset.sum_mul, hsum_w, one_mul]

/-- Asymptotic limit of the Item 3 lower bound:
`(1 - 2 ^ (-d)) ^ (2 ^ d - 1) → e⁻¹` as `d → ∞`. -/
theorem tendsto_pow_one_sub_two_pow_neg :
    Tendsto (fun d : ℕ ↦ (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (2 ^ d - 1)) atTop (𝓝 ((Real.exp 1)⁻¹)) := by
  let u : ℕ → ℝ := fun d ↦ (2 : ℝ) ^ (-(d : ℤ))
  have hu0 : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).congr
      fun d ↦ by simp [u, inv_pow, zpow_neg, zpow_natCast]
  have hu_ne : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, Eventually.of_forall fun d ↦ zpow_ne_zero _ (by norm_num)⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    simpa using hsub.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hlog_u : Tendsto (fun d : ℕ ↦ Real.log (1 - u d)) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log (1 - 0) := Real.continuousAt_log (by norm_num)
    simpa [Function.comp_def] using hcont.tendsto.comp (tendsto_const_nhds.sub hu0)
  have hexp_arg :
      Tendsto (fun d : ℕ ↦ ((2 ^ d - 1 : ℕ) : ℝ) * Real.log (1 - u d)) atTop (𝓝 (-1)) := by
    have hlim : Tendsto (fun d : ℕ ↦ (u d)⁻¹ * Real.log (1 - u d) - Real.log (1 - u d))
        atTop (𝓝 (-1)) := by simpa using (hderiv.tendsto_slope_zero.comp hu_ne).sub hlog_u
    refine hlim.congr fun d ↦ ?_
    have hpow1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hinv : (u d)⁻¹ = (2 : ℝ) ^ d := by simp [u, zpow_neg, zpow_natCast]
    push_cast [hpow1]; rw [hinv]; ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  rw [Real.exp_neg] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hpos : 0 < 1 - u d := by
    have hlt : u d < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega); linarith
  dsimp only [Function.comp_def]; rw [← Real.log_pow, Real.exp_log (pow_pos hpos _)]

/-- Little-$o(1)$ form of Item 3: there exists `r : ℕ → ℝ` tending to `0` such that
`(1 + r d) * (Real.exp 1)⁻¹ ≤ subcubeLimit d 1` for every `d : ℕ`. -/
theorem exists_o_one_le_subcubeLimit_one :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ d : ℕ, (1 + r d) * (Real.exp 1)⁻¹ ≤ subcubeLimit d 1 := by
  let r : ℕ → ℝ := fun d ↦ (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (2 ^ d - 1) * Real.exp 1 - 1
  refine ⟨r, ?_, fun d ↦ ?_⟩
  · have h := (tendsto_pow_one_sub_two_pow_neg.mul_const (Real.exp 1)).sub_const 1
    rwa [inv_mul_cancel₀ (Real.exp_pos 1).ne', sub_self] at h
  · dsimp only [r]
    rw [add_sub_cancel, mul_assoc, mul_inv_cancel₀ (Real.exp_pos 1).ne', mul_one]
    exact pow_one_sub_two_pow_neg_le_subcubeLimit_one d

end ItemThree

section ItemFour

/-- Random nonzero-column matrix lower bound (Alon–Axenovich–Goldwasser, Theorem 1.7 Item 4):
`nonsingularNonzeroProb d ≤ subcubeLimit d s` for `1 ≤ d` and `s ≤ 2 ^ d`. -/
theorem nonsingularNonzeroProb_le_subcubeLimit {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ 2 ^ d) :
    nonsingularNonzeroProb d ≤ subcubeLimit d s := by
  classical
  have hs_le : s ≤ (Finset.univ : Finset (F2Vec d)).card := by
    rw [Finset.card_univ, card_f2Vec]; exact hs
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hs_le
  let NZ := {v : F2Vec d // v ≠ 0}
  have hNZ_nonempty : Nonempty NZ := ⟨⟨Pi.single ⟨0, hd⟩ 1, fun h ↦ by
    have h0 := congr_fun h ⟨0, hd⟩; simp at h0⟩⟩
  refine le_ciInf fun k ↦ ?_
  let n := d + k; have hdn : d ≤ n := Nat.le_add_right d k
  let L : (Fin n → NZ) → (F2Vec n →ₗ[ZMod 2] F2Vec d) := fun B ↦
    { toFun := fun x ↦ ∑ i : Fin n, x i • (B i).1
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by simp [Finset.smul_sum, smul_smul] }
  let A : (Fin n → NZ) → Finset (F2Vec n) := fun B ↦ Finset.univ.filter (fun x ↦ L B x ∈ S)
  have hc_frac : ∀ c ∈ subcubeFinset n d,
      nonsingularNonzeroProb d ≤
        (((Finset.univ : Finset (Fin n → NZ)).filter
          (fun B ↦ (A B ∩ subcubeToF2 n c).card = s)).card : ℝ) /
          ((Fintype.card (Fin n → NZ) : ℕ) : ℝ) := fun c hc ↦ by
    let T : Finset (Fin n) := (Subcube.isFiniteDim_of_finite c).freeFinset
    have hT : T.card = d := by
      rw [(Subcube.isFiniteDim_of_finite c).card_freeFinset, mem_subcubeFinset.mp hc]
    let e : Fin d ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])).symm
    let base : F2Vec n := BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex
    have hdir_iff : ∀ v : F2Vec n, v ∈ subcubeDir n c ↔ ∀ i, i ∉ T → v i = 0 := fun v ↦ by
      rw [mem_subcubeDir_iff]
      refine ⟨fun hv i hi ↦ ?_,
        fun hv i b hci ↦ hv i (by rw [Subcube.mem_freeFinset_iff, hci]; simp)⟩
      obtain ⟨b, hb⟩ :=
        Option.ne_none_iff_exists'.mp fun h ↦ hi ((Subcube.mem_freeFinset_iff _).mpr h)
      exact hv i b hb
    let g : F2Vec d → F2Vec n := fun u i ↦ if hi : i ∈ T then u (e.symm ⟨i, hi⟩) else 0
    have hg_dir : ∀ u : F2Vec d, g u ∈ subcubeDir n c :=
      fun u ↦ (hdir_iff (g u)).mpr fun i hi ↦ by simp [g, hi]
    have hgood : ∀ B : Fin n → NZ,
        LinearIndependent (ZMod 2) (fun j : Fin d ↦ (B (e j).1).1) →
          (A B ∩ subcubeToF2 n c).card = s := fun B hli ↦ by
      let M : F2Vec d →ₗ[ZMod 2] F2Vec d :=
        { toFun := fun u ↦ ∑ j : Fin d, u j • (B (e j).1).1
          map_add' := fun u₁ u₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a u ↦ by simp [Finset.smul_sum, smul_smul] }
      have hM_inj : Function.Injective M := (injective_iff_map_eq_zero M).mpr fun u hu ↦
        funext fun j ↦ (Fintype.linearIndependent_iff.mp hli) u hu j
      have hM_bij : Function.Bijective M :=
        (Fintype.bijective_iff_injective_and_card M).mpr ⟨hM_inj, rfl⟩
      have hLM : ∀ u : F2Vec d, L B (g u) = M u := fun u ↦ by
        change (∑ i : Fin n, g u i • (B i).1) = ∑ j : Fin d, u j • (B (e j).1).1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ T), g u i • (B i).1 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [g, (Finset.mem_filter.mp hi).2]
        rw [hzero, add_zero]
        refine (Finset.sum_bij (fun j _ ↦ (e j).1)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e j).2⟩)
          (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
          (fun i hi ↦ ⟨e.symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by simp⟩)
          fun j _ ↦ by
            simp only [g, (e j).2, ↓reduceDIte, Subtype.coe_eta, e.symm_apply_apply]).symm
      have hx_rep : ∀ x ∈ subcubeToF2 n c, ∃ u : F2Vec d, x = base + g u := fun x hx ↦ by
        have hv : x - base ∈ subcubeDir n c := by
          simpa [base, subcubeToAff_def, AffineSubspace.mem_mk', vsub_eq_sub] using
            mem_subcubeToAff_iff.mpr hx
        refine ⟨fun j ↦ (x - base) (e j).1, funext fun i ↦ ?_⟩
        by_cases hi : i ∈ T
        · simp [g, hi]
        · have hxi : x i = base i := sub_eq_zero.mp ((hdir_iff (x - base)).mp hv i hi)
          simp [g, hi, hxi]
      rw [← hScard]
      refine Finset.card_bij (fun x _ ↦ L B x)
        (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ heq
        obtain ⟨u₁, rfl⟩ := hx_rep x₁ (Finset.mem_inter.mp hx₁).2
        obtain ⟨u₂, rfl⟩ := hx_rep x₂ (Finset.mem_inter.mp hx₂).2
        rw [map_add, map_add, hLM, hLM] at heq; rw [hM_inj (add_left_cancel heq)]
      · intro y hy
        obtain ⟨u, hu⟩ := hM_bij.2 (y - L B base)
        have hmem : base + g u ∈ subcubeToF2 n c := by
          rw [← mem_subcubeToAff_iff, subcubeToAff_def, AffineSubspace.mem_mk', vsub_eq_sub,
            add_sub_cancel_left]
          exact hg_dir u
        have hLy : L B (base + g u) = y := by rw [map_add, hLM, hu, add_sub_cancel]
        exact ⟨base + g u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hLy ▸ hy⟩, hmem⟩, hLy⟩
    let ψ : (Fin n → NZ) ≃ (Fin d → NZ) × ({i : Fin n // i ∉ T} → NZ) :=
      { toFun := fun B ↦ (fun j ↦ B (e j).1, fun i ↦ B i.1)
        invFun := fun p i ↦ if hi : i ∈ T then p.1 (e.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
        left_inv := fun B ↦ funext fun i ↦ by dsimp only; split_ifs with hi <;> simp
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ by simp [(e j).2])
          (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
    let goodD := (Finset.univ : Finset (Fin d → NZ)).filter
      (fun M ↦ LinearIndependent (ZMod 2) (fun j : Fin d ↦ (M j).1))
    have hcard_li :
        ((Finset.univ : Finset (Fin n → NZ)).filter
          (fun B ↦ LinearIndependent (ZMod 2) (fun j : Fin d ↦ (B (e j).1).1))).card =
          goodD.card * Fintype.card ({i : Fin n // i ∉ T} → NZ) := by
      have hbij :
          ((Finset.univ : Finset (Fin n → NZ)).filter
            (fun B ↦ LinearIndependent (ZMod 2) (fun j : Fin d ↦ (B (e j).1).1))).card =
            (goodD ×ˢ (Finset.univ : Finset ({i : Fin n // i ∉ T} → NZ))).card := by
        refine Finset.card_bij (fun B _ ↦ ψ B) ?_ (fun _ _ _ _ h ↦ ψ.injective h) ?_
        · intro B hB; exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2⟩, Finset.mem_univ _⟩
        · rintro ⟨B₁, B₂⟩ hp
          refine ⟨ψ.symm (B₁, B₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            ψ.apply_symm_apply _⟩
          simpa [ψ, (e _).2] using (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      rw [hbij, Finset.card_product, Finset.card_univ]
    have hcard_tot : Fintype.card (Fin n → NZ) =
        Fintype.card (Fin d → NZ) * Fintype.card ({i : Fin n // i ∉ T} → NZ) := by
      rw [Fintype.card_congr ψ, Fintype.card_prod]
    have hrest_pos : (0 : ℝ) < (Fintype.card ({i : Fin n // i ∉ T} → NZ) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hprob_eq : nonsingularNonzeroProb d =
          (((Finset.univ : Finset (Fin n → NZ)).filter
            (fun B ↦ LinearIndependent (ZMod 2) (fun j : Fin d ↦ (B (e j).1).1))).card : ℝ) /
            ((Fintype.card (Fin n → NZ) : ℕ) : ℝ) := by
      rw [nonsingularNonzeroProb_def, hcard_li, hcard_tot]; push_cast
      rw [mul_div_mul_right _ _ hrest_pos.ne']
    rw [hprob_eq]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun B hB ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hgood B (Finset.mem_filter.mp hB).2⟩
  have hdenB_pos : (0 : ℝ) < (Fintype.card (Fin n → NZ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdenC_pos : (0 : ℝ) < (subcubeFinset n d).card :=
    Nat.cast_pos.mpr (card_subcubeFinset_pos hdn)
  have havg_sum :
      ((Fintype.card (Fin n → NZ) : ℝ)⁻¹ * ∑ B : Fin n → NZ, subcubeStat n d s (A B)) =
        ((subcubeFinset n d).card : ℝ)⁻¹ *
          ∑ c ∈ subcubeFinset n d,
            (((Finset.univ : Finset (Fin n → NZ)).filter
              (fun B ↦ (A B ∩ subcubeToF2 n c).card = s)).card : ℝ) /
              ((Fintype.card (Fin n → NZ) : ℕ) : ℝ) := by
    simp_rw [subcubeStat_eq_div, div_eq_mul_inv, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun B _ ↦ by ring
  calc nonsingularNonzeroProb d
      = ((subcubeFinset n d).card : ℝ)⁻¹ * ∑ _c ∈ subcubeFinset n d, nonsingularNonzeroProb d := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hdenC_pos.ne', one_mul]
    _ ≤ ((subcubeFinset n d).card : ℝ)⁻¹ * ∑ c ∈ subcubeFinset n d,
          (((Finset.univ : Finset (Fin n → NZ)).filter
            (fun B ↦ (A B ∩ subcubeToF2 n c).card = s)).card : ℝ) /
            ((Fintype.card (Fin n → NZ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hc_frac) (inv_nonneg.mpr hdenC_pos.le)
    _ = (Fintype.card (Fin n → NZ) : ℝ)⁻¹ * ∑ B : Fin n → NZ, subcubeStat n d s (A B) :=
        havg_sum.symm
    _ ≤ (Fintype.card (Fin n → NZ) : ℝ)⁻¹ * ∑ _B : Fin n → NZ, maxSubcubeStat n d s :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun B _ ↦ subcubeStat_le_maxSubcubeStat n d s _)
          (inv_nonneg.mpr hdenB_pos.le)
    _ = maxSubcubeStat n d s := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hdenB_pos.ne', one_mul]

end ItemFour

section ItemFive

/-- Rank-probability lower bound (Alon–Axenovich–Goldwasser, Theorem 1.7 Item 5):
`flatRankLimit d k ≤ subcubeLimit d s` whenever `s = j * 2 ^ k` and `s ≤ 2 ^ d`. -/
theorem flatRankLimit_le_subcubeLimit {d k j s : ℕ} (hs_eq : s = j * 2 ^ k) (hs : s ≤ 2 ^ d) :
    flatRankLimit d k ≤ subcubeLimit d s := by
  by_cases hkd : k ≤ d
  · exact (flatRankLimit_le_flatLimit hkd hs_eq hs).trans flatLimit_le_subcubeLimit
  · have h2 : 2 ^ d < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hj0 : j = 0 := by
      by_contra hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      have := Nat.le_mul_of_pos_left (2 ^ k) hj1; omega
    rw [hs_eq, hj0, zero_mul, subcubeLimit_zero]; exact flatRankLimit_le_one d k

end ItemFive

/-- Combined Alon–Axenovich–Goldwasser theorem (Items 1–5) for all `d ≥ 2`. -/
theorem alon_axenovich_goldwasser {d : ℕ} (hd : 2 ≤ d) :
    (∀ s ≤ 2 ^ d, subcubeLimit d s = 1 ↔ s = 0 ∨ s = 2 ^ (d - 1) ∨ s = 2 ^ d) ∧
      (∀ s, 1 < s → s < 2 ^ (d - 1) →
        subcubeLimit d s ≤ maxSubcubeStat (d + 2) d s ∧
          maxSubcubeStat (d + 2) d s ≤
            (1 - 1 / (4 * (s : ℝ) - 1)) * (1 + 1 / ((d : ℝ) + 1))) ∧
      (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (2 ^ d - 1) ≤ subcubeLimit d 1 ∧
      (∀ s, 1 ≤ s → s ≤ 2 ^ d → nonsingularNonzeroProb d ≤ subcubeLimit d s) ∧
      (∀ s k j : ℕ, s ≤ 2 ^ d → s = j * 2 ^ k → flatRankLimit d k ≤ subcubeLimit d s) :=
  ⟨fun _ hs ↦ subcubeLimit_eq_one_iff hd hs,
    fun _ hs1 _ ↦ subcubeLimit_le_turan hs1,
    pow_one_sub_two_pow_neg_le_subcubeLimit_one d,
    fun _ _ hs ↦ nonsingularNonzeroProb_le_subcubeLimit (le_trans (by decide) hd) hs,
    fun _ _ _ hs hs_eq ↦ flatRankLimit_le_subcubeLimit hs_eq hs⟩

/-- Joint non-vacuity check for `alon_axenovich_goldwasser` at `d = 3`: verifies all five
comparison assertions simultaneously on concrete valid parameters (`s = 4`, `s = 2`, `s = 1`,
`k = 1`). -/
theorem nonvacuity_alon_axenovich_goldwasser_d3 :
    subcubeLimit 3 4 = 1 ∧
      subcubeLimit 3 2 ≤ maxSubcubeStat 5 3 2 ∧
      maxSubcubeStat 5 3 2 ≤ (6 / 7 : ℝ) * (5 / 4 : ℝ) ∧
      (7 / 8 : ℝ) ^ 7 ≤ subcubeLimit 3 1 ∧
      (0.2887 : ℝ) < nonsingularNonzeroProb 3 ∧
      nonsingularNonzeroProb 3 ≤ subcubeLimit 3 2 ∧
      flatRankLimit 3 1 = 21 / 32 ∧
      (21 / 32 : ℝ) ≤ subcubeLimit 3 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := alon_axenovich_goldwasser (d := 3) (by decide)
  have h1_4 := (h1 4 (by decide)).mpr (Or.inr (Or.inl (by decide)))
  have h2_2 := h2 2 (by decide) (by decide)
  have h2_val : (1 - 1 / (4 * ((2 : ℕ) : ℝ) - 1)) * (1 + 1 / (((3 : ℕ) : ℝ) + 1)) =
      (6 / 7 : ℝ) * (5 / 4 : ℝ) := by norm_num
  rw [h2_val] at h2_2
  have h3_val : (1 - (2 : ℝ) ^ (-((3 : ℕ) : ℤ))) ^ (2 ^ 3 - 1) = (7 / 8 : ℝ) ^ 7 := by norm_num
  rw [h3_val] at h3
  have h4_2 := h4 2 (by decide) (by decide)
  have hns_lb : (0.2887 : ℝ) < nonsingularNonzeroProb 3 :=
    qBinomConst_two_inv_bounds.1.trans (qBinomConst_two_inv_lt_nonsingularNonzeroProb 3)
  have h5_2 := h5 2 1 1 (by decide) (by decide)
  have hrank : flatRankLimit 3 1 = 21 / 32 := by
    rw [flatRankLimit_def, show 3 - 1 = 2 by decide, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  exact ⟨h1_4, h2_2.1, h2_2.2, h3, hns_lb, h4_2, hrank, hrank ▸ h5_2⟩

end Papers.arxiv_2604_13402
