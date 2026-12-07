module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28741.BCHCode

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Papers.arxiv_2607_28741.BinaryQuadForms
import Papers.arxiv_2607_28741.PuncturedGRM

/-!
# Kasami–Lin Minimum Distance Formula for Binary Narrow-Sense BCH Codes

This module formalizes Section III, Lemma 2 (`\label{kl}`, Kasami and Lin 1972) of Run Zheng,
Yaoran Yang, Yutong Zhang, Haode Yan, and Maosheng Xiong, *Counterexamples to Charpin's Conjecture
on BCH codes* (`arXiv:2607.28741v3`) under standard Lean axioms:

* `Papers.arxiv_2607_28741.hammingMinDist_bchCode_kasamiLin` (Lemma 2 `\label{kl}`): for
  $|F| = 2$, $1 \le i$, $i + j + 2 \le m$, $j + 2i \le m$, and
  $\delta = 2^{m - 1 - j} - 2^{m - 1 - j - i} - 1$, every primitive $(2^m - 1)$-st root of unity
  $\beta \in E$ satisfies $d(\mathcal{C}_{(2, m, \delta)}) = \delta$.

## Source correspondence
Section III, Lemma 2 of `arXiv:2607.28741v3` (citing T. Kasami and S. Lin,
*Some results on the minimum weight of primitive BCH codes*, IEEE Trans. Inf. Theory 18 (1972),
824–825).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_28741

open Finset Polynomial

private lemma exists_quadLag_div_two {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (hq : Fintype.card F = 2) {m : ℕ} (hm : 2 ≤ m)
    (hfin : Module.finrank F K = m) :
    ∃ (Q : K[X]) (hQ : Q ∈ quadLagSubmodule K m (m / 2)),
      (∀ z : K, Q.eval z = 0 ∨ Q.eval z = 1) ∧
      Module.finrank F (radSubmodule hq hQ) = m - 2 * (m / 2) := by
  have : Finite K := Module.finite_of_finite F; let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ m := by rw [Module.card_eq_pow_finrank (K := F), hq, hfin]
  set i₀ := m / 2
  rcases (by omega : m = 2 * i₀ ∨ m = 2 * i₀ + 1) with hm_ev | hm_odd
  · let Q₀ : K[X] := ∑ t ∈ Finset.range i₀, X ^ (2 ^ t + 2 ^ (t + i₀))
    have hQ₀ : Q₀ ∈ quadLagSubmodule K m i₀ := Submodule.sum_mem _ fun t ht ↦
      X_pow_lag_mem_quadLag (isLagPair_iff.mpr (by
        have := Finset.mem_range.mp ht
        exact ⟨by omega, by omega, Or.inl (by omega), by omega, by omega⟩))
    have hev_Q₀ (z : K) : Q₀.eval z = ∑ t ∈ Finset.range i₀, z ^ (2 ^ t + 2 ^ (t + i₀)) := by
      change Polynomial.evalRingHom z Q₀ = _; rw [map_sum]; simp
    have hQ₀_zo (z : K) : Q₀.eval z = 0 ∨ Q₀.eval z = 1 := by
      apply eq_zero_or_eq_one_of_sq_eq; have hz : z ^ (2 ^ m) = z := hcard ▸ FiniteField.pow_card z
      have hsq : Q₀.eval z ^ 2 = ∑ t ∈ Finset.range i₀, z ^ (2 ^ (t + 1) + 2 ^ (t + 1 + i₀)) := by
        rw [hev_Q₀, show (∑ t ∈ Finset.range i₀, z ^ (2 ^ t + 2 ^ (t + i₀))) ^ 2 =
          (∑ t ∈ Finset.range i₀, z ^ (2 ^ t + 2 ^ (t + i₀))) ^ (2 ^ 1) from rfl,
          sum_pow_two_pow_of_card_two hq 1]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [pow_one, pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ,
            show t + i₀ + 1 = t + 1 + i₀ by omega, ← pow_add]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₀ ≠ 0)
      rw [hsq, hev_Q₀, hr, Finset.sum_range_succ, Finset.sum_range_succ',
        show z ^ (2 ^ (r + 1) + 2 ^ (r + 1 + (r + 1))) = z ^ (2 ^ 0 + 2 ^ (0 + (r + 1))) by
          rw [show r + 1 + (r + 1) = m by omega, pow_add, hz, zero_add, pow_zero, pow_add z,
            pow_one, mul_comm], add_comm]
    have hpol (x y : K) : polarEval Q₀ x y = (trPoly K m).eval (x ^ (2 ^ i₀) * y) := by
      have hx : x ^ (2 ^ m) = x := hcard ▸ FiniteField.pow_card x
      rw [polarEval_finset_sum]; simp only [polarEval_X_pow_add hq, Finset.sum_add_distrib]
      have hs1 : (∑ t ∈ Finset.range i₀, x ^ (2 ^ t) * y ^ (2 ^ (t + i₀))) =
          ∑ t ∈ Finset.range i₀, (x ^ (2 ^ i₀) * y) ^ (2 ^ (i₀ + t)) :=
        Finset.sum_congr rfl fun t ht ↦ by
          have ht_lt : t < m := by have := Finset.mem_range.mp ht; omega
          rw [add_comm i₀ t, mul_pow, ← pow_mul, ← pow_add, show i₀ + (t + i₀) = t + m by omega,
            ← pow_two_pow_mod_of_pow_eq hx (t + m), Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
      have hs2 : (∑ t ∈ Finset.range i₀, y ^ (2 ^ t) * x ^ (2 ^ (t + i₀))) =
          ∑ t ∈ Finset.range i₀, (x ^ (2 ^ i₀) * y) ^ (2 ^ t) := Finset.sum_congr rfl fun t _ ↦ by
        rw [mul_pow, ← pow_mul, ← pow_add, add_comm i₀ t, mul_comm]
      rw [hs1, hs2, add_comm, ← Finset.sum_range_add (fun s ↦ (x ^ (2 ^ i₀) * y) ^ (2 ^ s)) i₀ i₀,
        show i₀ + i₀ = m by omega, eval_trPoly]
    have hrad : radSubmodule hq hQ₀ = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      exact eq_zero_of_pow_eq_zero <| trPoly_nondegenerate (by omega) hcard fun y ↦ by
        rw [← hpol x y]; exact (mem_radSubmodule ..).mp hx y
    exact ⟨Q₀, hQ₀, hQ₀_zo, by rw [hrad, finrank_bot]; omega⟩
  · let Q₀ : K[X] := ∑ t ∈ Finset.range m, X ^ (2 ^ t + 2 ^ ((t + i₀) % m))
    have hQ₀ : Q₀ ∈ quadLagSubmodule K m i₀ := Submodule.sum_mem _ fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht; refine X_pow_lag_mem_quadLag (isLagPair_iff.mpr ?_)
      by_cases hlt : t + i₀ < m
      · rw [Nat.mod_eq_of_lt hlt]; exact ⟨ht', hlt, Or.inl (by omega), by omega, by omega⟩
      · have hsub_lt : t + i₀ - m < m := by omega
        rw [show (t + i₀) % m = t + i₀ - m by
          conv_lhs => rw [show t + i₀ = (t + i₀ - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]]
        exact ⟨ht', hsub_lt, Or.inr (by omega), by omega, by omega⟩
    have hev_Q₀ (z : K) : Q₀.eval z = ∑ t ∈ Finset.range m, z ^ (2 ^ t + 2 ^ ((t + i₀) % m)) := by
      change Polynomial.evalRingHom z Q₀ = _; rw [map_sum]; simp
    have hQ₀_zo (z : K) : Q₀.eval z = 0 ∨ Q₀.eval z = 1 := by
      apply eq_zero_or_eq_one_of_sq_eq; have hz : z ^ (2 ^ m) = z := hcard ▸ FiniteField.pow_card z
      calc Q₀.eval z ^ 2 = ∑ t ∈ Finset.range m, (z ^ (2 ^ t + 2 ^ ((t + i₀) % m))) ^ (2 ^ 1) := by
            rw [hev_Q₀, ← sum_pow_two_pow_of_card_two hq 1]; rfl
        _ = ∑ t ∈ Finset.range m, z ^ (2 ^ ((t + 1) % m) + 2 ^ (((t + 1) % m + i₀) % m)) :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [pow_one, pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ,
              ← pow_two_pow_mod_of_pow_eq hz (t + 1),
              ← pow_two_pow_mod_of_pow_eq hz ((t + i₀) % m + 1), ← pow_add]
            congr 2; rw [Nat.mod_add_mod, Nat.mod_add_mod, show t + i₀ + 1 = t + 1 + i₀ by omega]
        _ = Q₀.eval z := by
          rw [sum_range_add_mod (by omega) 1 (fun s ↦ z ^ (2 ^ s + 2 ^ ((s + i₀) % m))), hev_Q₀]
    have hpol (x y : K) :
        polarEval Q₀ x y = (trPoly K m).eval ((x ^ (2 ^ i₀) + x ^ (2 ^ (i₀ + 1))) * y) := by
      have hx : x ^ (2 ^ m) = x := hcard ▸ FiniteField.pow_card x
      rw [polarEval_finset_sum]; simp only [polarEval_X_pow_add hq, Finset.sum_add_distrib]
      have hs1 : (∑ t ∈ Finset.range m, x ^ (2 ^ t) * y ^ (2 ^ ((t + i₀) % m))) =
          ∑ s ∈ Finset.range m, (x ^ (2 ^ (i₀ + 1))) ^ (2 ^ s) * y ^ (2 ^ s) := by
        rw [← sum_range_add_mod (by omega : 0 < m) (i₀ + 1)
          (fun t ↦ x ^ (2 ^ t) * y ^ (2 ^ ((t + i₀) % m)))]
        exact Finset.sum_congr rfl fun s hs ↦ by
          rw [Nat.mod_add_mod, show s + (i₀ + 1) + i₀ = s + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (Finset.mem_range.mp hs),
            pow_two_pow_mod_of_pow_eq hx (s + (i₀ + 1)), add_comm s, pow_add, pow_mul]
      have hs2 : (∑ t ∈ Finset.range m, y ^ (2 ^ t) * x ^ (2 ^ ((t + i₀) % m))) =
          ∑ s ∈ Finset.range m, (x ^ (2 ^ i₀)) ^ (2 ^ s) * y ^ (2 ^ s) :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [pow_two_pow_mod_of_pow_eq hx (s + i₀), add_comm s, pow_add, pow_mul, mul_comm]
      rw [hs1, hs2, add_comm, ← Finset.sum_add_distrib, eval_trPoly]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, add_pow_two_pow_of_card_two hq, add_mul]
    have hrad : radSubmodule hq hQ₀ = Submodule.span F {(1 : K)} := by
      refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr <|
        (mem_radSubmodule ..).mpr fun y ↦ by rw [hpol 1 y]; simp [add_self_eq_zero_of_card_two hq])
      have hc0 := trPoly_nondegenerate (by omega) hcard fun y ↦ by
        rw [← hpol x y]; exact (mem_radSubmodule ..).mp hx y
      have hpow0 : (x + x ^ 2) ^ (2 ^ i₀) = 0 := by
        rwa [add_pow_two_pow_of_card_two hq, ← pow_mul, ← pow_succ']
      have hsq : x ^ 2 = x := by
        linear_combination -(eq_zero_of_pow_eq_zero hpow0) + add_self_eq_zero_of_card_two hq (x ^ 2)
      rcases eq_zero_or_eq_one_of_sq_eq hsq with rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span rfl
    exact ⟨Q₀, hQ₀, hQ₀_zo, by rw [hrad, finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)]; omega⟩

private lemma exists_quadLag_step {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (hq : Fintype.card F = 2) {m k : ℕ} (hk : 1 ≤ k)
    (hkm : 2 * (k + 1) ≤ m) (hfin : Module.finrank F K = m) {Q : K[X]}
    (hQ : Q ∈ quadLagSubmodule K m (k + 1)) (hQ_zo : ∀ z : K, Q.eval z = 0 ∨ Q.eval z = 1)
    (hQ_rad : Module.finrank F (radSubmodule hq hQ) = m - 2 * (k + 1)) :
    ∃ (Q' : K[X]) (hQ' : Q' ∈ quadLagSubmodule K m k),
      (∀ z : K, Q'.eval z = 0 ∨ Q'.eval z = 1) ∧
      Module.finrank F (radSubmodule hq hQ') = m - 2 * k := by
  have : Finite K := Module.finite_of_finite F; let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ m := by rw [Module.card_eq_pow_finrank (K := F), hq, hfin]
  have hm1 : 1 ≤ m := by omega
  let W := radSubmodule hq hQ
  have hfinW : Module.finrank F W = m - 2 * (k + 1) := hQ_rad
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : K, v₀ ∉ W := by
    by_contra! hall; have := hfinW
    rw [Submodule.eq_top_iff'.mpr hall, finrank_top, hfin] at this; omega
  obtain ⟨φ, hφW, hφv₀⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[F] F) hv₀ (1 : F)
  obtain ⟨c, hc_eq⟩ := exists_trLinearPoly_eq_linearMap hq hm1 hfin φ
  have hc0 : c ≠ 0 := fun hc0 ↦ zero_ne_one <| by
    have h0 := hc_eq v₀
    rwa [hc0, eval_trLinearPoly, zero_mul, eval_trPoly_zero, hφv₀, map_one] at h0
  have hsq_inj : Function.Injective (fun z : K ↦ z ^ 2) := fun x y hxy ↦ by
    have h2 := two_eq_zero_of_card_two (K := K) hq
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
      (by linear_combination hxy - x * y * h2 + y ^ 2 * h2))
  obtain ⟨w, hw_sq⟩ := Finite.injective_iff_surjective.mp hsq_inj c⁻¹; dsimp only at hw_sq
  have hw0 : w ≠ 0 := by rintro rfl; exact inv_ne_zero hc0 (by simpa using hw_sq.symm)
  let T : K →ₗ[F] K := mkLinearMapOfAdd hq (fun z ↦ z ^ 2 + w * z) fun x y ↦ by
    linear_combination x * y * two_eq_zero_of_card_two (K := K) hq
  have hkerT : LinearMap.ker T = Submodule.span F {w} := by
    refine le_antisymm (fun z hz ↦ ?_) ?_
    · have hz0 : z ^ 2 + w * z = 0 := LinearMap.mem_ker.mp hz
      rcases mul_eq_zero.mp (by linear_combination hz0 : z * (z + w) = 0) with rfl | hzw
      · exact Submodule.zero_mem _
      · rw [show z = w by linear_combination hzw - add_self_eq_zero_of_card_two hq w]
        exact Submodule.subset_span rfl
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      simp [T, ← sq, add_self_eq_zero_of_card_two hq]
  have hfin_kerT : Module.finrank F (LinearMap.ker T) = 1 := by
    rw [hkerT, finrank_span_singleton hw0]
  let H := LinearMap.range T
  have hfin_H : Module.finrank F H = m - 1 := by
    have hrr : Module.finrank F H + Module.finrank F (LinearMap.ker T) = Module.finrank F K :=
      LinearMap.finrank_range_add_finrank_ker T
    rw [hfin_kerT, hfin] at hrr; omega
  have hφ_ne : φ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hφv₀, h0]; rfl)
  have hH_le_kerφ : H ≤ LinearMap.ker φ := by
    rintro _ ⟨z, rfl⟩; rw [LinearMap.mem_ker]; apply (algebraMap F K).injective
    rw [map_zero, ← hc_eq, eval_trLinearPoly]
    have hcw : c * T z = (w⁻¹ * z) ^ 2 + w⁻¹ * z := by
      have hcw2 : c * w ^ 2 = 1 := by rw [hw_sq, mul_inv_cancel₀ hc0]
      change c * (z ^ 2 + w * z) = _; field_simp [hw0]; linear_combination (z ^ 2 + w * z) * hcw2
    rw [hcw, eval_trPoly_add hq, eval_trPoly_sq_arg hq hm1 hcard, add_self_eq_zero_of_card_two hq]
  have hH_eq_kerφ : H = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hH_le_kerφ
    (by rw [hfin_H, finrank_ker_dual_of_ne_zero hq hφ_ne, hfin])
  have hW_le_H : W ≤ H := fun x hx ↦ hH_eq_kerφ.symm ▸ LinearMap.mem_ker.mpr
    (by simpa using LinearMap.congr_fun hφW ⟨x, hx⟩)
  let BMap := polarBilinMap (F := F) hq hQ hQ_zo
  have hker_B : LinearMap.ker BMap = W := by ext x; simp [BMap, LinearMap.ext_iff, W]
  have hrange_B : LinearMap.range BMap = W.dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩; rw [Submodule.mem_dualAnnihilator]; intro w hw
      rw [polarBilinMap_apply, toBase_eq_zero_iff, polarEval_symm]
      exact (mem_radSubmodule ..).mp hw x
    · have hrr := LinearMap.finrank_range_add_finrank_ker BMap
      have hda := Subspace.finrank_add_finrank_dualAnnihilator_eq W; rw [hker_B] at hrr; omega
  let Hperp := H.dualAnnihilator.comap BMap
  have hHda_le : H.dualAnnihilator ≤ LinearMap.range BMap :=
    hrange_B.symm ▸ Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hW_le_H
  have hfin_Hperp : Module.finrank F Hperp = m - 2 * (k + 1) + 1 := by
    have hda := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    have hc : Module.finrank F Hperp =
        Module.finrank F H.dualAnnihilator + Module.finrank F (LinearMap.ker BMap) :=
      finrank_comap_of_le_range BMap H.dualAnnihilator hHda_le
    rw [hfin_H, hfin] at hda; rw [hker_B, hfinW] at hc; omega
  have hW_le_Hperp : W ≤ Hperp := by
    rw [← hker_B]; intro x hx; simp [Hperp, Submodule.mem_comap, LinearMap.mem_ker.mp hx]
  have hHperp_le_H : Hperp ≤ H := by
    obtain ⟨u, hu_perp, hu_notW⟩ : ∃ u ∈ Hperp, u ∉ W := by
      by_contra! hall; have := hfinW; rw [le_antisymm hW_le_Hperp hall, hfin_Hperp] at this; omega
    have hBu_ne : BMap u ≠ 0 := fun h0 ↦ hu_notW (hker_B ▸ LinearMap.mem_ker.mpr h0)
    have hH_eq_kerBu : H = LinearMap.ker (BMap u) := Submodule.eq_of_le_of_finrank_eq
      (fun h hh ↦ LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp hu_perp h hh))
      (by rw [hfin_H, finrank_ker_dual_of_ne_zero hq hBu_ne, hfin])
    have hu_in_H : u ∈ H := by
      rw [hH_eq_kerBu, LinearMap.mem_ker]
      simp [BMap, polarEval_self hq (eval_zero_of_mem_quadLag hQ) u]
    have hlt_sup : W < W ⊔ Submodule.span F {u} := lt_of_le_of_ne le_sup_left fun heq ↦
      hu_notW (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hle_sup : W ⊔ Submodule.span F {u} ≤ Hperp :=
      sup_le hW_le_Hperp ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_perp)
    have := Submodule.finrank_lt_finrank_of_lt hlt_sup; have := Submodule.finrank_mono hle_sup
    rw [← Submodule.eq_of_le_of_finrank_eq hle_sup (by omega)]
    exact sup_le hW_le_H ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_in_H)
  obtain ⟨Q', hQ', hQ'_eval⟩ := exists_quadLag_comp_artinSchreier hq hm1 hk hcard hQ w
  have hrad_Q' : radSubmodule hq hQ' = Hperp.comap T := by
    ext z; have hpol_Q' (y : K) : polarEval Q' z y = polarEval Q (T z) (T y) := by
      simp only [polarEval_def, hQ'_eval]; rw [← map_add T]; rfl
    rw [mem_radSubmodule, Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    refine ⟨?_, fun hz y ↦ ?_⟩
    · rintro hz _ ⟨y, rfl⟩; rw [polarBilinMap_apply, toBase_eq_zero_iff, ← hpol_Q']; exact hz y
    · simpa [BMap, polarBilinMap_apply, toBase_eq_zero_iff, ← hpol_Q'] using hz (T y) ⟨y, rfl⟩
  refine ⟨Q', hQ', fun z ↦ by rw [hQ'_eval z]; exact hQ_zo _, ?_⟩
  rw [hrad_Q', finrank_comap_of_le_range T Hperp hHperp_le_H, hfin_Hperp, hfin_kerT]; omega

private lemma exists_quadLag_weight {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] (hq : Fintype.card F = 2) {m i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : 2 * i ≤ m) (hfin : Module.finrank F K = m) :
    ∃ (F₀ : K[X]) (W : Submodule F K),
      Module.finrank F W = m - 2 * i ∧ F₀.natDegree ≤ 2 ^ (m - 1) + 2 ^ (m - 1 - i) ∧
      (∀ z : K, F₀.eval z = 0 ∨ F₀.eval z = 1) ∧ (∀ z : K, ∀ w ∈ W, F₀.eval (z + w) = F₀.eval z) ∧
      #(Finset.univ.filter fun z : K ↦ F₀.eval z = 1) = 2 ^ (m - 1) - 2 ^ (m - 1 - i) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have haux : ∀ d k : ℕ, 1 ≤ k → k + d = m / 2 →
      ∃ (Q : K[X]) (hQ : Q ∈ quadLagSubmodule K m k),
        (∀ z : K, Q.eval z = 0 ∨ Q.eval z = 1) ∧
        Module.finrank F (radSubmodule hq hQ) = m - 2 * k := by
    intro d; induction d with
    | zero => intro k _ hk_eq; rw [add_zero] at hk_eq; subst hk_eq
              exact exists_quadLag_div_two hq (by omega) hfin
    | succ d ih =>
      intro k hk1 hk_eq; obtain ⟨Q, hQ, hQ_zo, hQ_rad⟩ := ih (k + 1) (by omega) (by omega)
      exact exists_quadLag_step hq hk1 (by omega) hfin hQ hQ_zo hQ_rad
  obtain ⟨Q, hQ, hQ_zo, hQ_rad⟩ := haux (m / 2 - i) i hi₁ (by omega)
  let W := radSubmodule hq hQ
  let φW : W →ₗ[F] F := mkLinearMapOfAdd hq (fun w ↦ toBase (F := F) (Q.eval w.1)) fun w₁ w₂ ↦ by
    rw [Submodule.coe_add, eval_add_eq_polarEval hq Q w₁.1 w₂.1, (mem_radSubmodule ..).mp w₁.2 w₂.1,
      add_zero, toBase_add hq (hQ_zo w₁.1) (hQ_zo w₂.1)]
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let eWC : (W × C) ≃ₗ[F] K := Submodule.prodEquivOfIsCompl W C hWC
  have hfin_C : Module.finrank F C = 2 * i := by
    have hf := eWC.finrank_eq; rw [Module.finrank_prod, hQ_rad, hfin] at hf; omega
  let B := polarBilinMap (F := F) hq hQ hQ_zo
  let BC : C →ₗ[F] (C →ₗ[F] F) :=
    mkLinearMapOfAdd hq (fun c₁ ↦ (B c₁.1).comp C.subtype) fun _ _ ↦ by ext; simp
  have hBC_inj : Function.Injective BC := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun c hc ↦ by
    have hcW : c.1 ∈ W := (mem_radSubmodule ..).mpr fun y ↦ by
      obtain ⟨⟨w, c'⟩, hwc⟩ := eWC.surjective y
      have hc' : polarEval Q c.1 c'.1 = 0 := by
        simpa [BC, B] using LinearMap.congr_fun (LinearMap.mem_ker.mp hc) c'
      rw [← hwc, show eWC (w, c') = w.1 + c'.1 from rfl, polarEval_add_right_of_mem_quadLag hq hQ,
        hc', add_zero, polarEval_symm, (mem_radSubmodule ..).mp w.2 c.1]
    have hbot : c.1 ∈ W ⊓ C := ⟨hcW, c.2⟩
    rw [hWC.inf_eq_bot, Submodule.mem_bot] at hbot; rw [Submodule.mem_bot]; exact Subtype.ext hbot
  let qC (c : C) : F := toBase (F := F) (Q.eval c.1)
  have h11 := add_self_eq_zero_of_card_two (K := K) hq 1
  obtain ⟨ℓC, hℓC⟩ := exists_linear_shift_two_mul_card hq i hfin_C qC BC
    (by simp [qC, eval_zero_of_mem_quadLag hQ])
    (fun c₁ c₂ ↦ by
      dsimp [qC]; simp only [BC, B, mkLinearMapOfAdd_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, polarBilinMap_apply]
      rw [eval_add_eq_polarEval hq Q c₁.1 c₂.1, toBase_add hq
        (by rcases hQ_zo c₁.1 with h1 | h1 <;> rcases hQ_zo c₂.1 with h2 | h2 <;>
          simp [h1, h2, h11])
        (polarEval_eq_zero_or_one hq hQ_zo _ _), toBase_add hq (hQ_zo _) (hQ_zo _)])
    (fun c ↦ by simp [BC, B, polarEval_self hq (eval_zero_of_mem_quadLag hQ) c.1])
    (fun c₁ c₂ ↦ by simp [BC, B, polarEval_symm Q c₁.1 c₂.1]) hBC_inj
  let φ : K →ₗ[F] F := (φW.coprod ℓC).comp eWC.symm.toLinearMap
  obtain ⟨α, hα⟩ := exists_trLinearPoly_eq_linearMap hq hm1 hfin φ
  let F₀ := Q + trLinearPoly m α
  have hF₀_mem : F₀ ∈ quadLagSubmodule K m i :=
    Submodule.add_mem _ hQ (trLinearPoly_mem_quadLag m i α)
  have hF₀_wc (w : W) (c : C) : F₀.eval (eWC (w, c)) = algebraMap F K (qC c + ℓC c) := by
    have hφ_wc : φ (eWC (w, c)) = φW w + ℓC c := by simp [φ]
    change (Q + trLinearPoly m α).eval (eWC (w, c)) = _
    rw [eval_add, hα, hφ_wc, show eWC (w, c) = w.1 + c.1 from rfl,
      eval_add_eq_polarEval hq Q w.1 c.1, (mem_radSubmodule ..).mp w.2 c.1, add_zero, map_add,
      map_add, show φW w = toBase (F := F) (Q.eval w.1) from rfl, algebraMap_toBase (hQ_zo w.1),
      algebraMap_toBase (hQ_zo c.1)]
    linear_combination add_self_eq_zero_of_card_two hq (Q.eval w.1)
  have hF₀_zo (z : K) : F₀.eval z = 0 ∨ F₀.eval z = 1 := by
    rw [← eWC.apply_symm_apply z, show eWC.symm z = ((eWC.symm z).1, (eWC.symm z).2) from rfl,
      hF₀_wc]
    rcases eq_zero_or_eq_one_of_card_two hq (qC (eWC.symm z).2 + ℓC (eWC.symm z).2) with h | h <;>
      simp [h]
  have hF₀_shift (z : K) (w : K) (hw : w ∈ W) : F₀.eval (z + w) = F₀.eval z := by
    have hzw : z + w = eWC ((eWC.symm z).1 + ⟨w, hw⟩, (eWC.symm z).2) := by
      have hz : (eWC.symm z).1.1 + (eWC.symm z).2.1 = z := eWC.apply_symm_apply z
      change z + w = ((eWC.symm z).1.1 + w) + (eWC.symm z).2.1; linear_combination -hz
    rw [hzw, hF₀_wc]; conv_rhs => rw [← eWC.apply_symm_apply z]
    exact (hF₀_wc (eWC.symm z).1 (eWC.symm z).2).symm
  refine ⟨F₀, W, hQ_rad, natDegree_le_of_mem_quadLag hi₁ hi₂ hF₀_mem, hF₀_zo, hF₀_shift, ?_⟩
  have hbij : #(Finset.univ.filter fun z : K ↦ F₀.eval z = 1) =
      #(Finset.univ : Finset W) * #(Finset.univ.filter fun c : C ↦ qC c + ℓC c = 1) := by
    rw [← Finset.card_product, ← Finset.card_map eWC.toEquiv.toEmbedding]
    refine congrArg Finset.card (Finset.ext fun z ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Finset.mem_product]
    conv_lhs => rw [← eWC.apply_symm_apply z]
    rw [show eWC.symm z = ((eWC.symm z).1, (eWC.symm z).2) from rfl, hF₀_wc,
      ← map_one (algebraMap F K)]
    exact (RingHom.injective (algebraMap F K)).eq_iff
  rw [hbij, Finset.card_univ, Module.card_eq_pow_finrank (K := F) (V := W), hq, hQ_rad]
  have hCi : 2 * #(Finset.univ.filter fun c : C ↦ qC c + ℓC c = 1) + 2 ^ i = 2 ^ (2 * i) := hℓC
  have hp1 : 2 ^ i = 2 * 2 ^ (i - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hi₁, pow_succ']
  have hp2 : 2 ^ (2 * i) = 2 * 2 ^ (2 * i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * i), pow_succ']
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : i - 1 ≤ 2 * i - 1)
  rw [hp1, hp2] at hCi
  rw [show #(Finset.univ.filter fun c : C ↦ qC c + ℓC c = 1) = 2 ^ (2 * i - 1) - 2 ^ (i - 1) by
      omega, Nat.mul_sub, ← pow_add, ← pow_add,
    show m - 2 * i + (2 * i - 1) = m - 1 by omega, show m - 2 * i + (i - 1) = m - 1 - i by omega]

private lemma exists_kasamiLin_poly {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] (hq : Fintype.card F = 2) {m i j : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i + j + 2 ≤ m) (hj : j + 2 * i ≤ m) (hfin : Module.finrank F K = m) :
    let δ := 2 ^ (m - 1 - j) - 2 ^ (m - 1 - j - i) - 1
    ∃ P : K[X], P.natDegree ≤ (2 ^ m - 1) - δ ∧ (∀ z : K, P.eval z = 0 ∨ P.eval z = 1) ∧
      P.eval 0 = 1 ∧ #(Finset.univ.filter fun z : K ↦ P.eval z = 1) = δ + 1 := by
  classical
  intro δ
  have hcardK : Fintype.card K = 2 ^ m := by rw [Module.card_eq_pow_finrank (K := F), hq, hfin]
  obtain ⟨F₀, W, hfinW, hF₀_deg, hF₀_zo, hF₀_shift, hF₀_card⟩ :=
    exists_quadLag_weight hq hi₁ (by omega) hfin
  let bW := Module.finBasis F W
  let emb : Fin j ↪ Fin (Module.finrank F W) := Fin.castLEEmb (by omega)
  let v : Fin j → K := fun r ↦ (bW (emb r)).1
  let Uj : Submodule F K := Submodule.span F (Set.range v)
  have hUj_le_W : Uj ≤ W := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact (bW (emb r)).2)
  have hv_li : LinearIndependent F v :=
    (bW.linearIndependent.comp emb emb.injective).map' W.subtype W.ker_subtype
  have hfin_Uj : Module.finrank F Uj = j := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  obtain ⟨L, LMap, hL_deg, hLMap_apply, hker_L, hfin_M', hcard_M'⟩ :=
    exists_subspace_additivePoly hq Uj
  rw [hfin_Uj] at hL_deg; rw [hfin, hfin_Uj] at hfin_M'
  have hL_root (z : K) : L.eval z = 0 ↔ z ∈ Uj := by rw [← hLMap_apply, ← LinearMap.mem_ker, hker_L]
  have hL_add (x y : K) : L.eval (x + y) = L.eval x + L.eval y := by simp [← hLMap_apply]
  let MSub : Submodule F K := LinearMap.range LMap
  let M : Finset K := Finset.univ.filter (· ∈ MSub)
  have hcard_M : #M = 2 ^ (m - j) := by dsimp [M, MSub]; rw [hcard_M', hfin, hfin_Uj]
  have hF₀_const_L (z₁ z₂ : K) (h : L.eval z₁ = L.eval z₂) : F₀.eval z₁ = F₀.eval z₂ := by
    have hz_diff : z₁ + z₂ ∈ Uj :=
      (hL_root _).mp (by rw [hL_add, h, add_self_eq_zero_of_card_two hq])
    rw [show z₁ = z₂ + (z₁ + z₂) by linear_combination -add_self_eq_zero_of_card_two hq z₂,
      hF₀_shift z₂ (z₁ + z₂) (hUj_le_W hz_diff)]
  let fM (y : K) : K := if hy : y ∈ MSub then F₀.eval hy.choose else 0
  have hfM_L (z : K) : fM (L.eval z) = F₀.eval z := by
    dsimp only [fM]; split_ifs with hy
    · exact hF₀_const_L _ _ ((hLMap_apply _).symm.trans hy.choose_spec)
    · exact False.elim (hy ⟨z, hLMap_apply z⟩)
  let H : K[X] := Lagrange.interpolate M id fM
  have hHL_eval (z : K) : (H.comp L).eval z = F₀.eval z := by
    rw [eval_comp]; exact (Lagrange.eval_interpolate_at_node fM Function.injective_id.injOn
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hLMap_apply z⟩⟩)).trans (hfM_L z)
  have hH_deg_lt : H.natDegree < 2 ^ (m - j) := by
    rcases eq_or_ne H 0 with hH0 | hH0; · rw [hH0]; simp
    · rw [← hcard_M, Polynomial.natDegree_lt_iff_degree_lt hH0]
      exact Lagrange.degree_interpolate_lt fM Function.injective_id.injOn
  have hHL_deg_lt : (H.comp L).natDegree < 2 ^ m := by
    have hj_pos : 0 < 2 ^ j := by positivity
    calc (H.comp L).natDegree ≤ H.natDegree * L.natDegree := Polynomial.natDegree_comp_le
      _ ≤ (2 ^ (m - j) - 1) * 2 ^ j := by rw [hL_deg]; exact Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ m - 2 ^ j := by rw [Nat.sub_mul, one_mul, ← pow_add, show m - j + j = m by omega]
      _ < 2 ^ m := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : j ≤ m); omega
  have hF₀_deg_lt : F₀.natDegree < 2 ^ m := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m - 1 - i < m - 1)
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    omega
  have hHL_eq : H.comp L = F₀ := by
    by_contra hne; have hsub_ne : H.comp L - F₀ ≠ 0 := sub_ne_zero.mpr hne
    have hroots : (Finset.univ : Finset K) ⊆ (H.comp L - F₀).roots.toFinset := fun z _ ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, eval_sub,
        hHL_eval z, sub_self]
    have hle : 2 ^ m ≤ (H.comp L - F₀).natDegree :=
      (by rw [Finset.card_univ, hcardK] : 2 ^ m = #Finset.univ).trans_le
        ((Finset.card_le_card hroots).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)))
    have := (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hHL_deg_lt hF₀_deg_lt); omega
  have hH_deg : H.natDegree ≤ 2 ^ (m - 1 - j) + 2 ^ (m - 1 - j - i) := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ j)
    rw [add_mul, ← pow_add, ← pow_add, show m - 1 - j + j = m - 1 by omega,
      show m - 1 - j - i + j = m - 1 - i by omega, ← hL_deg, ← Polynomial.natDegree_comp, hHL_eq]
    exact hF₀_deg
  have hcard_Uj : Fintype.card Uj = 2 ^ j := by
    rw [Module.card_eq_pow_finrank (K := F), hq, hfin_Uj]
  have hfiber_card (y : K) (hy : y ∈ M) :
      #(Finset.univ.filter fun z : K ↦ L.eval z = y) = 2 ^ j := by
    obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp hy).2; rw [hLMap_apply] at hz₀; subst hz₀
    rw [show 2 ^ j = #(Finset.univ : Finset Uj) by rw [Finset.card_univ]; exact hcard_Uj.symm]
    refine Finset.card_bij (fun z hz ↦ ⟨z + z₀, (hL_root _).mp
        (by rw [hL_add, (Finset.mem_filter.mp hz).2, add_self_eq_zero_of_card_two hq])⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by linear_combination congrArg (· + z₀) (congrArg Subtype.val h))
      (fun u _ ↦ ⟨z₀ + u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hL_add, (hL_root u.1).mpr u.2, add_zero]⟩,
        Subtype.ext (by dsimp; linear_combination add_self_eq_zero_of_card_two hq z₀)⟩)
  have hH_M_zo (y : K) (hy : y ∈ M) : H.eval y = 0 ∨ H.eval y = 1 := by
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hy).2
    rw [← hz, hLMap_apply, ← eval_comp, hHL_eq]; exact hF₀_zo z
  have hH_ones : #(M.filter fun y ↦ H.eval y = 1) = δ + 1 := by
    have hbiU : (Finset.univ.filter fun z : K ↦ F₀.eval z = 1) =
        (M.filter fun y ↦ H.eval y = 1).biUnion
          (fun y ↦ Finset.univ.filter fun z : K ↦ L.eval z = y) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, M]
      exact ⟨fun hz1 ↦ ⟨L.eval z, ⟨⟨z, hLMap_apply z⟩, by rw [← eval_comp, hHL_eq, hz1]⟩, rfl⟩,
        fun ⟨y, ⟨_, hy1⟩, hzy⟩ ↦ by rw [← hHL_eq, eval_comp, hzy, hy1]⟩
    have hdisj : Set.PairwiseDisjoint (M.filter fun y ↦ H.eval y = 1 : Set K)
        (fun y ↦ Finset.univ.filter fun z : K ↦ L.eval z = y) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard_eq := hF₀_card
    rw [hbiU, Finset.card_biUnion hdisj,
      Finset.sum_const_nat (fun y hy ↦ hfiber_card y (Finset.mem_of_mem_filter y hy))] at hcard_eq
    have hrhs : 2 ^ (m - 1) - 2 ^ (m - 1 - i) = (δ + 1) * 2 ^ j := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m - 1 - j - i < m - 1 - j)
      have : 1 ≤ 2 ^ (m - 1 - j - i) := Nat.one_le_pow _ _ (by decide)
      rw [show δ + 1 = 2 ^ (m - 1 - j) - 2 ^ (m - 1 - j - i) by dsimp [δ]; omega,
        Nat.sub_mul, ← pow_add, ← pow_add, show m - 1 - j + j = m - 1 by omega,
        show m - 1 - j - i + j = m - 1 - i by omega]
    exact Nat.mul_right_cancel (by positivity : 0 < 2 ^ j) (hcard_eq.trans hrhs)
  obtain ⟨LM, LMMap, hLM_deg, hLMMap_apply, hker_LM, _, hcard_N'⟩ :=
    exists_subspace_additivePoly hq MSub
  rw [hfin_M'] at hLM_deg
  have hLM_root (y : K) : LM.eval y = 0 ↔ y ∈ MSub := by
    rw [← hLMMap_apply, ← LinearMap.mem_ker, hker_LM]
  let N : Finset K := Finset.univ.filter (· ∈ LinearMap.range LMMap)
  have hcard_N : #N = 2 ^ j := by dsimp [N]; rw [hcard_N', hfin, hfin_M']; congr 1; omega
  have h0_mem_N : (0 : K) ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.zero_mem _⟩
  let QN : K[X] := ∏ c ∈ N.erase 0, (1 + C c⁻¹ * X)
  let indM : K[X] := QN.comp LM
  have hQN_deg : QN.natDegree ≤ 2 ^ j - 1 := by
    calc QN.natDegree ≤ ∑ c ∈ N.erase 0, (1 + C c⁻¹ * X : K[X]).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _c ∈ N.erase 0, 1 := Finset.sum_le_sum fun _ _ ↦ (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      _ = 2 ^ j - 1 := by simp [Finset.card_erase_of_mem h0_mem_N, hcard_N]
  have hindM_deg : indM.natDegree ≤ 2 ^ m - 2 ^ (m - j) := by
    calc indM.natDegree ≤ QN.natDegree * LM.natDegree := Polynomial.natDegree_comp_le
      _ ≤ (2 ^ j - 1) * 2 ^ (m - j) := by rw [hLM_deg]; exact Nat.mul_le_mul_right _ hQN_deg
      _ = 2 ^ m - 2 ^ (m - j) := by
        rw [Nat.sub_mul, one_mul, ← pow_add, show j + (m - j) = m by omega]
  have hindM_eval (y : K) : indM.eval y = if y ∈ MSub then 1 else 0 := by
    dsimp [indM, QN]; rw [eval_comp, eval_prod]; split_ifs with hy
    · rw [(hLM_root y).mpr hy]; exact Finset.prod_eq_one fun _ _ ↦ by simp
    · have hne0 : LM.eval y ≠ 0 := fun h0 ↦ hy ((hLM_root y).mp h0)
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr
        ⟨hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hLMMap_apply y⟩⟩⟩) ?_
      simp [inv_mul_cancel₀ hne0, add_self_eq_zero_of_card_two hq (1 : K)]
  obtain ⟨s₀, hs₀⟩ :=
    Finset.card_pos.mp (by rw [hH_ones]; omega : 0 < #(M.filter fun y ↦ H.eval y = 1))
  rcases Finset.mem_filter.mp hs₀ with ⟨hs₀M, hs₀1⟩
  let P : K[X] := (H * indM).comp (X + C s₀)
  have hP_eval (z : K) : P.eval z = H.eval (z + s₀) * indM.eval (z + s₀) := by simp [P]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · have hdeg_lin : (X + C s₀ : K[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have hdeg_mul := Polynomial.natDegree_mul_le.trans (add_le_add hH_deg hindM_deg)
    have hP_le : P.natDegree ≤ (H * indM).natDegree :=
      Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hdeg_lin).trans (mul_one _).le)
    have : 2 ^ (m - j) = 2 * 2 ^ (m - 1 - j) := by
      rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ']
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m - 1 - j - i < m - 1 - j)
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m - j ≤ m)
    have : 1 ≤ 2 ^ (m - 1 - j - i) := Nat.one_le_pow _ _ (by decide)
    dsimp [δ]; omega
  · intro z; rw [hP_eval z, hindM_eval (z + s₀)]; split_ifs with hmem
    · rw [mul_one]; exact hH_M_zo _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    · simp
  · rw [hP_eval 0, zero_add, hs₀1, hindM_eval s₀,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_filter.mp hs₀M).2)), mul_one]
  · rw [← hH_ones]
    refine Finset.card_bij (fun z _ ↦ z + s₀) (fun z hz ↦ ?_)
      (fun _ _ _ _ h ↦ add_right_cancel h) (fun y hy ↦ ⟨y + s₀, ?_, ?_⟩)
    · have hp1 := (Finset.mem_filter.mp hz).2; rw [hP_eval z, hindM_eval (z + s₀)] at hp1
      split_ifs at hp1 with hmem
      · rw [mul_one] at hp1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, hp1⟩
      · rw [mul_zero] at hp1; exact False.elim (zero_ne_one hp1)
    · rcases Finset.mem_filter.mp hy with ⟨hyM, hy1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hP_eval, show (y + s₀) + s₀ = y by linear_combination add_self_eq_zero_of_card_two hq s₀,
        hy1, hindM_eval y,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_filter.mp hyM).2)), mul_one]
    · linear_combination add_self_eq_zero_of_card_two hq s₀

/-- **Lemma 2 (`\label{kl}`, Kasami & Lin 1972)**:
Let $m, i, j \in \mathbb{N}$ satisfy $1 \le i$, $i + j + 2 \le m$ ($1 \le i \le m - j - 2$), and
$j + 2i \le m$ ($0 \le j \le m - 2i$), and let
$\delta = 2^{m - 1 - j} - 2^{m - 1 - j - i} - 1$. Then for any binary field $F$ ($|F| = 2$) and
any primitive $(2^m - 1)$-st root of unity $\beta \in E$,
$$d(\mathcal{C}_{(2, m, \delta)}) = \delta.$$ -/
theorem hammingMinDist_bchCode_kasamiLin {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F = 2) {m i j : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i + j + 2 ≤ m) (hj : j + 2 * i ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    (bchCode F m β (2 ^ (m - 1 - j) - 2 ^ (m - 1 - j - i) - 1) :
      Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist =
      2 ^ (m - 1 - j) - 2 ^ (m - 1 - j - i) - 1 := by
  set n := Fintype.card F ^ m - 1; set δ := 2 ^ (m - 1 - j) - 2 ^ (m - 1 - j - i) - 1
  have hm1 : 1 ≤ m := by omega
  have hpow_ge : 2 ≤ 2 ^ (m - 1 - j - i) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow_le : 2 * 2 ^ (m - 1 - j - i) ≤ 2 ^ (m - 1 - j) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_m : 2 ^ (m - 1 - j) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  have hδ₁ : 1 ≤ δ := by dsimp [δ]; omega
  have hδ₂ : δ ≤ n := by dsimp [n, δ]; rw [hq]; omega
  have hn_pos : 0 < n := by dsimp [n]; rw [hq]; omega
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (le_hammingMinDist_bchCode hm1 hβ hδ₁ hδ₂)
  let K := IntermediateField.adjoin F ({β} : Set E)
  have hint : IsIntegral F β := by simpa using isIntegral_pow_of_isPrimitiveRoot (F := F) hβ 1
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hint
  have hfinK : Module.finrank F K = m := by
    rw [IntermediateField.adjoin.finrank hint,
      natDegree_minpoly_of_isPrimitiveRoot_pow_sub_one hm1 hβ]
  classical
  let _ : Fintype K := Module.fintypeOfFintype (Module.finBasis F K)
  have hcardK : Fintype.card K = 2 ^ m := by rw [Module.card_eq_pow_finrank (K := F), hq, hfinK]
  obtain ⟨P, hP_deg', hP_zo, hP_zero, hP_card⟩ := exists_kasamiLin_poly hq hi₁ hi₂ hj hfinK
  have hP_deg : P.natDegree ≤ n - δ := by dsimp [n]; rwa [hq]
  let βK : K := ⟨β, IntermediateField.mem_adjoin_simple_self F β⟩
  have hβK : IsPrimitiveRoot βK n :=
    ⟨by ext; exact hβ.pow_eq_one, fun l hl ↦ hβ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  let c : Fin n → F := fun r ↦ toBase (P.eval (βK ^ (r : ℕ)))
  have hc_map (r : Fin n) : algebraMap F K (c r) = P.eval (βK ^ (r : ℕ)) :=
    algebraMap_toBase (hP_zo _)
  have hc_mem : c ∈ bchCode F m β δ := by
    rw [bchCode_def, TauCeti.mem_cyclicCodeOfGenPoly]
    have haeval_zero (a : ℕ) (ha : a ∈ Finset.Ico 1 δ) :
        Polynomial.aeval (β ^ a) (TauCeti.codewordToPoly c) = 0 := by
      rcases Finset.mem_Ico.mp ha with ⟨ha1, haδ⟩
      rw [show Polynomial.aeval (β ^ a) (TauCeti.codewordToPoly c) =
          (IntermediateField.val K) (Polynomial.aeval (βK ^ a) (TauCeti.codewordToPoly c)) by
        rw [show β ^ a = (IntermediateField.val K) (βK ^ a) by rw [map_pow]; rfl,
          Polynomial.aeval_algHom_apply], map_eq_zero,
        Polynomial.aeval_eq_sum_range' (TauCeti.natDegree_codewordToPoly_lt c)]
      have hsum : (∑ r ∈ Finset.range n, (TauCeti.codewordToPoly c).coeff r • (βK ^ a) ^ r) =
          ∑ b ∈ Finset.range (n - δ + 1), P.coeff b * ∑ r ∈ Finset.range n, βK ^ (r * (a + b)) := by
        rw [Finset.sum_congr rfl fun r hr ↦ show (TauCeti.codewordToPoly c).coeff r • (βK ^ a) ^ r =
            ∑ b ∈ Finset.range (n - δ + 1), P.coeff b * βK ^ (r * (a + b)) by
          let rFin : Fin n := ⟨r, Finset.mem_range.mp hr⟩
          rw [Algebra.smul_def, show (TauCeti.codewordToPoly c).coeff r = c rFin from
            TauCeti.coeff_codewordToPoly c rFin, hc_map rFin,
            Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, mul_comm a r, ← mul_add, add_comm b a],
          Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hsum]; refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hb_le : b ≤ n - δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hchr := sum_pow_eq_ite_of_isPrimitiveRoot hβK (by omega : n - (a + b) < n) hn_pos
      rw [show n - (n - (a + b)) + 0 = a + b by omega,
        ite_eq_right_iff.mpr (fun h ↦ False.elim ((by omega : n - (a + b) ≠ 0) h))] at hchr
      rw [hchr, mul_zero]
    let g := bchGenPoly F β δ; let p := TauCeti.codewordToPoly c; let d := EuclideanDomain.gcd g p
    have hg_dvd : g ∣ X ^ n - 1 := bchGenPoly_dvd_X_pow_sub_one hβ δ
    have hd_g : d ∣ g := EuclideanDomain.gcd_dvd_left g p
    have hg_d : g ∣ d := by
      rw [dvd_iff_definingSet_subset hβ hg_dvd]; intro s hs
      rcases mem_definingSet.mp hs with ⟨hs_lt, hs_g⟩
      rw [definingSet_bchGenPoly hm1 hβ hδ₂, Finset.mem_biUnion] at hs
      rcases hs with ⟨a, haIco, hsa⟩
      have ha_lt : a < n := lt_of_lt_of_le (Finset.mem_Ico.mp haIco).2 hδ₂
      obtain ⟨u, hu⟩ := minpoly.dvd F (β ^ a) (haeval_zero a haIco)
      have hs_min : Polynomial.aeval (β ^ s) (minpoly F (β ^ a)) = 0 :=
        (aeval_minpoly_pow_eq_zero_iff_mem_cyclotomicCosetNat hm1 hβ hs_lt ha_lt).mpr hsa
      have hs_p : Polynomial.aeval (β ^ s) p = 0 := by dsimp [p]; rw [hu, map_mul, hs_min, zero_mul]
      refine mem_definingSet.mpr ⟨hs_lt, ?_⟩
      dsimp [d]; rw [EuclideanDomain.gcd_eq_gcd_ab g p, map_add, map_mul, map_mul, hs_g, hs_p,
        zero_mul, zero_mul, add_zero]
    exact dvd_trans hg_d (EuclideanDomain.gcd_dvd_right g p)
  have hc_norm : hammingNorm c = δ := by
    let g : Fin n → K := fun r ↦ βK ^ (r : ℕ)
    have hg_inj : Function.Injective g := fun r₁ r₂ h ↦ Fin.ext (hβK.pow_inj r₁.2 r₂.2 h)
    have h0_notMem : (0 : K) ∉ Finset.univ.image g := by
      rw [Finset.mem_image]; rintro ⟨r, _, hr0⟩
      exact pow_ne_zero (r : ℕ) (hβK.ne_zero (NeZero.ne n)) hr0
    have huniv_eq : insert (0 : K) (Finset.univ.image g) = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_univ, hcardK, Finset.card_insert_of_notMem h0_notMem,
        Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      have : n = 2 ^ m - 1 := by dsimp [n]; rw [hq]
      omega
    have hfilt_card := hP_card
    rw [← huniv_eq, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hP_zero)),
      Finset.card_insert_of_notMem (fun h ↦ h0_notMem (Finset.mem_of_mem_filter 0 h)),
      Finset.filter_image, Finset.card_image_of_injective _ hg_inj] at hfilt_card
    have hnorm_eq : hammingNorm c = #(Finset.univ.filter fun r : Fin n ↦ P.eval (g r) = 1) := by
      rw [hammingNorm]; refine congrArg Finset.card (Finset.filter_congr fun r _ ↦ ?_)
      rcases hP_zo (βK ^ (r : ℕ)) with h | h <;> simp [c, g, h]
    omega
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hc_norm; omega
  exact (Set.hammingMinDist_le_hammingNorm (bchCode F m β δ).zero_mem hc_mem hc0).trans_eq hc_norm

end Papers.arxiv_2607_28741
