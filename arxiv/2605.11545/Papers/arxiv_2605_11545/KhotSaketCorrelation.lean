module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11545.PushforwardWeight
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplier Codimension Bound and Khot–Saket Correlation Bound (Lemma 3.6)

This module proves the Dinur–Guruswami multiplier codimension lower bound
`codim_rmMultiplierSubspace_ge` and the Khot–Saket correlation bound `ks_correlation_bound`
(Lemma 3.6 of `arXiv:2605.11545`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_11545.rmMultiplierSubspace`: the multiplier subspace
  $W'(f) = \{h \in \mathrm{RM}(k, m) : f \cdot h \in \mathrm{RM}(3k, m)^\perp\}$.
* `Papers.arxiv_2605_11545.charSign`: the Boolean character
  $\chi_\beta(f) = (-1)^{\sum_{a \in \beta} f(a)} \in \{-1, 1\}$.

## Main results

* `Papers.arxiv_2605_11545.codim_rmMultiplierSubspace_ge`: if $k \ge 2$ and
  $\mathrm{dist}(f, \mathrm{RM}(4k, m)^\perp) \ge 2^{4k - 3}$, then
  $\mathrm{codim}_{\mathrm{RM}(k, m)}(W'(f)) \ge 2^{k - 2}$.
* `Papers.arxiv_2605_11545.ks_correlation_bound`: Lemma 3.6.
-/

public section

namespace Papers.arxiv_2605_11545

open Finset Submodule
open scoped BigOperators

/-! ### 1. Multiplier codimension bound (Dinur–Guruswami Theorem 20) -/

/-- The multiplier subspace $W'(f) = \{h \in \mathrm{RM}(k, m) : f \cdot h \in
\mathrm{RM}(3k, m)^\perp\}$. -/
def rmMultiplierSubspace (m k : ℕ) (f : (Fin m → ZMod 2) → ZMod 2) :
    Submodule (ZMod 2) (rmCode m k) where
  carrier := {h | f * h.1 ∈ rmDual m (3 * k)}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change f * (a.1 + b.1) ∈ rmDual m (3 * k)
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
  smul_mem' := fun c {a} ha => by
    change f * (c • a.1) ∈ rmDual m (3 * k)
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ ha

theorem mem_rmMultiplierSubspace {m k : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} {h : rmCode m k} :
    h ∈ rmMultiplierSubspace m k f ↔ f * h.1 ∈ rmDual m (3 * k) :=
  Iff.rfl

private theorem two_pow_le_choose_two_mul (k : ℕ) : 2 ^ k ≤ Nat.choose (2 * k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * Nat.choose (2 * k) k ≤ Nat.choose (2 * (k + 1)) (k + 1) := by
      have hle : Nat.choose (2 * k) k ≤ Nat.choose (2 * k + 1) k :=
        Nat.choose_le_choose k (Nat.le_succ _)
      have hstep2 : Nat.choose (2 * (k + 1)) (k + 1) =
          Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        exact Nat.choose_succ_succ (2 * k + 1) k
      have hsym2 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have := Nat.choose_symm (n := 2 * k + 1) (k := k + 1) (by omega)
        simpa [show 2 * k + 1 - (k + 1) = k by omega] using this.symm
      rw [hstep2, hsym2]
      omega
    rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 2 ih).trans hstep

/-- **Core multiplier codimension lower bound (Dinur–Guruswami Theorem 20)**:
if $k \ge 2$ and $\mathrm{dist}(f, \mathrm{RM}(4k, m)^\perp) \ge 2^{4k - 3}$, then
$\mathrm{codim}_{\mathrm{RM}(k, m)}(W'(f)) \ge 2^{k - 2}$. -/
theorem codim_rmMultiplierSubspace_ge {m k : ℕ} (hk : 2 ≤ k)
    {f : (Fin m → ZMod 2) → ZMod 2}
    (hdist : ∀ p ∈ rmDual m (4 * k), 2 ^ (4 * k - 3) ≤ hammingWeight (f + p)) :
    2 ^ (k - 2) ≤
      Module.finrank (ZMod 2) (rmCode m k) -
      Module.finrank (ZMod 2) (rmMultiplierSubspace m k f) := by
  classical
  let B := 2 ^ (k - 2)
  let W := rmMultiplierSubspace m k f
  by_cases hcase : ∃ π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (3 * k) → ZMod 2),
      B ≤ hammingWeight (pushforwardFun π f)
  · obtain ⟨π, hπB⟩ := hcase
    let imπ := LinearMap.range π
    let m' := Module.finrank (ZMod 2) imπ
    have hm'le : m' ≤ 3 * k := by
      have := Submodule.finrank_le imπ
      simpa [m'] using this
    let eIm : imπ ≃ₗ[ZMod 2] (Fin m' → ZMod 2) :=
      LinearEquiv.ofFinrankEq imπ (Fin m' → ZMod 2) (by simp [m'])
    let π' : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2) :=
      eIm.toLinearMap.comp (LinearMap.rangeRestrict π)
    have hπ'_surj : Function.Surjective π' :=
      eIm.surjective.comp fun ⟨y, hy⟩ => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
    have hπ'_wt : hammingWeight (pushforwardFun π' f) = hammingWeight (pushforwardFun π f) := by
      let emb : (Fin m' → ZMod 2) →ₗ[ZMod 2] (Fin (3 * k) → ZMod 2) :=
        imπ.subtype.comp eIm.symm.toLinearMap
      have hemb_inj : Function.Injective emb :=
        (Submodule.subtype_injective imπ).comp eIm.symm.injective
      have hcomp : emb.comp π' = π := by
        ext x; simp [emb, π']
      rw [← hcomp, pushforwardFun_comp, hammingWeight_eq_card_filter, hammingWeight_eq_card_filter]
      refine Finset.card_bij (fun y _ => emb y) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfib : Finset.univ.filter (fun z => emb z = emb y) = {y} := by
          ext z; simp [hemb_inj.eq_iff]
        simp only [pushforwardFun_apply, hfib, Finset.sum_singleton]
        exact (Finset.mem_filter.1 hy).2
      · intro y₁ _ y₂ _ h; exact hemb_inj h
      · intro z hz
        have hne := (Finset.mem_filter.1 hz).2
        simp only [pushforwardFun_apply] at hne
        obtain ⟨y, hy, hy1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy1⟩, (Finset.mem_filter.1 hy).2⟩
    have hsupp_ge : B ≤ (Finset.univ.filter fun y => pushforwardFun π' f y ≠ 0).card := by
      rw [← hammingWeight_eq_card_filter, hπ'_wt]; exact hπB
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsupp_ge
    have hTlt : T.card < 2 ^ k := by
      rw [hTcard]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hiso : ∀ a : T, ∃ q ∈ rmCode m' k, q a.1 = 1 ∧ ∀ b ∈ T, b ≠ a.1 → q b = 0 :=
      fun a => exists_point_isolator hTlt a.2
    let qa : T → rmCode m k := fun a =>
      ⟨pullbackFun π' (hiso a).choose, pullbackFun_mem_rmCode π' (hiso a).choose_spec.1⟩
    let V : Submodule (ZMod 2) (rmCode m k) := Submodule.span (ZMod 2) (Set.range qa)
    have hqa_eval : ∀ (c : T → ZMod 2) (a : T),
        (∑ b : T, c b • (hiso b).choose) a.1 = c a := by
      intro c a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [(hiso a).choose_spec.2.1, mul_one]
      · intro b _ hba
        have hne : a.1 ≠ b.1 := fun h => hba (Subtype.ext h.symm)
        rw [(hiso b).choose_spec.2.2 a.1 a.2 hne, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
    have hli : LinearIndependent (ZMod 2) qa := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have h0 : (∑ b : T, c b • (hiso b).choose) a.1 = 0 := by
        obtain ⟨x, hx⟩ := hπ'_surj a.1
        have hval := congrFun (congrArg Subtype.val hc) x
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, qa, pullbackFun_apply,
          hx] at hval
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval
      rwa [hqa_eval c a] at h0
    have hdisj : V ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro h ⟨hV, hW⟩
      rw [Submodule.mem_bot]
      change h ∈ Submodule.span (ZMod 2) (Set.range qa) at hV
      rw [Submodule.mem_span_range_iff_exists_fun] at hV
      obtain ⟨c, hc⟩ := hV
      suffices hc0 : c = 0 by rw [← hc, hc0]; simp
      funext a
      have hdual_pf : pushforwardFun π' f * (∑ b : T, c b • (hiso b).choose) ∈
          rmDual m' (3 * k) := by
        rw [mem_rmDual]
        intro g hg
        have hmul_eq : dotProdFun (pushforwardFun π' f * (∑ b : T, c b • (hiso b).choose)) g =
            dotProdFun (f * h.1) (pullbackFun π' g) := by
          have h1 : dotProdFun (pushforwardFun π' f * (∑ b : T, c b • (hiso b).choose)) g =
              dotProdFun (pushforwardFun π' f) ((∑ b : T, c b • (hiso b).choose) * g) :=
            Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
          rw [h1, dotProdFun_pushforward]
          have h2 : pullbackFun π' ((∑ b : T, c b • (hiso b).choose) * g) =
              h.1 * pullbackFun π' g := by
            funext x
            have hx := congrFun (congrArg Subtype.val hc) x
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, qa, pullbackFun_apply] at hx
            simp only [pullbackFun_apply, Pi.mul_apply, ← hx, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
          rw [h2]
          exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
        rw [hmul_eq]
        exact mem_rmDual.1 (mem_rmMultiplierSubspace.1 hW) (pullbackFun π' g)
          (pullbackFun_mem_rmCode π' hg)
      rw [rmDual_eq_bot hm'le, Submodule.mem_bot] at hdual_pf
      have ha0 := congrFun hdual_pf a.1
      simp only [Pi.mul_apply, Pi.zero_apply, hqa_eval c a] at ha0
      have hpf_ne : pushforwardFun π' f a.1 ≠ 0 := (Finset.mem_filter.1 (hTsub a.2)).2
      exact (mul_eq_zero.1 ha0).resolve_left hpf_ne
    have hdimV : Module.finrank (ZMod 2) V = B := by
      rw [finrank_span_eq_card hli, Fintype.card_coe, hTcard]
    have hsum_le : Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) W ≤
        Module.finrank (ZMod 2) (rmCode m k) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
      rw [hdisj, finrank_bot, add_zero] at h1
      rw [← h1]
      exact Submodule.finrank_le _
    dsimp only [B, W] at hdimV hsum_le
    omega
  · push Not at hcase
    have hB2 : 4 * B ^ 2 < 2 ^ (3 * k) := by
      have h1 : 4 * B ^ 2 = 2 ^ (2 * k - 2) := by
        dsimp [B]
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
        congr 1; omega
      rw [h1]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hB1 : 2 * B < 2 ^ (3 * k + 1) := by
      have h1 : 2 * B = 2 ^ (k - 1) := by
        dsimp [B]
        rw [← pow_succ']
        congr 1; omega
      rw [h1]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    obtain ⟨q, hq_dual, hfq_lt⟩ := exists_rmDual_dist_lt_of_pushforward_lt hB2 hB1 f hcase
    let E : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x => (f + q) x ≠ 0
    have hEcard : E.card < B := hfq_lt
    have hf_eq : f = finsetInd E + q := by
      have h1 : finsetInd E = f + q := finsetInd_support _
      rw [h1, add_assoc, hammingWeight_add_self, add_zero]
    have hq_not_4k : q ∉ rmDual m (4 * k) := by
      intro hq4k
      have hge := hdist q hq4k
      have hlt : B ≤ 2 ^ (4 * k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hex_U : ∃ U : Finset (Fin m), U.card ≤ 4 * k ∧ dotProdFun q (rmMonom m U) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hq_not_4k
      rw [mem_rmDual]
      intro g hg
      have hrepr := (rmMonomBasis m).sum_repr g
      rw [← hrepr]
      have hlin : ∀ (s : Finset (Finset (Fin m))) (c : Finset (Fin m) → ZMod 2),
          dotProdFun q (∑ S ∈ s, c S • rmMonomBasis m S) =
          ∑ S ∈ s, c S * dotProdFun q (rmMonom m S) := by
        intro s c
        induction s using Finset.induction with
        | empty => simp [dotProdFun_eq_sum]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, dotProdFun_add_right, dotProdFun_smul_right,
            rmMonomBasis_apply, Finset.sum_insert ha, ih]
      rw [hlin]
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hc : (rmMonomBasis m).repr g S = 0
      · simp [hc]
      · have hSle : S.card ≤ 4 * k := (mem_rmCode_iff.1 hg) S hc
        rw [hno S hSle, mul_zero]
    let badU : Finset (Finset (Fin m)) :=
      Finset.univ.filter fun U => U.card ≤ 4 * k ∧ dotProdFun q (rmMonom m U) ≠ 0
    have hbad_ne : badU.Nonempty := by
      obtain ⟨U, hU1, hU2⟩ := hex_U
      exact ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, hU1, hU2⟩⟩
    obtain ⟨U, hUmem, hUmin⟩ := Finset.exists_min_image badU Finset.card hbad_ne
    obtain ⟨hUle, hUdot⟩ := (Finset.mem_filter.1 hUmem).2
    have hUgt : 3 * k < U.card := by
      by_contra hle
      exact hUdot (mem_rmDual.1 hq_dual (rmMonom m U) (rmMonom_mem_rmCode (by omega)))
    let Acal : Finset (Finset (Fin m)) := U.powersetCard k
    let ma : Acal → rmCode m k := fun A =>
      ⟨rmMonom m A.1, rmMonom_mem_rmCode (Finset.mem_powersetCard.1 A.2).2.le⟩
    let VU : Submodule (ZMod 2) (rmCode m k) := Submodule.span (ZMod 2) (Set.range ma)
    have hma_li : LinearIndependent (ZMod 2) ma := by
      have hli0 := (linearIndependent_rmMonom m).comp (fun A : Acal => A.1) Subtype.val_injective
      rw [Fintype.linearIndependent_iff] at hli0 ⊢
      intro c hc
      exact hli0 c (by simpa [ma] using congrArg Subtype.val hc)
    have hVU_dim : Module.finrank (ZMod 2) VU = Nat.choose U.card k := by
      rw [finrank_span_eq_card hma_li, Fintype.card_coe, Finset.card_powersetCard]
    let evE : VU →ₗ[ZMod 2] (E → ZMod 2) :=
      { toFun := fun h a => h.1.1 a.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let VUE : Submodule (ZMod 2) (rmCode m k) := (LinearMap.ker evE).map VU.subtype
    have hVUE_dim : Module.finrank (ZMod 2) VU - E.card ≤ Module.finrank (ZMod 2) VUE := by
      have hinj : Function.Injective VU.subtype := Submodule.subtype_injective VU
      have hmap_eq : Module.finrank (ZMod 2) VUE = Module.finrank (ZMod 2) (LinearMap.ker evE) :=
        (Submodule.equivMapOfInjective VU.subtype hinj (LinearMap.ker evE)).finrank_eq.symm
      rw [hmap_eq]
      have hrn := LinearMap.finrank_range_add_finrank_ker evE
      have hrg : Module.finrank (ZMod 2) (LinearMap.range evE) ≤ E.card := by
        have := Submodule.finrank_le (LinearMap.range evE)
        simpa using this
      omega
    have hdisj : VUE ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro h ⟨hVUE, hW⟩
      rw [Submodule.mem_bot]
      rcases hVUE with ⟨⟨h', h'VU⟩, h'ker, rfl⟩
      have h'E : ∀ a ∈ E, h'.1 a = 0 := fun a ha =>
        congrFun (LinearMap.mem_ker.1 h'ker) ⟨a, ha⟩
      have hfh : f * h'.1 = q * h'.1 := by
        funext x
        rw [hf_eq, Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_mul]
        by_cases hxE : x ∈ E
        · rw [h'E x hxE, mul_zero, zero_add]
        · simp [finsetInd_apply, hxE]
      have hqh_dual : q * h'.1 ∈ rmDual m (3 * k) := by
        rw [← hfh]; exact mem_rmMultiplierSubspace.1 hW
      change h' ∈ Submodule.span (ZMod 2) (Set.range ma) at h'VU
      rw [Submodule.mem_span_range_iff_exists_fun] at h'VU
      obtain ⟨c, hc⟩ := h'VU
      change h' = 0
      suffices hc0 : c = 0 by rw [← hc, hc0]; simp
      funext A₀
      by_contra hcA0
      let B₀ : Finset (Fin m) := U \ A₀.1
      have hA0_sub : A₀.1 ⊆ U := (Finset.mem_powersetCard.1 A₀.2).1
      have hA0_card : A₀.1.card = k := (Finset.mem_powersetCard.1 A₀.2).2
      have hB0_card : B₀.card ≤ 3 * k := by
        rw [Finset.card_sdiff_of_subset hA0_sub, hA0_card]; omega
      have hzero := mem_rmDual.1 hqh_dual (rmMonom m B₀) (rmMonom_mem_rmCode hB0_card)
      have hexp : dotProdFun (q * h'.1) (rmMonom m B₀) =
          ∑ A : Acal, c A * dotProdFun q (rmMonom m (A.1 ∪ B₀)) := by
        have h1 : h'.1 = ∑ A : Acal, c A • rmMonom m A.1 := by
          simpa [ma] using (congrArg Subtype.val hc).symm
        rw [h1, dotProdFun_eq_sum]
        simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [dotProdFun_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hm := congrFun (rmMonom_mul m A.1 B₀) x
        simp only [Pi.mul_apply] at hm
        rw [← hm]; ring
      rw [hexp, Finset.sum_eq_single A₀] at hzero
      · rw [Finset.union_sdiff_of_subset hA0_sub] at hzero
        exact mul_ne_zero hcA0 hUdot hzero
      · intro A _ hAA0
        have hA_sub : A.1 ⊆ U := (Finset.mem_powersetCard.1 A.2).1
        have hA_card : A.1.card = k := (Finset.mem_powersetCard.1 A.2).2
        have hlt_U : (A.1 ∪ B₀).card < U.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.union_subset hA_sub Finset.sdiff_subset, fun hEq => hAA0 (Subtype.ext ?_)⟩)
          have hsub : A₀.1 ⊆ A.1 := by
            intro x hx
            have hxU : x ∈ U := hA0_sub hx
            rw [← hEq, Finset.mem_union, Finset.mem_sdiff] at hxU
            rcases hxU with hxA | ⟨_, hnx⟩
            · exact hxA
            · exact False.elim (hnx hx)
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hdot0 : dotProdFun q (rmMonom m (A.1 ∪ B₀)) = 0 := by
          by_contra hne0
          have hmem : A.1 ∪ B₀ ∈ badU :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt_U.le.trans hUle, hne0⟩
          have hle := hUmin (A.1 ∪ B₀) hmem
          omega
        simp [hdot0]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ A₀))
    have hchoose_ge : 2 * B ≤ Nat.choose U.card k := by
      have h1 : 2 ^ k ≤ Nat.choose (2 * k) k := two_pow_le_choose_two_mul k
      have h2 : Nat.choose (2 * k) k ≤ Nat.choose U.card k := Nat.choose_le_choose k (by omega)
      have h3 : 2 * B ≤ 2 ^ k := by
        dsimp [B]
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact h3.trans (h1.trans h2)
    have hsum_le : Module.finrank (ZMod 2) VUE + Module.finrank (ZMod 2) W ≤
        Module.finrank (ZMod 2) (rmCode m k) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq VUE W
      rw [hdisj, finrank_bot, add_zero] at h1
      rw [← h1]
      exact Submodule.finrank_le _
    dsimp only [B, W] at hEcard hchoose_ge hsum_le
    omega

/-! ### 2. Characters and the Khot–Saket correlation bound (Lemma 3.6) -/

/-- The Boolean character $\chi_\beta(f) = (-1)^{\sum_{a \in \beta} f(a)} \in \{-1, 1\}$. -/
@[expose] def charSign {m : ℕ} (β : Finset (Fin m → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) : ℝ :=
  if (∑ a ∈ β, f a) = 0 then 1 else -1

theorem charSign_apply {m : ℕ} (β : Finset (Fin m → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) :
    charSign β f = if (∑ a ∈ β, f a) = 0 then 1 else -1 :=
  rfl

theorem charSign_eq_neg_one_pow {m : ℕ} (β : Finset (Fin m → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) :
    charSign β f = (-1 : ℝ) ^ (∑ a ∈ β, f a).val := by
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hval (∑ a ∈ β, f a) with h0 | h1
  · simp [charSign, h0]
  · simp [charSign, h1, ZMod.val_one]

private theorem zmod2_char_mul (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
    (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) := by
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hval a with rfl | rfl <;> rcases hval b with rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · simp [h11]

theorem charSign_add {m : ℕ} (β : Finset (Fin m → ZMod 2))
    (f g : (Fin m → ZMod 2) → ZMod 2) :
    charSign β (f + g) = charSign β f * charSign β g := by
  have hsum : ∑ a ∈ β, (f + g) a = (∑ a ∈ β, f a) + (∑ a ∈ β, g a) := by
    simp [Finset.sum_add_distrib]
  simp only [charSign, hsum]
  exact zmod2_char_mul _ _

theorem abs_charSign {m : ℕ} (β : Finset (Fin m → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) :
    |charSign β f| = 1 := by
  simp only [charSign]
  split_ifs <;> norm_num

theorem charSign_mul_charSign_eq_symmDiff {m : ℕ} (β₁ β₂ : Finset (Fin m → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) :
    charSign β₁ f * charSign β₂ f = charSign (symmDiff β₁ β₂) f := by
  have hsum : (∑ a ∈ β₁, f a) + (∑ a ∈ β₂, f a) = ∑ a ∈ symmDiff β₁ β₂, f a := by
    classical
    have hu1 : β₁ = (β₁ \ β₂) ∪ (β₁ ∩ β₂) := (Finset.sdiff_union_inter β₁ β₂).symm
    have hu2 : β₂ = (β₂ \ β₁) ∪ (β₁ ∩ β₂) := by
      rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter β₂ β₁).symm
    have hs1 : ∑ a ∈ β₁, f a = (∑ a ∈ β₁ \ β₂, f a) + (∑ a ∈ β₁ ∩ β₂, f a) := by
      conv_lhs => rw [hu1]
      exact Finset.sum_union (Finset.disjoint_sdiff_inter β₁ β₂)
    have hs2 : ∑ a ∈ β₂, f a = (∑ a ∈ β₂ \ β₁, f a) + (∑ a ∈ β₁ ∩ β₂, f a) := by
      conv_lhs => rw [hu2]
      exact Finset.sum_union (Finset.inter_comm β₁ β₂ ▸ Finset.disjoint_sdiff_inter β₂ β₁)
    have hdisj_sd : Disjoint (β₁ \ β₂) (β₂ \ β₁) :=
      Finset.disjoint_left.2 fun _ h1 h2 =>
        (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
    have hsd : ∑ a ∈ symmDiff β₁ β₂, f a = (∑ a ∈ β₁ \ β₂, f a) + (∑ a ∈ β₂ \ β₁, f a) := by
      rw [Finset.symmDiff_def]
      exact Finset.sum_union hdisj_sd
    rw [hs1, hs2, hsd]
    have h2 : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
    exact h2 _ _ _
  simp only [charSign, ← hsum]
  exact (zmod2_char_mul _ _).symm

/-- Character orthogonality on a finite $\mathbb{F}_2$-vector space: the sum of
$(-1)^{\varphi(g)}$ over all $g \in V$ equals $|V|$ if $\varphi = 0$ and $0$ otherwise. -/
private theorem sum_char_linearMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (φ : V →ₗ[ZMod 2] ZMod 2) [Decidable (φ = 0)] :
    (∑ g : V, if φ g = 0 then (1 : ℝ) else -1) =
      if φ = 0 then (Fintype.card V : ℝ) else 0 := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  · rw [ite_eq_right hφ]
    have hex : ∃ g₀ : V, φ g₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
    obtain ⟨g₀, hg₀⟩ := hex
    have hg1 : φ g₀ = 1 := by
      have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact (hval (φ g₀)).resolve_left hg₀
    have hflip : (∑ g : V, if φ g = 0 then (1 : ℝ) else -1) =
        -(∑ g : V, if φ g = 0 then (1 : ℝ) else -1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun g _ => g + g₀) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => add_right_cancel h)
        (fun y _ => ⟨y + g₀, Finset.mem_univ _, by
          have h2 : g₀ + g₀ = 0 := by
            calc g₀ + g₀ = (1 : ZMod 2) • g₀ + (1 : ZMod 2) • g₀ := by simp
              _ = ((1 : ZMod 2) + 1) • g₀ := (add_smul 1 1 g₀).symm
              _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
          rw [add_assoc, h2, add_zero]⟩)
        (fun g _ => ?_)
      rw [map_add, hg1, zmod2_char_mul]
      norm_num
    linarith

/-- **Lemma 3.6 (Khot–Saket correlation bound, unconditional proof)**:
Let $d \ge 8$ be a positive multiple of $4$, let $\sigma$ be a linear functional on
$\mathrm{RM}(d, n + 1)$, and let $\beta_\sigma \subseteq \mathbb{F}_2^{n + 1}$ be a
minimum-cardinality representing subset with $|\beta_\sigma| \ge 2^{d - 3}$. Then for arbitrary
$\gamma, \alpha \subseteq \mathbb{F}_2^{n + 1}$,
$$\left|\mathbb{E}_{g \in \mathrm{RM}(3d/4, n + 1),\; h \in \mathrm{RM}_0(d/4, n + 1)}
  \bigl[\chi_{\beta_\sigma}(gh)\chi_\gamma(g)\chi_\alpha(h)\bigr]\right|
  \le 2^{-2^{d/4 - 2} + 1}.$$ -/
theorem ks_correlation_bound {n d : ℕ} (hd8 : 8 ≤ d) (hd4 : 4 ∣ d)
    [Fintype (rmCode (n + 1) (3 * d / 4))] [Fintype (rmCodeZeroConst (n + 1) (d / 4))]
    (σ : rmCode (n + 1) d →ₗ[ZMod 2] ZMod 2)
    {βσ : Finset (Fin (n + 1) → ZMod 2)} (hmin : IsMinRepr σ βσ)
    (hcard : 2 ^ (d - 3) ≤ βσ.card)
    (γ α : Finset (Fin (n + 1) → ZMod 2)) :
    |(∑ g : rmCode (n + 1) (3 * d / 4), ∑ h : rmCodeZeroConst (n + 1) (d / 4),
        charSign βσ (g.1 * h.1) * charSign γ g.1 * charSign α h.1) /
      ((Fintype.card (rmCode (n + 1) (3 * d / 4)) : ℝ) *
        (Fintype.card (rmCodeZeroConst (n + 1) (d / 4)) : ℝ))| ≤
      (2 : ℝ) ^ (-(2 ^ (d / 4 - 2) : ℤ) + 1) := by
  classical
  obtain ⟨k, rfl⟩ := hd4
  have hk : 2 ≤ k := by omega
  have h3d : 3 * (4 * k) / 4 = 3 * k := by omega
  have hd1 : 4 * k / 4 = k := by omega
  -- Rewrite only the exponent on the RHS and convert the Fintype sums cleanly.
  suffices hgoal :
      |(∑ g : rmCode (n + 1) (3 * k), ∑ h : rmCodeZeroConst (n + 1) k,
          charSign βσ (g.1 * h.1) * charSign γ g.1 * charSign α h.1) /
        ((Fintype.card (rmCode (n + 1) (3 * k)) : ℝ) *
          (Fintype.card (rmCodeZeroConst (n + 1) k) : ℝ))| ≤
        (2 : ℝ) ^ (-(2 ^ (k - 2) : ℤ) + 1) by
    have hrhs : (2 : ℝ) ^ (-(2 ^ (4 * k / 4 - 2) : ℤ) + 1) =
        (2 : ℝ) ^ (-(2 ^ (k - 2) : ℤ) + 1) := by
      rw [hd1]
    rw [hrhs]
    let eG : rmCode (n + 1) (3 * (4 * k) / 4) ≃ rmCode (n + 1) (3 * k) :=
      { toFun := fun g => ⟨g.1, by rw [← h3d]; exact g.2⟩
        invFun := fun g => ⟨g.1, by rw [h3d]; exact g.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eH : rmCodeZeroConst (n + 1) (4 * k / 4) ≃ rmCodeZeroConst (n + 1) k :=
      { toFun := fun ⟨v, hv⟩ => ⟨v, by rwa [hd1] at hv⟩
        invFun := fun ⟨v, hv⟩ => ⟨v, by rwa [← hd1] at hv⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    have hlhs :
        (∑ g : rmCode (n + 1) (3 * (4 * k) / 4), ∑ h : rmCodeZeroConst (n + 1) (4 * k / 4),
          charSign βσ (g.1 * h.1) * charSign γ g.1 * charSign α h.1) /
        ((Fintype.card (rmCode (n + 1) (3 * (4 * k) / 4)) : ℝ) *
          (Fintype.card (rmCodeZeroConst (n + 1) (4 * k / 4)) : ℝ)) =
        (∑ g : rmCode (n + 1) (3 * k), ∑ h : rmCodeZeroConst (n + 1) k,
          charSign βσ (g.1 * h.1) * charSign γ g.1 * charSign α h.1) /
        ((Fintype.card (rmCode (n + 1) (3 * k)) : ℝ) *
          (Fintype.card (rmCodeZeroConst (n + 1) k) : ℝ)) := by
      congr 1
      · refine Fintype.sum_equiv eG _ _ fun g => ?_
        exact Fintype.sum_equiv eH _ _ fun _ => rfl
      · congr 1
        · exact_mod_cast Fintype.card_congr eG
        · exact_mod_cast Fintype.card_congr eH
    rw [hlhs]
    exact hgoal
  let f : (Fin (n + 1) → ZMod 2) → ZMod 2 := finsetInd βσ
  have hdist : ∀ p ∈ rmDual (n + 1) (4 * k), 2 ^ (4 * k - 3) ≤ hammingWeight (f + p) := by
    intro p hp
    let β' : Finset (Fin (n + 1) → ZMod 2) := Finset.univ.filter fun x => (f + p) x ≠ 0
    have hβ'_repr : ∀ q (hq : q ∈ rmCode (n + 1) (4 * k)), σ ⟨q, hq⟩ = ∑ a ∈ β', q a := by
      intro q hq
      rw [hmin.1 q hq]
      have h1 : ∑ a ∈ βσ, q a = dotProdFun f q := by
        simp only [dotProdFun_eq_sum, f, finsetInd_apply]
        rw [← Finset.sum_subset (Finset.subset_univ βσ) (fun a _ ha => by simp [ha])]
        exact Finset.sum_congr rfl fun a ha => by simp [ha]
      have h2 : ∑ a ∈ β', q a = dotProdFun (f + p) q := by
        have hsupp := finsetInd_support (f + p)
        calc ∑ a ∈ β', q a = dotProdFun (finsetInd β') q := by
              simp only [dotProdFun_eq_sum, finsetInd_apply]
              rw [← Finset.sum_subset (Finset.subset_univ β') (fun a _ ha => by simp [ha])]
              exact Finset.sum_congr rfl fun a ha => by simp [ha]
          _ = dotProdFun (f + p) q := by rw [hsupp]
      rw [h1, h2, dotProdFun_add_left, mem_rmDual.1 hp q hq, add_zero]
    exact hcard.trans (hmin.2 β' hβ'_repr)
  have hcodim := codim_rmMultiplierSubspace_ge hk hdist
  set W := rmMultiplierSubspace (n + 1) k f
  set G := rmCode (n + 1) (3 * k)
  set H0 := rmCodeZeroConst (n + 1) k
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hH0pos : (0 : ℝ) < Fintype.card H0 := Nat.cast_pos.2 Fintype.card_pos
  have hinner : ∀ h : H0,
      (∑ g : G, charSign βσ (g.1 * h.1) * charSign γ g.1) =
        if f * h.1 + finsetInd γ ∈ rmDual (n + 1) (3 * k) then (Fintype.card G : ℝ) else 0 := by
    intro h
    let φ : G →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun g => dotProdFun (f * h.1 + finsetInd γ) g.1
        map_add' := fun g₁ g₂ => dotProdFun_add_right _ g₁.1 g₂.1
        map_smul' := fun c g => by simpa using dotProdFun_smul_right c _ g.1 }
    have hterm : ∀ g : G, charSign βσ (g.1 * h.1) * charSign γ g.1 =
        if φ g = 0 then (1 : ℝ) else -1 := by
      intro g
      have hs1 : ∑ a ∈ βσ, (g.1 * h.1) a = dotProdFun (f * h.1) g.1 := by
        simp only [dotProdFun_eq_sum, f, finsetInd_apply, Pi.mul_apply]
        rw [← Finset.sum_subset (Finset.subset_univ βσ) (fun a _ ha => by simp [ha])]
        exact Finset.sum_congr rfl fun a ha => by simp [ha]; ring
      have hs2 : ∑ a ∈ γ, g.1 a = dotProdFun (finsetInd γ) g.1 := by
        simp only [dotProdFun_eq_sum, finsetInd_apply]
        rw [← Finset.sum_subset (Finset.subset_univ γ) (fun a _ ha => by simp [ha])]
        exact Finset.sum_congr rfl fun a ha => by simp [ha]
      have hφg : φ g = (∑ a ∈ βσ, (g.1 * h.1) a) + (∑ a ∈ γ, g.1 a) := by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProdFun_add_left, hs1, hs2]
      rw [hφg, zmod2_char_mul]
      rfl
    have hφ0 : φ = 0 ↔ f * h.1 + finsetInd γ ∈ rmDual (n + 1) (3 * k) := by
      rw [mem_rmDual]
      simp [φ, LinearMap.ext_iff, G]
    rw [Finset.sum_congr rfl fun g _ => hterm g, sum_char_linearMap φ, hφ0]
  let S : Finset H0 := Finset.univ.filter fun h => f * h.1 + finsetInd γ ∈ rmDual (n + 1) (3 * k)
  have hsum_swap :
      (∑ g : G, ∑ h : H0, charSign βσ (g.1 * h.1) * charSign γ g.1 * charSign α h.1) =
      ∑ h : H0, (∑ g : G, charSign βσ (g.1 * h.1) * charSign γ g.1) * charSign α h.1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => by rw [Finset.sum_mul]
  have habs_le :
      |(∑ g : G, ∑ h : H0, charSign βσ (g.1 * h.1) * charSign γ g.1 * charSign α h.1) /
        ((Fintype.card G : ℝ) * (Fintype.card H0 : ℝ))| ≤
      (S.card : ℝ) / (Fintype.card H0 : ℝ) := by
    rw [hsum_swap, abs_div, abs_of_pos (mul_pos hGpos hH0pos)]
    have hnum : |∑ h : H0,
          (∑ g : G, charSign βσ (g.1 * h.1) * charSign γ g.1) * charSign α h.1| ≤
        (S.card : ℝ) * (Fintype.card G : ℝ) := by
      calc |∑ h : H0, (∑ g : G, charSign βσ (g.1 * h.1) * charSign γ g.1) * charSign α h.1|
          ≤ ∑ h : H0,
              |(∑ g : G, charSign βσ (g.1 * h.1) * charSign γ g.1) * charSign α h.1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ h : H0,
              if f * h.1 + finsetInd γ ∈ rmDual (n + 1) (3 * k) then (Fintype.card G : ℝ)
              else 0 := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [abs_mul, abs_charSign, mul_one, hinner h]
            split_ifs
            · exact abs_of_pos hGpos
            · exact abs_zero
        _ = (S.card : ℝ) * (Fintype.card G : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [div_le_div_iff₀ (mul_pos hGpos hH0pos) hH0pos]
    nlinarith
  have hS_le_W : S.card ≤ Fintype.card W := by
    by_cases hSne : S.Nonempty
    · obtain ⟨h₀, hh₀⟩ := hSne
      have hh₀' : f * h₀.1 + finsetInd γ ∈ rmDual (n + 1) (3 * k) := (Finset.mem_filter.1 hh₀).2
      let toW : H0 → W := fun h =>
        if hh : f * h.1 + finsetInd γ ∈ rmDual (n + 1) (3 * k) then
          ⟨⟨h.1 + h₀.1, Submodule.add_mem _ (mem_rmCodeZeroConst.1 h.2).1
            (mem_rmCodeZeroConst.1 h₀.2).1⟩, by
            have hsum := Submodule.add_mem _ hh hh₀'
            have heq : (f * h.1 + finsetInd γ) + (f * h₀.1 + finsetInd γ) = f * (h.1 + h₀.1) := by
              rw [mul_add]
              funext x
              have hz : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
              exact hz _ _ _
            exact mem_rmMultiplierSubspace.2 (heq ▸ hsum)⟩
        else 0
      have hcard_W : S.card ≤ (Finset.univ : Finset W).card :=
        Finset.card_le_card_of_injOn toW (fun _ _ => Finset.mem_univ _) fun h₁ hh₁ h₂ hh₂ heq => by
          have h1' : f * h₁.1 + finsetInd γ ∈ rmDual (n + 1) (3 * k) :=
            (Finset.mem_filter.1 hh₁).2
          have h2' : f * h₂.1 + finsetInd γ ∈ rmDual (n + 1) (3 * k) :=
            (Finset.mem_filter.1 hh₂).2
          simp only [toW, dite_eq_left h1', dite_eq_left h2'] at heq
          have hval : h₁.1 + h₀.1 = h₂.1 + h₀.1 := congrArg (fun x : W => x.1.1) heq
          exact Subtype.ext (add_right_cancel hval)
      simpa using hcard_W
    · rw [Finset.not_nonempty_iff_eq_empty.1 hSne, Finset.card_empty]
      exact Nat.zero_le _
  have hH0_card : 2 * Fintype.card H0 = Fintype.card (rmCode (n + 1) k) := by
    let ev0 : rmCode (n + 1) k →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun h => h.1 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective ev0 := by
      intro c
      exact ⟨c • ⟨1, one_mem_rmCode (n + 1) k⟩, by simp [ev0]⟩
    have hker_eq : LinearMap.ker ev0 = H0.comap (rmCode (n + 1) k).subtype := by
      ext h; simp [ev0, H0, mem_rmCodeZeroConst]
    have hfin_H0 : Module.finrank (ZMod 2) H0 + 1 = Module.finrank (ZMod 2) (rmCode (n + 1) k) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev0
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hker_eq] at hrn
      have heq_ker : Module.finrank (ZMod 2) (H0.comap (rmCode (n + 1) k).subtype) =
          Module.finrank (ZMod 2) H0 := by
        have hle : H0 ≤ rmCode (n + 1) k := fun x hx => (mem_rmCodeZeroConst.1 hx).1
        have hmap : (H0.comap (rmCode (n + 1) k).subtype).map (rmCode (n + 1) k).subtype = H0 := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hle]
        have heq := (Submodule.equivMapOfInjective (rmCode (n + 1) k).subtype
          (Submodule.subtype_injective _) (H0.comap (rmCode (n + 1) k).subtype)).finrank_eq
        rwa [hmap] at heq
      omega
    have hcard_fn : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V],
        Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := fun V _ _ _ => by
      have h := Fintype.card_congr (Module.finBasis (ZMod 2) V).equivFun.toEquiv
      simpa [Fintype.card_pi, ZMod.card] using h
    rw [hcard_fn H0, hcard_fn (rmCode (n + 1) k), ← hfin_H0, pow_succ, mul_comm]
  have hWcard : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    have h := Fintype.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv
    simpa [Fintype.card_pi, ZMod.card] using h
  have hRMcard :
      Fintype.card (rmCode (n + 1) k) = 2 ^ Module.finrank (ZMod 2) (rmCode (n + 1) k) := by
    have h := Fintype.card_congr (Module.finBasis (ZMod 2) (rmCode (n + 1) k)).equivFun.toEquiv
    simpa [Fintype.card_pi, ZMod.card] using h
  have hfinW_le : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (rmCode (n + 1) k) :=
    Submodule.finrank_le W
  have hratio : (S.card : ℝ) / (Fintype.card H0 : ℝ) ≤
      (2 : ℝ) ^ (-(2 ^ (k - 2) : ℤ) + 1) := by
    have h1 : (S.card : ℝ) / (Fintype.card H0 : ℝ) ≤
        2 * ((Fintype.card W : ℝ) / (Fintype.card (rmCode (n + 1) k) : ℝ)) := by
      have hH0eq : (Fintype.card (rmCode (n + 1) k) : ℝ) = 2 * (Fintype.card H0 : ℝ) := by
        exact_mod_cast hH0_card.symm
      rw [hH0eq, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 hS_le_W) hH0pos.le
    refine h1.trans ?_
    rw [hWcard, hRMcard]
    set a := Module.finrank (ZMod 2) W
    set b := Module.finrank (ZMod 2) (rmCode (n + 1) k)
    have h2 : (2 : ℝ) * ((2 : ℝ) ^ a / (2 : ℝ) ^ b) = (2 : ℝ) ^ (-(b - a : ℕ) + 1 : ℤ) := by
      have hpow : (2 : ℝ) ^ a / (2 : ℝ) ^ b = (2 : ℝ) ^ (-(b - a : ℕ) : ℤ) := by
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
        have hba : (2 : ℝ) ^ b = (2 : ℝ) ^ a * (2 : ℝ) ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_of_le hfinW_le]
        rw [hba, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [hpow, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    push_cast
    rw [h2]
    refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hcodim' : (2 ^ (k - 2) : ℤ) ≤ (b - a : ℕ) := by exact_mod_cast hcodim
    omega
  exact habs_le.trans hratio

end Papers.arxiv_2605_11545
