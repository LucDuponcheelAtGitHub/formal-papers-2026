module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.DoldCongruence
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2608_28332.Defs
public import TauCeti.RingTheory.PowerSeries.Log

import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Gauss–Dold Congruences, Formal Zeta Integrality, and Tameness Criteria

Arithmetic congruences, formal Euler-product zeta generating series, and tameness criteria for
independent-set counts on discrete hypertori (`arXiv:2608.28332v2`), verified under standard Lean
axioms.

## Main declarations

- **Modular pullback & monotonicity**: `torusModProj`, `torusPullbackEquiv`,
  `indepCountTorus_le_of_dvd`, `indepCountTorus_lt_of_dvd_of_lt`.
- **Prime-power Gauss congruences**: `prime_pow_dvd_index_of_not_le`,
  `indepCountTorus_prime_modEq_one`, `indepCountTorus_prime_pow_modEq`,
  `le_padicValInt_indepCountTorus_prime_pow_sub`, `prime_pow_dvd_sum_moebius_indepCountTorus`.
- **Dold exponents & formal zeta series**: `doldCoeff`, `modifiedIndepCountTorus`,
  `modifiedDoldSum`, `modifiedDoldCoeff`, `eulerProductSeries`, `zetaSeries`, `modifiedZetaSeries`,
  `eulerProductSeries_mem_range_map_intCast_iff`, `dvd_modifiedDoldSum`,
  `modifiedZetaSeries_mem_range_map_intCast`, `zetaSeries_eq_exp_mul_modifiedZetaSeries`,
  `doldCoeff_mem_range_intCast_iff`.
- **Tameness criteria**: `mem_tamePrimes_iff_forall_le`, `isTamePrime_of_padicValInt_eq_one`,
  `isTamePrime_of_lt_padicValInt`.

## Source correspondence

Corresponds to `v6.tex`:
- `\label{lem:pullback}`, `\label{rem:monotone}`: `torusModProj`, `ker_torusModProj_eq_map_nsmul`,
  `isIndepSet_preimage_torusModProj_iff`, `preimage_mem_indepSets_torusGraph_iff`,
  `torusPullbackEquiv`, `indepCountTorus_le_of_dvd`, `indepCountTorus_lt_of_dvd_of_lt`.
- `\label{lem:subgroup}`, `\label{prop:Gauss}`, `\label{cor:p_mod_1}`,
  `\label{cor:zeta-primepower}`, `\label{rem:k1exception}`: `prime_pow_dvd_index_of_not_le`,
  `indepCountTorus_prime_modEq_one`, `indepCountTorus_prime_intCast_modEq_one`,
  `one_le_padicValInt_indepCountTorus_prime_sub_one`, `indepCountTorus_prime_pow_lt_succ`,
  `le_padicValInt_indepCountTorus_prime_pow_sub`, `indepCountTorus_prime_pow_modEq`,
  `indepCountTorus_prime_pow_modEq_one`, `prime_pow_dvd_sum_moebius_indepCountTorus`,
  `not_dvd_indepCountTorus_prime_sub_one_right`.
- `v6.tex:647–649`, `\label{lem:zetaformal}`, `\label{thm:full-dold}`, `\label{cor:integral-zeta}`:
  `doldCoeff`, `eulerProductSeries`, `zetaSeries`, `modifiedIndepCountTorus`, `modifiedDoldSum`,
  `modifiedDoldCoeff`, `modifiedZetaSeries`, `dvd_modifiedDoldSum`,
  `modifiedZetaSeries_mem_range_map_intCast`, `doldCoeff_mem_range_intCast_iff`.
- `\label{prop:tame_iff}`: `mem_tamePrimes_iff_forall_le`, `isTamePrime_of_padicValInt_eq_one`,
  `isTamePrime_of_lt_padicValInt`.
-/

@[expose] public section

namespace Papers.arxiv_2608_28332

open Filter SimpleGraph
open scoped Polynomial

/-! ### 1. Modular Torus Pullback and Monotonicity -/

/-- Coordinate-wise modular reduction `(ℤ/nℤ)^d →+ (ℤ/mℤ)^d` when `m ∣ n`. -/
def torusModProj (d : ℕ) {n m : ℕ} (hmn : m ∣ n) : (Fin d → ZMod n) →+ (Fin d → ZMod m) where
  toFun x i := ZMod.castHom hmn (ZMod m) (x i)
  map_zero' := by ext i; exact map_zero (ZMod.castHom hmn (ZMod m))
  map_add' x y := by ext i; exact map_add (ZMod.castHom hmn (ZMod m)) (x i) (y i)
theorem torusModProj_def (d : ℕ) {n m : ℕ} (hmn : m ∣ n) :
    (torusModProj d hmn : (Fin d → ZMod n) → (Fin d → ZMod m)) =
      fun x i ↦ ZMod.castHom hmn (ZMod m) (x i) := rfl
@[simp, grind =] theorem torusModProj_apply (d : ℕ) {n m : ℕ} (hmn : m ∣ n)
    (x : Fin d → ZMod n) (i : Fin d) :
    torusModProj d hmn x i = ZMod.castHom hmn (ZMod m) (x i) := rfl

/-- Coordinate-wise modular reduction `(ℤ/nℤ)^d →+ (ℤ/mℤ)^d` is surjective whenever `m ∣ n`. -/
theorem torusModProj_surjective (d : ℕ) {n m : ℕ} (hmn : m ∣ n) :
    Function.Surjective (torusModProj d hmn) := fun u ↦ ⟨fun i ↦
  (ZMod.castHom_surjective hmn (u i)).choose,
  funext fun i ↦ (ZMod.castHom_surjective hmn (u i)).choose_spec⟩

private theorem torusModProj_pi_single (d : ℕ) {n m : ℕ} (hmn : m ∣ n) (i : Fin d) (c : ZMod n) :
    torusModProj d hmn (Pi.single i c) = Pi.single i (ZMod.castHom hmn (ZMod m) c) := by
  ext j; by_cases hj : j = i <;> simp [hj]

/-- For nonzero `n` with `m ∣ n`, `ker (torusModProj d hmn) = m • (ℤ/nℤ)^d`. -/
theorem ker_torusModProj_eq_map_nsmul (d : ℕ) {n m : ℕ} [NeZero n] (hmn : m ∣ n) :
    (torusModProj d hmn).ker =
      AddSubgroup.map (nsmulAddMonoidHom m) (⊤ : AddSubgroup (Fin d → ZMod n)) := by
  ext x; simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]
  refine ⟨fun hx ↦ ⟨fun i ↦ ((x i).val / m : ZMod n), ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  · ext i; have hxi : ZMod.castHom hmn (ZMod m) (x i) = 0 := by simpa using congr_fun hx i
    rw [← ZMod.natCast_zmod_val (x i), map_natCast] at hxi
    change m • (((x i).val / m : ℕ) : ZMod n) = x i
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' ((ZMod.natCast_eq_zero_iff _ _).mp hxi),
      ZMod.natCast_zmod_val]
  · subst hy; ext i; change ZMod.castHom hmn (ZMod m) (m • y i) = 0
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- A subset `J` of `(ℤ/mℤ)^d` (`m ≥ 2`) is independent in `T_d(m)` iff its full preimage under
coordinate-wise reduction modulo `m` is independent in `T_d(n)` (`m ∣ n`). -/
theorem isIndepSet_preimage_torusModProj_iff {d n m : ℕ} (hm : 2 ≤ m) (hmn : m ∣ n)
    (J : Set (Fin d → ZMod m)) :
    (torusGraph d n).IsIndepSet (torusModProj d hmn ⁻¹' J) ↔ (torusGraph d m).IsIndepSet J := by
  have hone_m : (1 : ZMod m) ≠ 0 := fun h0 ↦ by
    have hval : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
    rw [h0, ZMod.val_zero] at hval; omega
  refine ⟨fun hpre u hu v hv huv hadj ↦ ?_, fun hJ x hx y hy _ hadj ↦ ?_⟩
  · obtain ⟨x, hx⟩ := torusModProj_surjective d hmn u
    rcases torusGraph_adj_iff.mp hadj with ⟨_, i, hsub⟩
    obtain ⟨c, hc1, hcproj⟩ : ∃ c : ZMod n,
        (c = 1 ∨ c = -1) ∧ u - v = Pi.single i (ZMod.castHom hmn (ZMod m) c) :=
      hsub.elim (fun h ↦ ⟨1, Or.inl rfl, by rw [map_one, h]⟩)
        (fun h ↦ ⟨-1, Or.inr rfl, by rw [map_neg, map_one, Pi.single_neg, h]⟩)
    let y : Fin d → ZMod n := x - Pi.single i c
    have hy : torusModProj d hmn y = v := by
      rw [map_sub, hx, torusModProj_pi_single, ← hcproj, sub_sub_cancel]
    have hxy : x ≠ y := fun heq ↦ huv (by rw [← hx, ← hy, heq])
    exact hpre (by simpa [hx] using hu) (by simpa [hy] using hv) hxy (torusGraph_adj_iff.mpr
      ⟨hxy, i, by rcases hc1 with rfl | rfl <;> [exact Or.inl (by simp [y]);
        exact Or.inr (by simp [y, Pi.single_neg])]⟩)
  · rcases torusGraph_adj_iff.mp hadj with ⟨_, i, hsub⟩
    obtain ⟨c, hc1, hcxy⟩ : ∃ c : ZMod m, (c = 1 ∨ c = -1) ∧
        torusModProj d hmn x - torusModProj d hmn y = Pi.single i c :=
      hsub.elim (fun h ↦ ⟨1, Or.inl rfl, by rw [← map_sub, h, torusModProj_pi_single, map_one]⟩)
        (fun h ↦ ⟨-1, Or.inr rfl, by
          rw [← map_sub, h, map_neg, torusModProj_pi_single, map_one, Pi.single_neg]⟩)
    have hne : torusModProj d hmn x ≠ torusModProj d hmn y := fun heq ↦ hone_m <| by
      have h0 := congr_fun hcxy i; rw [heq, sub_self, Pi.zero_apply, Pi.single_eq_same] at h0
      rcases hc1 with rfl | rfl <;> [exact h0.symm; exact neg_eq_zero.mp h0.symm]
    exact hJ hx hy hne (torusGraph_adj_iff.mpr ⟨hne, i, by
      rcases hc1 with rfl | rfl
      · exact Or.inl hcxy
      · exact Or.inr (by simpa [Pi.single_neg] using hcxy)⟩)

/-- Finset version of modular pullback independence between `T_d(m)` and `T_d(n)` (`2 ≤ m ∣ n`). -/
theorem preimage_mem_indepSets_torusGraph_iff {d n m : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m)
    (hmn : m ∣ n) (J : Finset (Fin d → ZMod m)) :
    (Finset.univ.filter fun x ↦ torusModProj d hmn x ∈ J) ∈ (torusGraph d n).indepSets ↔
      J ∈ (torusGraph d m).indepSets := by
  rw [SimpleGraph.mem_indepSets_iff, SimpleGraph.mem_indepSets_iff,
    ← isIndepSet_preimage_torusModProj_iff hm hmn (J : Set (Fin d → ZMod m))]; congr! 1; ext x; simp

private theorem filter_torusModProj_image_eq {d n m : ℕ} [NeZero n] (hmn : m ∣ n)
    {I : Finset (Fin d → ZMod n)} (hinv : ∀ k ∈ (torusModProj d hmn).ker, I.image (· + k) = I) :
    (Finset.univ.filter fun x ↦ torusModProj d hmn x ∈ I.image (torusModProj d hmn)) = I := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← hinv (x - y) (by rw [AddMonoidHom.mem_ker, map_sub, hyx, sub_self]), Finset.mem_image]
  exact ⟨y, hy, add_sub_cancel y x⟩

/-- Bijection between independent sets of `T_d(m)` and `ker (torusModProj d hmn)`-invariant
independent sets of `T_d(n)` (`2 ≤ m`, `m ∣ n`). -/
noncomputable def torusPullbackEquiv (d : ℕ) {n m : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m)
    (hmn : m ∣ n) : (torusGraph d m).indepSets ≃
      {I ∈ (torusGraph d n).indepSets | ∀ k ∈ (torusModProj d hmn).ker, I.image (· + k) = I} where
  toFun J := ⟨Finset.univ.filter fun x ↦ torusModProj d hmn x ∈ J.1,
    Finset.mem_filter.mpr ⟨(preimage_mem_indepSets_torusGraph_iff hm hmn J.1).mpr J.2, fun k hk ↦ by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have hk0 : torusModProj d hmn k = 0 := hk
      refine ⟨?_, fun hy ↦ ⟨y - k, by rwa [map_sub, hk0, sub_zero], sub_add_cancel y k⟩⟩
      rintro ⟨x, hx, rfl⟩; rwa [map_add, hk0, add_zero]⟩⟩
  invFun I := ⟨I.1.image (torusModProj d hmn), by
    rcases Finset.mem_filter.mp I.2 with ⟨_, hI_inv⟩
    rwa [← preimage_mem_indepSets_torusGraph_iff hm hmn, filter_torusModProj_image_eq hmn hI_inv]⟩
  left_inv J := Subtype.ext <| by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hx, hxu⟩ ↦ hxu ▸ hx, fun hu ↦ ?_⟩
    obtain ⟨x, rfl⟩ := torusModProj_surjective d hmn u; exact ⟨x, hu, rfl⟩
  right_inv I := by
    exact Subtype.ext (filter_torusModProj_image_eq hmn (Finset.mem_filter.mp I.2).2)

/-- Divisibility monotonicity: `a_d(m) ≤ a_d(n)` whenever `2 ≤ m`, `1 ≤ n`, and `m ∣ n`. -/
theorem indepCountTorus_le_of_dvd {d m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hmn : m ∣ n) :
    indepCountTorus d m ≤ indepCountTorus d n := by
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  rw [indepCountTorus_eq_card_indepSets, indepCountTorus_eq_card_indepSets]
  exact (by simpa only [Fintype.card_coe] using Fintype.card_congr (torusPullbackEquiv d hm hmn) :
    (torusGraph d m).indepSets.card = _) ▸ Finset.card_filter_le _ _

/-- Strict divisibility monotonicity: `a_d(m) < a_d(n)` for `d ≥ 1` and `2 ≤ m < n` with `m ∣ n`. -/
theorem indepCountTorus_lt_of_dvd_of_lt {d m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hmn : m ∣ n)
    (hlt : m < n) : indepCountTorus d m < indepCountTorus d n := by
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  rw [indepCountTorus_eq_card_indepSets, indepCountTorus_eq_card_indepSets]
  let invSet := {I ∈ (torusGraph d n).indepSets |
    ∀ k ∈ (torusModProj d hmn).ker, I.image (· + k) = I}
  rw [show (torusGraph d m).indepSets.card = invSet.card by
    simpa only [Fintype.card_coe, invSet] using Fintype.card_congr (torusPullbackEquiv d hm hmn)]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro hEq; let i₀ : Fin d := ⟨0, hd⟩; let k : Fin d → ZMod n := Pi.single i₀ (m : ZMod n)
  have hk_ker : k ∈ (torusModProj d hmn).ker := by
    rw [AddMonoidHom.mem_ker, torusModProj_pi_single, map_natCast, ZMod.natCast_self,
      Pi.single_zero]
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    have hval : (m : ZMod n).val = m := ZMod.val_natCast_of_lt hlt
    rw [show (m : ZMod n) = 0 by simpa [k] using congr_fun hk0 i₀, ZMod.val_zero] at hval; omega
  have himg := (Finset.mem_filter.mp
    (hEq ▸ (torusGraph d n).singleton_mem_indepSets 0 : ({0} : Finset _) ∈ invSet)).2 k hk_ker
  simp only [Finset.image_singleton, zero_add] at himg
  exact hk_ne (Finset.singleton_injective himg)

/-! ### 2. Subgroup Index Divisibility and Orbit Counting -/

private theorem prime_pow_dvd_index_of_nsmul_notMem {A : Type*} [AddCommGroup A]
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hexp : ∀ x : A, (p ^ k) • x = 0)
    (S : AddSubgroup A) {g₀ : A} (hg : (p ^ (k - 1)) • g₀ ∉ S) : p ^ k ∣ S.index := by
  have hg_ne : (p ^ (k - 1)) • g₀ ≠ 0 := fun h0 ↦ hg (h0 ▸ S.zero_mem)
  obtain ⟨j, hj_le, hord_eq⟩ :=
    (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero (hexp g₀))
  have hj_eq : j = k := by
    by_contra hne
    exact hg_ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hord_eq ▸ pow_dvd_pow p (by omega)))
  rw [hj_eq] at hord_eq; let C : AddSubgroup A := AddSubgroup.zmultiples g₀
  have hdisj : Disjoint S C := by
    rw [disjoint_iff_inf_le]; intro c ⟨hcS, hcC⟩; rw [AddSubgroup.mem_bot]; by_contra hc_ne
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hcC; let n₀ : ℤ := ((p ^ k : ℕ) : ℤ)
    obtain ⟨r, hr_le, hd_eq⟩ :=
      (Nat.dvd_prime_pow hp).mp (Int.ofNat_dvd.mp (Int.gcd_dvd_right z n₀))
    have hr_lt : r < k := by
      by_contra hge; obtain ⟨q, hq⟩ := Int.gcd_dvd_left z n₀
      rw [hd_eq, show r = k by omega, mul_comm] at hq
      exact hc_ne (by rw [hq, mul_zsmul g₀, natCast_zsmul, hexp, zsmul_zero])
    have hbez := Int.gcd_eq_gcd_ab z n₀; rw [hd_eq, mul_comm z, mul_comm n₀] at hbez
    have hpr_S : (p ^ r) • g₀ ∈ S := (show (p ^ r) • g₀ = Int.gcdA z n₀ • (z • g₀) by
      rw [← natCast_zsmul, hbez, add_zsmul, mul_zsmul g₀, mul_zsmul g₀,
        show n₀ • g₀ = 0 by dsimp [n₀]; rw [← Nat.cast_pow, natCast_zsmul, hexp], zsmul_zero,
        add_zero]) ▸ S.zsmul_mem hcS _
    have hexp_sub : p ^ (k - 1) = p ^ (k - 1 - r) * p ^ r := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    exact hg (by rw [hexp_sub, mul_nsmul']; exact S.nsmul_mem hpr_S _)
  have hrel : S.relIndex C = p ^ k := by
    rw [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf_eq_bot.mpr hdisj, AddSubgroup.index_bot,
      Nat.card_zmultiples, hord_eq]
  exact hrel ▸ S.relIndex_dvd_index_of_normal C

/-- If `S ≤ G = (ℤ/p^kℤ)^d` (`p` prime, `k ≥ 1`) does not contain `p^{k - 1} G`, `p^k ∣ [G : S]`. -/
theorem prime_pow_dvd_index_of_not_le {d p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (S : AddSubgroup (Fin d → ZMod (p ^ k)))
    (hKS : ¬ AddSubgroup.map (nsmulAddMonoidHom (p ^ (k - 1)))
      (⊤ : AddSubgroup (Fin d → ZMod (p ^ k))) ≤ S) : p ^ k ∣ S.index := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hexp : ∀ x : Fin d → ZMod (p ^ k), (p ^ k) • x = 0 := fun x ↦ by
    ext i; change (p ^ k) • x i = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have ⟨g₀, hg₀⟩ : ∃ g₀ : Fin d → ZMod (p ^ k), (p ^ (k - 1)) • g₀ ∉ S := by
    by_contra hall; push Not at hall; exact hKS fun _ ⟨g₀, _, hgx⟩ ↦ hgx ▸ hall g₀
  exact prime_pow_dvd_index_of_nsmul_notMem hp hk hexp S hg₀

private theorem image_add_image_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (I : Finset G) (a b : G) : (I.image (· + a)).image (· + b) = I.image (· + (a + b)) := by
  rw [Finset.image_image]; congr 1; ext x; simp [add_assoc]

private def finsetTransStab {G : Type*} [AddCommGroup G] [DecidableEq G] (I : Finset G) :
    AddSubgroup G where
  carrier := {g | I.image (· + g) = I}
  zero_mem' := by change I.image (· + 0) = I; simp
  add_mem' {a b} ha hb := by change I.image (· + (a + b)) = I; rw [← image_add_image_add, ha, hb]
  neg_mem' {a} ha := by
    change I.image (· + -a) = I
    calc I.image (· + -a) = (I.image (· + a)).image (· + -a) := by rw [ha]
      _ = I := by rw [image_add_image_add, add_neg_cancel]; simp
private theorem mem_finsetTransStab_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {I : Finset G} {g : G} : g ∈ finsetTransStab I ↔ I.image (· + g) = I := Iff.rfl

private theorem finsetTransStab_image_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (I : Finset G) (g : G) : finsetTransStab (I.image (· + g)) = finsetTransStab I := by
  ext h; rw [mem_finsetTransStab_iff, mem_finsetTransStab_iff, image_add_image_add, add_comm g h,
    ← image_add_image_add]
  exact ⟨fun heq ↦ Finset.image_injective (add_left_injective g) heq, fun heq ↦ by rw [heq]⟩

private theorem image_add_mem_indepSets {d n : ℕ} [NeZero n] {I : Finset (Fin d → ZMod n)}
    (hI : I ∈ (torusGraph d n).indepSets) (g : Fin d → ZMod n) :
    I.image (· + g) ∈ (torusGraph d n).indepSets := by
  rw [SimpleGraph.mem_indepSets_iff] at hI ⊢; intro u hu v hv huv hadj
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  rw [torusGraph_adj_add_right] at hadj; exact hI hx hy (fun heq ↦ huv (by rw [heq])) hadj

private theorem card_finsetTransOrbit_eq_index {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (I : Finset G) :
    (Finset.univ.image fun g : G ↦ I.image (· + g)).card = (finsetTransStab I).index := by
  let orb := Finset.univ.image fun g : G ↦ I.image (· + g)
  have himg_eq : ∀ g₁ g₂ : G,
      I.image (· + g₁) = I.image (· + g₂) ↔ -g₁ + g₂ ∈ finsetTransStab I := fun g₁ g₂ ↦ by
    rw [mem_finsetTransStab_iff, add_comm (-g₁) g₂, ← image_add_image_add]
    exact ⟨fun hEq ↦ by rw [← hEq, image_add_image_add, add_neg_cancel]; simp,
      fun hstab ↦ by calc I.image (· + g₁)
        = ((I.image (· + g₂)).image (· + -g₁)).image (· + g₁) := by rw [hstab]
        _ = I.image (· + g₂) := by rw [image_add_image_add, neg_add_cancel]; simp⟩
  let φ : G ⧸ finsetTransStab I → orb :=
    Quotient.lift (fun g ↦ ⟨I.image (· + g), Finset.mem_image_of_mem _ (Finset.mem_univ g)⟩)
      fun g₁ g₂ hq ↦ Subtype.ext ((himg_eq g₁ g₂).mpr (QuotientAddGroup.leftRel_apply.mp hq))
  have hbij : Function.Bijective φ := ⟨fun q₁ q₂ hφ ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
    exact QuotientAddGroup.eq.mpr ((himg_eq g₁ g₂).mp (congr_arg Subtype.val hφ)), fun ⟨_, hJ⟩ ↦ by
      rcases Finset.mem_image.mp hJ with ⟨g, _, rfl⟩; exact ⟨QuotientAddGroup.mk g, rfl⟩⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.ofBijective φ hbij)]; rfl

private theorem dvd_card_of_trans_invariant {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {m : ℕ} (S : Finset (Finset G))
    (hinv : ∀ I ∈ S, ∀ g : G, I.image (· + g) ∈ S)
    (hdvd : ∀ I ∈ S, m ∣ (finsetTransStab I).index) : m ∣ S.card := by
  let _ : Fintype G := Fintype.ofFinite G; generalize hc : S.card = c
  induction c using Nat.strong_induction_on generalizing S with
  | ind c ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨I₀, hI₀⟩
    · subst hc; exact dvd_zero m
    · let orb := Finset.univ.image fun g : G ↦ I₀.image (· + g)
      have horb_sub : orb ⊆ S := fun _ hJ ↦ by
        rcases Finset.mem_image.mp hJ with ⟨g, _, rfl⟩; exact hinv I₀ hI₀ g
      have horb_pos : 0 < orb.card :=
        Finset.card_pos.mpr ⟨I₀, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩⟩
      have hsdiff_card := Finset.card_sdiff_add_card_eq_card horb_sub
      have hsdiff_inv : ∀ J ∈ S \ orb, ∀ g : G, J.image (· + g) ∈ S \ orb := fun J hJ g ↦ by
        rcases Finset.mem_sdiff.mp hJ with ⟨hJS, hJnot⟩
        refine Finset.mem_sdiff.mpr ⟨hinv J hJS g, fun himg ↦ hJnot ?_⟩
        rcases Finset.mem_image.mp himg with ⟨h, _, hEq⟩
        refine Finset.mem_image.mpr ⟨h + -g, Finset.mem_univ _, ?_⟩
        rw [← image_add_image_add, hEq, image_add_image_add, add_neg_cancel]; simp
      rw [← hc, ← hsdiff_card]
      exact dvd_add (ih (S \ orb).card (by omega) (S \ orb) hsdiff_inv
        (fun J hJ ↦ hdvd J (Finset.mem_sdiff.mp hJ).1) rfl)
        (card_finsetTransOrbit_eq_index I₀ ▸ hdvd I₀ hI₀)

private theorem fixed_top_indepSets_eq_singleton_empty {d n : ℕ} [NeZero n] (hd : 1 ≤ d)
    (hn : 2 ≤ n) :
    {I ∈ (torusGraph d n).indepSets | ∀ g : Fin d → ZMod n, I.image (· + g) = I} = {∅} := by
  ext I; simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ by subst h; simp [(torusGraph d n).empty_mem_indepSets]⟩
  rintro ⟨hI_indep, hI_fix⟩; rcases I.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact h0
  · exfalso; have huniv : ∀ y : Fin d → ZMod n, y ∈ I := fun y ↦ by
      rw [← hI_fix (y - x₀), Finset.mem_image]; exact ⟨x₀, hx₀, add_sub_cancel x₀ y⟩
    let i₀ : Fin d := ⟨0, hd⟩; let e₀ : Fin d → ZMod n := Pi.single i₀ 1
    have hne : (0 : Fin d → ZMod n) ≠ e₀ := fun heq ↦ by
      have hval : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
      rw [show (1 : ZMod n) = 0 by simpa [e₀] using (congr_fun heq i₀).symm, ZMod.val_zero] at hval
      omega
    exact (SimpleGraph.mem_indepSets_iff.mp hI_indep) (huniv 0) (huniv e₀) hne
      (torusGraph_adj_iff.mpr ⟨hne, i₀, Or.inr (by simp [e₀])⟩)

private theorem card_fixed_nsmul_indepSets {d n e : ℕ} [NeZero n] (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hen : e ∣ n) (he : 1 ≤ e) :
    (by classical exact {I ∈ (torusGraph d n).indepSets |
      AddSubgroup.map (nsmulAddMonoidHom e) (⊤ : AddSubgroup (Fin d → ZMod n)) ≤
        finsetTransStab I}.card) = if e = 1 then 1 else indepCountTorus d e := by
  classical
  split_ifs with he1
  · subst he1
    rw [Finset.filter_congr (q := fun I ↦ ∀ g : Fin d → ZMod n, I.image (· + g) = I) fun I _ ↦
      ⟨fun hle g ↦ mem_finsetTransStab_iff.mp (hle ⟨g, trivial, one_nsmul g⟩),
        fun hfix _ ⟨g, _, hgx⟩ ↦ by
          rw [← hgx]; change I.image (· + 1 • g) = I; rw [one_nsmul]; exact hfix g⟩,
      fixed_top_indepSets_eq_singleton_empty hd hn, Finset.card_singleton]
  · have he2 : 2 ≤ e := by omega
    have : NeZero e := ⟨by omega⟩
    rw [indepCountTorus_eq_card_indepSets,
      Finset.filter_congr (q := fun I ↦ ∀ k ∈ (torusModProj d hen).ker, I.image (· + k) = I)
        fun I _ ↦ by
          rw [← ker_torusModProj_eq_map_nsmul d hen]
          exact ⟨fun h k hk ↦ mem_finsetTransStab_iff.mp (h hk),
            fun h k hk ↦ mem_finsetTransStab_iff.mpr (h k hk)⟩]
    simpa only [Fintype.card_coe] using (Fintype.card_congr (torusPullbackEquiv d he2 hen)).symm

private theorem prime_pow_padicValNat_dvd_indepCountTorus_sub {d n p : ℕ} (hd : 1 ≤ d)
    (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ∣ n) :
    ((p : ℤ) ^ padicValNat p n) ∣
      ((indepCountTorus d n : ℤ) - (if n / p = 1 then (1 : ℤ) else indepCountTorus d (n / p))) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  let m : ℕ := n / p; have hm_mul : p * m = n := Nat.mul_div_cancel' hpn
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hm_mul; omega
  let r : ℕ := padicValNat p n
  have hr_pos : 1 ≤ r := by
    dsimp [r]; rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn0, pow_one]
    exact hpn
  let X := (torusGraph d n).indepSets
  let K := AddSubgroup.map (nsmulAddMonoidHom m) (⊤ : AddSubgroup (Fin d → ZMod n))
  let S := X \ {I ∈ X | K ≤ finsetTransStab I}
  have hS_card : S.card + (if m = 1 then 1 else indepCountTorus d m) = indepCountTorus d n := by
    rw [← card_fixed_nsmul_indepSets hd hn ⟨p, by linarith⟩ hm_pos,
      indepCountTorus_eq_card_indepSets]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hS_inv : ∀ I ∈ S, ∀ g : Fin d → ZMod n, I.image (· + g) ∈ S := fun I hI g ↦ by
    rcases Finset.mem_sdiff.mp hI with ⟨hIX, hInot⟩
    refine Finset.mem_sdiff.mpr ⟨image_add_mem_indepSets hIX g, fun himg ↦ hInot ?_⟩
    exact Finset.mem_filter.mpr ⟨hIX, finsetTransStab_image_add I g ▸ (Finset.mem_filter.mp himg).2⟩
  let q : ℕ := n.divMaxPow p
  have hpr_mul : p ^ r * q = n := by
    dsimp [r, q]; rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat p n
  have hm_eq : m = p ^ (r - 1) * q := Nat.eq_of_mul_eq_mul_left hp.pos <| by
    rw [hm_mul, ← hpr_mul, ← Nat.sub_add_cancel hr_pos, pow_succ', mul_assoc]; rfl
  let P : AddSubgroup (Fin d → ZMod n) := (nsmulAddMonoidHom (p ^ r)).ker
  have hS_dvd : ∀ I ∈ S, p ^ r ∣ (finsetTransStab I).index := fun I hI ↦ by
    rcases Finset.mem_sdiff.mp hI with ⟨hIX, hInot⟩
    have hnot_le : ¬ K ≤ finsetTransStab I := fun hle ↦ hInot (Finset.mem_filter.mpr ⟨hIX, hle⟩)
    have ⟨z, hz⟩ : ∃ z : Fin d → ZMod n, m • z ∉ finsetTransStab I := by
      by_contra hall; push Not at hall; exact hnot_le fun _ ⟨z, _, hzx⟩ ↦ hzx ▸ hall z
    have hqz_P : q • z ∈ P := by
      rw [AddMonoidHom.mem_ker]; change (p ^ r) • (q • z) = 0; rw [← mul_nsmul', hpr_mul]
      ext i; change n • z i = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hg₀ : (p ^ (r - 1)) • (⟨q • z, hqz_P⟩ : P) ∉ (finsetTransStab I).addSubgroupOf P := by
      rw [AddSubgroup.mem_addSubgroupOf]; change (p ^ (r - 1)) • (q • z) ∉ finsetTransStab I
      rwa [← mul_nsmul', ← hm_eq]
    exact dvd_trans
      (prime_pow_dvd_index_of_nsmul_notMem hp hr_pos (fun x : P ↦ Subtype.ext x.2) _ hg₀)
      ((finsetTransStab I).relIndex_dvd_index_of_normal P)
  obtain ⟨c, hc⟩ := dvd_card_of_trans_invariant S hS_inv hS_dvd
  have hcast : (indepCountTorus d n : ℤ) =
      (S.card : ℤ) + (if m = 1 then (1 : ℤ) else indepCountTorus d m) := by
    rw [← hS_card]; split_ifs <;> push_cast <;> rfl
  refine ⟨(c : ℤ), ?_⟩; dsimp [m, r] at hcast hc ⊢; rw [hcast, hc]; push_cast; ring

/-! ### 3. Prime-Power Gauss Congruences -/

/-- For every dimension `d ≥ 1` and prime `p`, `a_d(p) ≡ 1 (mod p)`. -/
theorem indepCountTorus_prime_modEq_one {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    indepCountTorus d p ≡ 1 [MOD p] := by
  have hdvd := prime_pow_padicValNat_dvd_indepCountTorus_sub hd hp.two_le hp dvd_rfl
  simp only [Nat.div_self hp.pos, ↓reduceIte, Nat.padicValNat_def,
    Nat.multiplicity_self hp.one_lt, pow_one] at hdvd
  obtain ⟨c, hc⟩ := hdvd; exact Nat.modEq_iff_dvd.mpr ⟨-c, by push_cast; linarith⟩

/-- Integer congruence formulation `a_d(p) ≡ 1 (mod p)` for `d ≥ 1` and `p` prime. -/
theorem indepCountTorus_prime_intCast_modEq_one {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    (indepCountTorus d p : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
  exact_mod_cast indepCountTorus_prime_modEq_one hd hp

/-- For every `d ≥ 1` and prime `p`, `1 ≤ ν_p(a_d(p) - 1)`. -/
theorem one_le_padicValInt_indepCountTorus_prime_sub_one {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    1 ≤ padicValInt p ((indepCountTorus d p : ℤ) - 1) := by
  have : Fact p.Prime := ⟨hp⟩; have := two_le_indepCountTorus (d := d) hp.pos
  have hdvd : ((p : ℤ) ^ 1) ∣ ((indepCountTorus d p : ℤ) - 1) := by
    rw [pow_one]; exact Int.modEq_iff_dvd.mp (indepCountTorus_prime_intCast_modEq_one hd hp).symm
  exact ((padicValInt_dvd_iff 1 _).mp hdvd).resolve_left (by omega)

/-- Strict monotonicity along prime powers: `a_d(p^{k - 1}) < a_d(p^k)` for `d ≥ 1`, `k ≥ 2`. -/
theorem indepCountTorus_prime_pow_lt_succ {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hk : 2 ≤ k) :
    indepCountTorus d (p ^ (k - 1)) < indepCountTorus d (p ^ k) :=
  indepCountTorus_lt_of_dvd_of_lt hd (le_trans hp.two_le (Nat.le_self_pow (by omega) p))
    (pow_dvd_pow p (by omega)) (Nat.pow_lt_pow_right hp.one_lt (by omega))

/-- For `d ≥ 1`, `p` prime, and `k ≥ 2`, `ν_p(a_d(p^k) - a_d(p^{k - 1})) ≥ k`. -/
theorem le_padicValInt_indepCountTorus_prime_pow_sub {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hk : 2 ≤ k) :
    k ≤ padicValInt p ((indepCountTorus d (p ^ k) : ℤ) - indepCountTorus d (p ^ (k - 1))) := by
  have : Fact p.Prime := ⟨hp⟩; have hlt := indepCountTorus_prime_pow_lt_succ hd hp hk
  have hn2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hm2 : 2 ≤ p ^ (k - 1) := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hdvd := prime_pow_padicValNat_dvd_indepCountTorus_sub hd hn2 hp (dvd_pow_self p (by omega))
  have hdiv : p ^ k / p = p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [hdiv, ite_eq_right_iff.mpr fun h1 ↦ by omega, Nat.padicValNat_def,
    multiplicity_base_pow hp.one_lt k] at hdvd
  exact ((padicValInt_dvd_iff k _).mp hdvd).resolve_left (by omega)

/-- Prime-power Gauss congruence `a_d(p^k) ≡ a_d(p^{k - 1}) (mod p^k)` (`d ≥ 1`, `k ≥ 2`). -/
theorem indepCountTorus_prime_pow_modEq {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hk : 2 ≤ k) :
    (indepCountTorus d (p ^ k) : ℤ) ≡
      (indepCountTorus d (p ^ (k - 1)) : ℤ) [ZMOD (p : ℤ) ^ k] := by
  obtain ⟨c, hc⟩ := dvd_trans (pow_dvd_pow (p : ℤ)
    (le_padicValInt_indepCountTorus_prime_pow_sub hd hp hk)) (padicValInt_dvd _)
  exact Int.modEq_iff_dvd.mpr ⟨-c, by linarith⟩

/-- For every `d ≥ 1`, prime `p`, and `k ≥ 1`, `a_d(p^k) ≡ 1 (mod p)`. -/
theorem indepCountTorus_prime_pow_modEq_one {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hk : 1 ≤ k) : indepCountTorus d (p ^ k) ≡ 1 [MOD p] := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one]; exact indepCountTorus_prime_modEq_one hd hp
  | succ m hm ih =>
    have hcong := indepCountTorus_prime_pow_modEq hd hp (by omega : 2 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hcong
    exact (by exact_mod_cast hcong.of_dvd (dvd_pow_self (p : ℤ) (by omega)) :
      indepCountTorus d (p ^ (m + 1)) ≡ indepCountTorus d (p ^ m) [MOD p]).trans ih

/-- Prime-power Möbius sum divisibility: `p^k ∣ ∑_{j ≤ k} μ(p^{k - j}) a_d(p^j)` (`k ≥ 2`). -/
theorem prime_pow_dvd_sum_moebius_indepCountTorus {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hk : 2 ≤ k) : ((p : ℤ) ^ k) ∣ ∑ j ∈ Finset.range (k + 1),
      (ArithmeticFunction.moebius (p ^ (k - j)) : ℤ) * indepCountTorus d (p ^ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 2 + 1 = (m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range (m + 1),
      (ArithmeticFunction.moebius (p ^ (m + 2 - j)) : ℤ) * indepCountTorus d (p ^ j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
        ite_eq_right_iff.mpr fun _ ↦ by omega]; simp
  rw [hzero, zero_add, show m + 2 - (m + 1) = 1 by omega, pow_one,
    ArithmeticFunction.moebius_apply_prime hp, show m + 2 - (m + 1 + 1) = 0 by omega, pow_zero,
    ArithmeticFunction.moebius_apply_one, show m + 1 + 1 = m + 2 by omega,
    show (-1 : ℤ) * indepCountTorus d (p ^ (m + 1)) + 1 * indepCountTorus d (p ^ (m + 2)) =
      (indepCountTorus d (p ^ (m + 2)) : ℤ) - indepCountTorus d (p ^ (m + 2 - 1)) by
      rw [show m + 2 - 1 = m + 1 by omega]; ring]
  exact dvd_trans (pow_dvd_pow (p : ℤ)
    (le_padicValInt_indepCountTorus_prime_pow_sub hd hp (by omega))) (padicValInt_dvd _)

/-- Failure of prime divisibility at `k = 1` (`a_d(1) = 2`): `¬ (p ∣ a_d(p) - a_d(1))`. -/
theorem not_dvd_indepCountTorus_prime_sub_one_right {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    ¬ ((p : ℤ) ∣ ((indepCountTorus d p : ℤ) - indepCountTorus d 1)) := by
  rw [indepCountTorus_one_right]; intro hdvd2
  have hsub :=
    dvd_sub (Int.modEq_iff_dvd.mp (indepCountTorus_prime_intCast_modEq_one hd hp).symm) hdvd2
  rw [show ((indepCountTorus d p : ℤ) - 1) - ((indepCountTorus d p : ℤ) - (2 : ℕ)) = 1 by
    push_cast; ring] at hsub
  have hle := Int.le_of_dvd zero_lt_one hsub
  have hp2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
  omega

/-! ### 4. Dold Exponents and Formal Euler-Product Zeta Series -/

/-- Rational Möbius-inverted Dold coefficient `N_d(n) = (1 / n) ∑_{r ∣ n} μ(n / r) a_d(r)`. -/
noncomputable def doldCoeff (d n : ℕ) : ℚ :=
  Dynamics.doldExponent (fun m ↦ (indepCountTorus d m : ℤ)) n
theorem doldCoeff_def (d n : ℕ) :
    doldCoeff d n = Dynamics.doldExponent (fun m ↦ (indepCountTorus d m : ℤ)) n := rfl
@[simp, grind =] theorem doldCoeff_zero (d : ℕ) : doldCoeff d 0 = 0 := rfl

/-- Divisor-sum formula for `N_d(n)` for every `n ≥ 1`. -/
theorem doldCoeff_eq_sum_divisors {d n : ℕ} (hn : 1 ≤ n) : doldCoeff d n = (1 / (n : ℚ)) *
    ∑ r ∈ n.divisors, (ArithmeticFunction.moebius (n / r) : ℚ) * (indepCountTorus d r : ℚ) := by
  rw [doldCoeff_def, Dynamics.doldExponent_eq_moebiusDivisorSum_div _ (by omega),
    Dynamics.moebiusDivisorSum_eq_sum_divisors]; push_cast; ring

/-- Modified torus independent-set count `â_d(n)` equal to `1` at `n = 1` and `a_d(n)` otherwise. -/
noncomputable def modifiedIndepCountTorus (d n : ℕ) : ℕ := if n = 1 then 1 else indepCountTorus d n
theorem modifiedIndepCountTorus_def (d n : ℕ) :
    modifiedIndepCountTorus d n = if n = 1 then 1 else indepCountTorus d n := rfl
@[simp, grind =] theorem modifiedIndepCountTorus_one (d : ℕ) :
    modifiedIndepCountTorus d 1 = 1 := rfl
theorem modifiedIndepCountTorus_of_ne_one (d : ℕ) {n : ℕ} (hn : n ≠ 1) :
    modifiedIndepCountTorus d n = indepCountTorus d n := by simp [modifiedIndepCountTorus, hn]

/-- Integer Möbius divisor sum `P_d(n) = ∑_{e ∣ n} μ(n / e) â_d(e)` of `â_d`. -/
noncomputable def modifiedDoldSum (d n : ℕ) : ℤ :=
  Dynamics.moebiusDivisorSum (fun m ↦ (modifiedIndepCountTorus d m : ℤ)) n
theorem modifiedDoldSum_def (d n : ℕ) : modifiedDoldSum d n =
    Dynamics.moebiusDivisorSum (fun m ↦ (modifiedIndepCountTorus d m : ℤ)) n := rfl
theorem modifiedDoldSum_eq_sum_divisors (d n : ℕ) : modifiedDoldSum d n =
    ∑ e ∈ n.divisors, (ArithmeticFunction.moebius (n / e) : ℤ) * modifiedIndepCountTorus d e :=
  Dynamics.moebiusDivisorSum_eq_sum_divisors _ n

/-- Rational Dold exponent `N̂_d(n) = (1 / n) ∑_{e ∣ n} μ(n / e) â_d(e)` of `â_d`. -/
noncomputable def modifiedDoldCoeff (d n : ℕ) : ℚ :=
  Dynamics.doldExponent (fun m ↦ (modifiedIndepCountTorus d m : ℤ)) n
theorem modifiedDoldCoeff_def (d n : ℕ) : modifiedDoldCoeff d n =
    Dynamics.doldExponent (fun m ↦ (modifiedIndepCountTorus d m : ℤ)) n := rfl

/-- Formal Euler-product series `∏_{e ≥ 1} (1 - X^e)^{-N(e)}` over `ℚ`. -/
noncomputable def eulerProductSeries (N : ℕ → ℚ) : PowerSeries ℚ := (PowerSeries.exp ℚ).subst
  (PowerSeries.mk fun n ↦ if n = 0 then 0 else (∑ e ∈ n.divisors, (e : ℚ) * N e) / (n : ℚ))
theorem eulerProductSeries_def (N : ℕ → ℚ) :
    eulerProductSeries N = (PowerSeries.exp ℚ).subst (PowerSeries.mk fun n ↦
      if n = 0 then 0 else (∑ e ∈ n.divisors, (e : ℚ) * N e) / (n : ℚ)) := rfl

/-- Formal zeta generating series `ζ_d(X) = ∏_{n ≥ 1} (1 - X^n)^{-N_d(n)}` of `T_d(n)`. -/
noncomputable def zetaSeries (d : ℕ) : PowerSeries ℚ := eulerProductSeries (doldCoeff d)
theorem zetaSeries_def (d : ℕ) : zetaSeries d = eulerProductSeries (doldCoeff d) := rfl

/-- Exponential logarithmic-generating representation `ζ_d(X) = exp(∑_{n ≥ 1} a_d(n) X^n / n)`. -/
theorem zetaSeries_eq_subst_exp (d : ℕ) : zetaSeries d = (PowerSeries.exp ℚ).subst
    (PowerSeries.mk fun n ↦ if n = 0 then 0 else (indepCountTorus d n : ℚ) / (n : ℚ)) := by
  rw [zetaSeries_def, eulerProductSeries_def]; congr 1; ext n; simp only [PowerSeries.coeff_mk]
  split_ifs with hn0
  · rfl
  · simp_rw [doldCoeff_def]
    rw [Dynamics.sum_divisors_mul_doldExponent _ (Nat.one_le_iff_ne_zero.mpr hn0)]; simp

/-- Canonical modified zeta generating series `ζ̂_d(X) = ∏_{n ≥ 1} (1 - X^n)^{-N̂_d(n)}`. -/
noncomputable def modifiedZetaSeries (d : ℕ) : PowerSeries ℚ :=
  eulerProductSeries (modifiedDoldCoeff d)
theorem modifiedZetaSeries_def (d : ℕ) :
    modifiedZetaSeries d = eulerProductSeries (modifiedDoldCoeff d) := rfl

/-- Exponential representation `ζ̂_d(X) = exp(∑_{n ≥ 1} â_d(n) X^n / n)`. -/
theorem modifiedZetaSeries_eq_subst_exp (d : ℕ) :
    modifiedZetaSeries d = (PowerSeries.exp ℚ).subst (PowerSeries.mk fun n ↦
      if n = 0 then 0 else (modifiedIndepCountTorus d n : ℚ) / (n : ℚ)) := by
  rw [modifiedZetaSeries_def, eulerProductSeries_def]; congr 1; ext n
  simp only [PowerSeries.coeff_mk]; split_ifs with hn0
  · rfl
  · simp_rw [modifiedDoldCoeff_def]
    rw [Dynamics.sum_divisors_mul_doldExponent _ (Nat.one_le_iff_ne_zero.mpr hn0)]; simp

private theorem subst_exp_add {f g : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp ℚ).subst (f + g) =
      (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g := by
  have hfg : PowerSeries.constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  have hcf := PowerSeries.constantCoeff_subst_exp hf
  have hcg := PowerSeries.constantCoeff_subst_exp hg
  rw [← PowerSeries.logOf_inj (PowerSeries.constantCoeff_subst_exp hfg)
    (by rw [map_mul, hcf, hcg, mul_one]), PowerSeries.logOf_mul hcf hcg,
    PowerSeries.logOf_subst_exp hfg, PowerSeries.logOf_subst_exp hf, PowerSeries.logOf_subst_exp hg]

private theorem subst_exp_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    (PowerSeries.exp ℚ).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (PowerSeries.exp ℚ).subst (f i) := by
  classical induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact (PowerSeries.logOf_inj (PowerSeries.constantCoeff_subst_exp (by simp))
      PowerSeries.constantCoeff_one).mp (by
        rw [PowerSeries.logOf_subst_exp (by simp), PowerSeries.logOf_one])
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons, subst_exp_add (hf a (Finset.mem_cons_self a t))
      (by rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem constantCoeff_neg_smul_logOf_one_sub_X_pow (r : ℚ) {e : ℕ} (he : e ≠ 0) :
    PowerSeries.constantCoeff
      (-r • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ)) = 0 := by
  have hc1 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ e : PowerSeries ℚ) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow he, sub_zero]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, neg_smul, map_neg, map_smul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_logOf hc1, smul_zero,
    neg_zero]

private theorem logOf_one_sub_X_pow {e : ℕ} (he : e ≠ 0) :
    PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ) =
      PowerSeries.expand e he (PowerSeries.logOf (1 - PowerSeries.X : PowerSeries ℚ)) := by
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq]
  have hsub : (1 - PowerSeries.X ^ e : PowerSeries ℚ) - 1 =
      MvPowerSeries.expand e he ((1 - PowerSeries.X : PowerSeries ℚ) - 1) := by
    change _ = PowerSeries.expand e he _; rw [map_sub, map_sub, map_one, PowerSeries.expand_X]
  rw [hsub]; exact (PowerSeries.expand_subst e he
    (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) (PowerSeries.log ℚ)).symm

private theorem coeff_neg_smul_logOf_one_sub_X_pow (r : ℚ) {e : ℕ} (he : e ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (-r • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ)) =
      if n = 0 then 0 else if e ∣ n then (e : ℚ) * r / (n : ℚ) else 0 := by
  rw [logOf_one_sub_X_pow he, neg_smul, map_neg, map_smul, PowerSeries.coeff_expand e he,
    show (1 - PowerSeries.X : PowerSeries ℚ) = 1 - PowerSeries.C 1 * PowerSeries.X by simp,
    PowerSeries.logOf_one_sub_C_mul_X]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0]; by_cases hdiv : e ∣ n
    · obtain ⟨q, rfl⟩ := hdiv; have hq0 : q ≠ 0 := fun hq ↦ hn0 (by simp [hq])
      simp only [dvd_mul_right, ↓reduceIte, PowerSeries.coeff_mk, one_pow, smul_eq_mul, mul_neg,
        Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero he), mul_one, neg_neg, Nat.cast_mul]
      field_simp
    · simp [hdiv]

private theorem coeff_subst_exp_congr_of_le {f g : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) {M : ℕ}
    (hfg : ∀ j ≤ M, PowerSeries.coeff j f = PowerSeries.coeff j g) {k : ℕ} (hk : k ≤ M) :
    PowerSeries.coeff k ((PowerSeries.exp ℚ).subst f) =
      PowerSeries.coeff k ((PowerSeries.exp ℚ).subst g) := by
  let D : PowerSeries ℚ := f - g
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, hf, hg]
  have hD_dvd : (PowerSeries.X : PowerSeries ℚ) ^ (M + 1) ∣ D :=
    PowerSeries.X_pow_dvd_iff.mpr fun j hj ↦ by simp [D, hfg j (by omega)]
  have hD_exp : ∀ j, 1 ≤ j → j ≤ M → PowerSeries.coeff j ((PowerSeries.exp ℚ).subst D) = 0 := by
    intro j hj1 hjM; rw [PowerSeries.coeff_subst_eq_sum_range _ hD0 j]
    refine Finset.sum_eq_zero fun m _ ↦ ?_; rcases eq_or_ne m 0 with rfl | hm0
    · simp [PowerSeries.coeff_one, show j ≠ 0 by omega]
    · simp [(PowerSeries.X_pow_dvd_iff.mp (dvd_trans hD_dvd (dvd_pow_self D hm0))) j (by omega)]
  rw [show f = g + D by simp [D], subst_exp_add hg hD0, PowerSeries.coeff_mul,
    Finset.sum_eq_single (k, 0)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_subst_exp hD0, mul_one]
  · rintro ⟨a, b⟩ hab hne; have := Finset.mem_antidiagonal.mp hab
    rw [hD_exp b (Nat.pos_of_ne_zero fun hb0 ↦ hne (by ext <;> omega)) (by omega), mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hnot

/-- Finite-truncation Euler product identity: for `k ≤ M`, the `k`-th coefficient of
`eulerProductSeries N` agrees with that of `∏_{1 ≤ e ≤ M} exp(-N(e) log(1 - X^e))`. -/
theorem coeff_eulerProductSeries_eq_coeff_prod (N : ℕ → ℚ) {M k : ℕ} (hk : k ≤ M) :
    PowerSeries.coeff k (eulerProductSeries N) = PowerSeries.coeff k (∏ e ∈ Finset.Icc 1 M,
      (PowerSeries.exp ℚ).subst
        (-N e • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ))) := by
  let term : ℕ → PowerSeries ℚ :=
    fun e ↦ -N e • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ)
  have hterm0 : ∀ e ∈ Finset.Icc 1 M, PowerSeries.constantCoeff (term e) = 0 := fun e he ↦
    constantCoeff_neg_smul_logOf_one_sub_X_pow (N e) (by have := (Finset.mem_Icc.mp he).1; omega)
  rw [eulerProductSeries_def, ← subst_exp_sum (Finset.Icc 1 M) term hterm0]
  refine coeff_subst_exp_congr_of_le (by simp)
    (by rw [map_sum]; exact Finset.sum_eq_zero hterm0) (fun j hj ↦ ?_) hk
  rw [map_sum]; rcases eq_or_ne j 0 with rfl | hj0
  · simp only [PowerSeries.coeff_mk, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun e he ↦ by
      simpa [term] using coeff_neg_smul_logOf_one_sub_X_pow (N e)
        (by have := (Finset.mem_Icc.mp he).1; omega) 0
  · simp only [PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
    have hrhs : ∑ e ∈ Finset.Icc 1 M, PowerSeries.coeff j (term e) =
        ∑ e ∈ Finset.Icc 1 M with e ∣ j, (e : ℚ) * N e / (j : ℚ) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e he ↦ by
        simpa [term, hj0] using coeff_neg_smul_logOf_one_sub_X_pow (N e)
          (by have := (Finset.mem_Icc.mp he).1; omega) j
    rw [hrhs, ← Finset.sum_div]; congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hdvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hj0),
      le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd) hj⟩, hdvd⟩,
      fun ⟨_, hdvd⟩ ↦ ⟨hdvd, hj0⟩⟩

private theorem coeff_eulerFactor (r : ℚ) {e : ℕ} (he : e ≠ 0) (k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.exp ℚ).subst
      (-r • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ))) =
        if e ∣ k then Ring.multichoose r (k / e) else 0 := by
  let g₁ := -r • PowerSeries.logOf (1 - PowerSeries.X : PowerSeries ℚ)
  have hg₁ : PowerSeries.constantCoeff g₁ = 0 := by
    dsimp only [g₁]; rw [← PowerSeries.coeff_zero_eq_constantCoeff, neg_smul, map_neg, map_smul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_logOf (by simp),
      smul_zero, neg_zero]
  let F₁ : PowerSeries ℚ := (PowerSeries.exp ℚ).subst g₁
  have hF₁_coeff : ∀ m, PowerSeries.coeff m F₁ = Ring.multichoose r m := fun m ↦ by
    have hF0 : PowerSeries.constantCoeff F₁ = 1 := PowerSeries.constantCoeff_subst_exp hg₁
    have hlog : PowerSeries.logOf F₁ = PowerSeries.mk fun j ↦ (j : ℚ)⁻¹ • r := by
      rw [PowerSeries.logOf_subst_exp hg₁]; dsimp only [g₁]
      rw [show (1 - PowerSeries.X : PowerSeries ℚ) = 1 - PowerSeries.C 1 * PowerSeries.X by simp,
        PowerSeries.logOf_one_sub_C_mul_X]; ext j; simp [smul_eq_mul]; ring
    have hderiv := (PowerSeries.logOf_eq_mk_iff hF0 (fun _ ↦ r)).mp hlog
    refine Ring.eq_multichoose_of_log_recurrence (s := fun j ↦ PowerSeries.coeff j F₁)
      (by rwa [PowerSeries.coeff_zero_eq_constantCoeff]) (fun j ↦ ?_) m
    have hj := congr_arg (PowerSeries.coeff j) hderiv
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hj
    rw [mul_comm, show PowerSeries.coeff (j + 1) F₁ * ((j : ℚ) + 1) =
      ∑ i ∈ Finset.range (j + 1), r * PowerSeries.coeff (j - i) F₁ by
        simpa [PowerSeries.coeff_mk] using hj.symm]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hexp : (PowerSeries.exp ℚ).subst
      (-r • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ)) =
        PowerSeries.expand e he F₁ := by
    have hg_eq : -r • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ) =
        MvPowerSeries.expand e he g₁ := by
      change -r • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ) =
        PowerSeries.expand e he (-r • PowerSeries.logOf (1 - PowerSeries.X : PowerSeries ℚ))
      rw [logOf_one_sub_X_pow he, neg_smul, neg_smul, map_neg, PowerSeries.expand_smul]
    rw [hg_eq]; exact (PowerSeries.expand_subst e he
      (PowerSeries.HasSubst.of_constantCoeff_zero' hg₁) (PowerSeries.exp ℚ)).symm
  rw [hexp, PowerSeries.coeff_expand e he]; split_ifs <;> [exact hF₁_coeff _; rfl]

private theorem coeff_prod_mem_intCast_range {ι : Type*} (s : Finset ι) (g : ι → PowerSeries ℚ)
    (hg : ∀ i ∈ s, ∀ k : ℕ, PowerSeries.coeff k (g i) ∈ (Int.castRingHom ℚ).range) :
    ∀ k : ℕ, PowerSeries.coeff k (∏ i ∈ s, g i) ∈ (Int.castRingHom ℚ).range := by
  classical induction s using Finset.cons_induction with
  | empty =>
    intro k; rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> [exact Subring.one_mem _; exact Subring.zero_mem _]
  | cons a t _ ih =>
    intro k; rw [Finset.prod_cons, PowerSeries.coeff_mul]
    exact Subring.sum_mem _ fun ij _ ↦ Subring.mul_mem _
      (hg a (Finset.mem_cons_self a t) ij.1)
      (ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)) ij.2)

/-- Formal Euler-product integrality criterion: `∏_{n ≥ 1} (1 - X^n)^{-N(n)}` has integer
coefficients if and only if `N(n) ∈ ℤ` for every `n ≥ 1`. -/
theorem eulerProductSeries_mem_range_map_intCast_iff (N : ℕ → ℚ) :
    eulerProductSeries N ∈ Set.range (PowerSeries.map (Int.castRingHom ℚ)) ↔
      ∀ n : ℕ, 1 ≤ n → N n ∈ Set.range (Int.cast : ℤ → ℚ) := by
  rw [show (eulerProductSeries N ∈ Set.range (PowerSeries.map (Int.castRingHom ℚ)) ↔
      ∀ k : ℕ, PowerSeries.coeff k (eulerProductSeries N) ∈ (Int.castRingHom ℚ).range) from
    ⟨fun ⟨g, hg⟩ k ↦ ⟨PowerSeries.coeff k g, by simp [← hg]⟩,
      fun h ↦ ⟨PowerSeries.mk fun k ↦ (h k).choose, by ext k; simpa using (h k).choose_spec⟩⟩]
  let fac : ℕ → PowerSeries ℚ := fun e ↦
    (PowerSeries.exp ℚ).subst (-N e • PowerSeries.logOf (1 - PowerSeries.X ^ e : PowerSeries ℚ))
  have hfac_int : ∀ {e : ℕ}, 1 ≤ e → N e ∈ Set.range (Int.cast : ℤ → ℚ) →
      ∀ k : ℕ, PowerSeries.coeff k (fac e) ∈ (Int.castRingHom ℚ).range := by
    intro e he ⟨m, hm⟩ k; rw [coeff_eulerFactor (N e) (by omega) k]; split_ifs
    · exact ⟨Ring.multichoose m (k / e), by
        rw [← hm]; exact Ring.map_multichoose (Int.castRingHom ℚ) m (k / e)⟩
    · exact Subring.zero_mem _
  refine ⟨fun hint n hn ↦ ?_, fun hN k ↦ ?_⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hn0 : n ≠ 0 := by omega
      have hcoeff := coeff_eulerProductSeries_eq_coeff_prod N (M := n) (k := n) le_rfl
      rw [show Finset.Icc 1 n = insert n (Finset.Ico 1 n) by ext x; simp; omega,
        Finset.prod_insert Finset.right_notMem_Ico, mul_comm] at hcoeff
      let P := ∏ e ∈ Finset.Ico 1 n, fac e
      have hP_int := coeff_prod_mem_intCast_range (Finset.Ico 1 n) fac fun e he ↦
        hfac_int (Finset.mem_Ico.mp he).1 (ih e (Finset.mem_Ico.mp he).2 (Finset.mem_Ico.mp he).1)
      have hP0 : PowerSeries.coeff 0 P = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
        exact Finset.prod_eq_one fun e he ↦ PowerSeries.constantCoeff_subst_exp
          (constantCoeff_neg_smul_logOf_one_sub_X_pow (N e)
            (by have := (Finset.mem_Ico.mp he).1; omega))
      have hmul_n : PowerSeries.coeff n (P * fac n) = PowerSeries.coeff n P + N n := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, hP0, one_mul, coeff_eulerFactor (N n) hn0 n,
            ite_eq_left_iff.mpr fun h ↦ absurd dvd_rfl h, Nat.div_self hn, Nat.sub_self,
            coeff_eulerFactor (N n) hn0 0]; simp [add_comm]
        · intro i hi hi0; have := Finset.mem_range.mp hi
          rw [coeff_eulerFactor (N n) hn0 (n - i),
            ite_eq_right_iff.mpr fun hdvd ↦ absurd (Nat.le_of_dvd (by omega) hdvd) (by omega),
            mul_zero]
        · exact fun h0 ↦ absurd (Finset.mem_range.mpr hn) h0
      rw [hmul_n] at hcoeff; change N n ∈ (Int.castRingHom ℚ).range
      exact (show N n = PowerSeries.coeff n (eulerProductSeries N) - PowerSeries.coeff n P by
        linarith) ▸ Subring.sub_mem _ (hint n) (hP_int n)
  · rw [coeff_eulerProductSeries_eq_coeff_prod N le_rfl]
    exact coeff_prod_mem_intCast_range (Finset.Icc 1 k) fac
      (fun e he ↦ hfac_int (Finset.mem_Icc.mp he).1 (hN e (Finset.mem_Icc.mp he).1)) k

/-- `ζ_d(X)` has integer coefficients if and only if `N_d(n) ∈ ℤ` for every `n ≥ 1`. -/
theorem zetaSeries_mem_range_map_intCast_iff (d : ℕ) :
    zetaSeries d ∈ Set.range (PowerSeries.map (Int.castRingHom ℚ)) ↔
      ∀ n : ℕ, 1 ≤ n → doldCoeff d n ∈ Set.range (Int.cast : ℤ → ℚ) :=
  eulerProductSeries_mem_range_map_intCast_iff (doldCoeff d)

/-! ### 5. Full Dold Congruences and Canonical Integral Zeta Series -/

/-- Composite Gauss–Dold congruence `â_d(n) ≡ â_d(n / p) (mod p^{ν_p(n)})` (`d ≥ 1`, `p ∣ n`). -/
theorem modifiedIndepCountTorus_modEq_div_prime {d n p : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hp : p.Prime) (hpn : p ∣ n) :
    (modifiedIndepCountTorus d n : ℤ) ≡
      (modifiedIndepCountTorus d (n / p) : ℤ) [ZMOD (p : ℤ) ^ padicValNat p n] := by
  obtain ⟨c, hc⟩ := prime_pow_padicValNat_dvd_indepCountTorus_sub hd hn hp hpn
  refine Int.modEq_iff_dvd.mpr ⟨-c, ?_⟩
  rw [modifiedIndepCountTorus_of_ne_one d (n := n) (by omega), modifiedIndepCountTorus_def]
  split_ifs at hc ⊢ <;> push_cast <;> linarith

private theorem modifiedDoldSum_eq_card_exp_eq {d n : ℕ} [NeZero n] (hd : 1 ≤ d) (hn : 2 ≤ n) :
    modifiedDoldSum d n = (by classical exact ({I ∈ (torusGraph d n).indepSets |
      AddMonoid.exponent ((Fin d → ZMod n) ⧸ finsetTransStab I) = n}.card : ℤ)) := by
  classical
  let G := Fin d → ZMod n; let X := (torusGraph d n).indepSets
  let expOf (I : Finset G) : ℕ := AddMonoid.exponent (G ⧸ finsetTransStab I)
  let Q (r : ℕ) : ℤ := ({I ∈ X | expOf I = r}.card : ℤ)
  have hexp_dvd : ∀ I : Finset G, ∀ e : ℕ,
      expOf I ∣ e ↔ AddSubgroup.map (nsmulAddMonoidHom e) (⊤ : AddSubgroup G) ≤
        finsetTransStab I := fun I e ↦ by
    rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    refine ⟨fun h _ ⟨g, _, hgx⟩ ↦ ?_, fun h q ↦ ?_⟩
    · have hq := h (QuotientAddGroup.mk g)
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq; exact hgx ▸ hq
    · obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact h ⟨g, trivial, rfl⟩
  have hsum_div : ∀ e : ℕ, e ∣ n → 1 ≤ e →
      (modifiedIndepCountTorus d e : ℤ) = ∑ r ∈ e.divisors, Q r := fun e hen he1 ↦ by
    have hcard := card_fixed_nsmul_indepSets (d := d) hd hn hen he1
    change _ = modifiedIndepCountTorus d e at hcard; rw [← hcard]
    have hpart : {I ∈ X |
        AddSubgroup.map (nsmulAddMonoidHom e) (⊤ : AddSubgroup G) ≤ finsetTransStab I} =
          e.divisors.biUnion fun r ↦ {I ∈ X | expOf I = r} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
      exact ⟨fun ⟨hIX, hle⟩ ↦ ⟨expOf I, ⟨(hexp_dvd I e).mpr hle, by omega⟩, hIX, rfl⟩,
        fun ⟨r, ⟨hr_dvd, _⟩, hIX, hr⟩ ↦ ⟨hIX, (hexp_dvd I e).mp (hr ▸ hr_dvd)⟩⟩
    have hdisj : (e.divisors : Set ℕ).PairwiseDisjoint fun r ↦ {I ∈ X | expOf I = r} :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.card_biUnion hdisj]; push_cast; rfl
  let g' : ℕ → ℤ := fun m ↦ ∑ r ∈ m.divisors, Q r
  have hg'_inv : Dynamics.moebiusDivisorSum g' n = Q n :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := Q) (g := g')).mp
      (fun _ _ ↦ rfl) n (by omega)
  change modifiedDoldSum d n = Q n
  rw [← hg'_inv, modifiedDoldSum_eq_sum_divisors, Dynamics.moebiusDivisorSum_eq_sum_divisors]
  refine Finset.sum_congr rfl fun e he ↦ ?_; have hedvd := (Nat.mem_divisors.mp he).1
  rw [hsum_div e hedvd (Nat.pos_of_dvd_of_pos hedvd (by omega))]

/-- Nonnegativity of the modified Möbius divisor sum: `0 ≤ P_d(n)` for `d ≥ 1` and `n ≥ 2`. -/
theorem modifiedDoldSum_nonneg {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    0 ≤ modifiedDoldSum d n := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [modifiedDoldSum_eq_card_exp_eq hd hn]; exact Nat.cast_nonneg _

/-- Dold divisibility of the modified Möbius divisor sum: `n ∣ P_d(n)` for `d ≥ 1` and `n ≥ 2`. -/
theorem dvd_modifiedDoldSum {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (n : ℤ) ∣ modifiedDoldSum d n := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [modifiedDoldSum_eq_card_exp_eq hd hn]
  let S := {I ∈ (torusGraph d n).indepSets |
    AddMonoid.exponent ((Fin d → ZMod n) ⧸ finsetTransStab I) = n}
  have hS_inv : ∀ I ∈ S, ∀ g : Fin d → ZMod n, I.image (· + g) ∈ S := fun I hI g ↦ by
    rcases Finset.mem_filter.mp hI with ⟨hIX, hexp⟩
    refine Finset.mem_filter.mpr ⟨image_add_mem_indepSets hIX g, ?_⟩
    rwa [show AddMonoid.exponent ((Fin d → ZMod n) ⧸ finsetTransStab (I.image (· + g))) =
      AddMonoid.exponent ((Fin d → ZMod n) ⧸ finsetTransStab I) by rw [finsetTransStab_image_add]]
  have hS_dvd : ∀ I ∈ S, n ∣ (finsetTransStab I).index := fun I hI ↦ by
    have hdvd : AddMonoid.exponent ((Fin d → ZMod n) ⧸ finsetTransStab I) ∣
        (finsetTransStab I).index := AddGroup.exponent_dvd_nat_card
    rwa [(Finset.mem_filter.mp hI).2] at hdvd
  exact_mod_cast dvd_card_of_trans_invariant S hS_inv hS_dvd

/-- For every `d ≥ 1`, the modified torus sequence `â_d` satisfies Dold's congruences. -/
theorem isDoldCongruent_modifiedIndepCountTorus {d : ℕ} (hd : 1 ≤ d) :
    Dynamics.IsDoldCongruent (fun m ↦ (modifiedIndepCountTorus d m : ℤ)) := fun n hn ↦ by
  rcases eq_or_ne n 1 with rfl | _ <;> [simp; exact dvd_modifiedDoldSum hd (by omega)]

/-- Every modified Dold exponent `N̂_d(n)` (`d ≥ 1`, `n ≥ 1`) is a nonnegative integer. -/
theorem exists_natCast_modifiedDoldCoeff {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ m : ℕ, modifiedDoldCoeff d n = (m : ℚ) := by
  rcases eq_or_ne n 1 with rfl | _
  · exact ⟨1, by simp [modifiedDoldCoeff_def]⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨c, hc⟩ := dvd_modifiedDoldSum hd hn2
    have hc_nn : 0 ≤ c := nonneg_of_mul_nonneg_right (hc ▸ modifiedDoldSum_nonneg hd hn2) (by omega)
    refine ⟨c.toNat, ?_⟩
    rw [modifiedDoldCoeff_def, Dynamics.doldExponent_eq_moebiusDivisorSum_div _ (by omega),
      ← modifiedDoldSum_def, hc, ← Int.toNat_of_nonneg hc_nn]
    push_cast; exact mul_div_cancel_left₀ _ (by positivity)

/-- For every `d ≥ 1`, the canonical modified zeta series `ζ̂_d(X)` has integer coefficients. -/
theorem modifiedZetaSeries_mem_range_map_intCast {d : ℕ} (hd : 1 ≤ d) :
    modifiedZetaSeries d ∈ Set.range (PowerSeries.map (Int.castRingHom ℚ)) := by
  rw [modifiedZetaSeries_def, eulerProductSeries_mem_range_map_intCast_iff]
  intro n hn; obtain ⟨m, hm⟩ := exists_natCast_modifiedDoldCoeff hd hn
  exact ⟨(m : ℤ), by rw [hm]; norm_cast⟩

/-- Factorization `ζ_d(X) = exp(X) ζ̂_d(X)` separating the single-vertex boundary factor. -/
theorem zetaSeries_eq_exp_mul_modifiedZetaSeries (d : ℕ) :
    zetaSeries d = PowerSeries.exp ℚ * modifiedZetaSeries d := by
  rw [zetaSeries_eq_subst_exp, modifiedZetaSeries_eq_subst_exp]
  let g : PowerSeries ℚ :=
    PowerSeries.mk fun n ↦ if n = 0 then 0 else (modifiedIndepCountTorus d n : ℚ) / (n : ℚ)
  have hsum : (PowerSeries.mk fun n ↦ if n = 0 then 0 else (indepCountTorus d n : ℚ) / (n : ℚ)) =
      PowerSeries.X + g := by
    ext n; simp only [g, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases eq_or_ne n 1 with rfl | hn1
      · norm_num [indepCountTorus_one_right]
      · simp [hn0, hn1, modifiedIndepCountTorus_of_ne_one d hn1]
  rw [hsum, subst_exp_add (by simp) (by simp [g]), PowerSeries.X_subst]

/-- Exact defect relation `N_d(n) = N̂_d(n) + μ(n) / n` for `n ≥ 1`. -/
theorem doldCoeff_eq_modifiedDoldCoeff_add_moebius_div {d n : ℕ} (hn : 1 ≤ n) :
    doldCoeff d n = modifiedDoldCoeff d n + (ArithmeticFunction.moebius n : ℚ) / (n : ℚ) := by
  have hn0 : n ≠ 0 := by omega
  rw [doldCoeff_def, modifiedDoldCoeff_def, Dynamics.doldExponent_eq_moebiusDivisorSum_div _ hn0,
    Dynamics.doldExponent_eq_moebiusDivisorSum_div _ hn0, ← add_div]; congr 1
  rw [Dynamics.moebiusDivisorSum_eq_sum_divisors, Dynamics.moebiusDivisorSum_eq_sum_divisors]
  push_cast
  have hdiff : (∑ r ∈ n.divisors,
      (ArithmeticFunction.moebius (n / r) : ℚ) * (indepCountTorus d r : ℚ)) -
        ∑ r ∈ n.divisors,
          (ArithmeticFunction.moebius (n / r) : ℚ) * (modifiedIndepCountTorus d r : ℚ) =
        (ArithmeticFunction.moebius n : ℚ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
    · simp [indepCountTorus_one_right]; ring
    · intro r _ hr1; rw [modifiedIndepCountTorus_of_ne_one d hr1, sub_self]
    · exact fun h1 ↦ absurd (Nat.one_mem_divisors.mpr hn0) h1
  linarith

/-- For `d ≥ 1` and `n ≥ 1`, `N_d(n) ∈ ℤ` if and only if `n = 1` or `n` is not squarefree. -/
theorem doldCoeff_mem_range_intCast_iff {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    doldCoeff d n ∈ Set.range (Int.cast : ℤ → ℚ) ↔ n = 1 ∨ ¬ Squarefree n := by
  rw [doldCoeff_eq_modifiedDoldCoeff_add_moebius_div hn]
  obtain ⟨m, hm⟩ := exists_natCast_modifiedDoldCoeff hd hn; rw [hm]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨(m : ℤ) + 1, by subst h1; simp⟩) fun hns ↦
    ⟨(m : ℤ), by rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]; simp⟩⟩
  by_cases hn1 : n = 1
  · exact Or.inl hn1
  · right; intro hsq; have hn_ne : (n : ℚ) ≠ 0 := by positivity
    have hsub : (ArithmeticFunction.moebius n : ℚ) / (n : ℚ) = (z : ℚ) - (m : ℚ) := by linarith
    have hmul_int : ArithmeticFunction.moebius n = (n : ℤ) * (z - (m : ℤ)) := by
      exact_mod_cast (show (ArithmeticFunction.moebius n : ℚ) = ((n : ℤ) * (z - (m : ℤ)) : ℤ) by
        push_cast; rw [← hsub, mul_div_cancel₀ _ hn_ne])
    have habs : (ArithmeticFunction.moebius n).natAbs = 1 := Int.natAbs_eq_iff.mpr
      (abs_eq (by norm_num) |>.mp (ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq))
    have hdvd_one : n ∣ 1 := by
      rw [← habs, hmul_int, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right n _
    exact absurd (Nat.le_of_dvd zero_lt_one hdvd_one) (by omega)

/-! ### 6. Finite-Level Criteria for Tame Primes -/

private theorem padicValInt_add_eq_of_pow_succ_dvd {p : ℕ} (hp : p.Prime) {x y : ℤ} (hx : x ≠ 0)
    (hdvd : ((p : ℤ) ^ (padicValInt p x + 1)) ∣ y) :
    padicValInt p (x + y) = padicValInt p x := by
  have : Fact p.Prime := ⟨hp⟩; let v := padicValInt p x
  have hv_sum := dvd_add (padicValInt_dvd x) (dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ v)) hdvd)
  have hnot_succ : ¬ (((p : ℤ) ^ (v + 1)) ∣ (x + y)) := fun hsum_succ ↦ by
    have hle := ((padicValInt_dvd_iff (v + 1) x).mp
      (by simpa using dvd_sub hsum_succ hdvd)).resolve_left hx
    change v + 1 ≤ v at hle; omega
  have hv_le := ((padicValInt_dvd_iff v (x + y)).mp hv_sum).resolve_left
    fun h0 ↦ hnot_succ (h0 ▸ dvd_zero _)
  have hnot_ge : ¬ (v + 1 ≤ padicValInt p (x + y)) := fun hge ↦
    hnot_succ ((padicValInt_dvd_iff (v + 1) (x + y)).mpr (Or.inr hge))
  omega

private theorem padicValInt_indepCountTorus_succ_eq {d p m v : ℕ} (hp : p.Prime)
    (ih : padicValInt p ((indepCountTorus d (p ^ m) : ℤ) - 1) = v)
    (hdvd : ((p : ℤ) ^ (v + 1)) ∣
      ((indepCountTorus d (p ^ (m + 1)) : ℤ) - indepCountTorus d (p ^ m))) :
    padicValInt p ((indepCountTorus d (p ^ (m + 1)) : ℤ) - 1) = v := by
  have hx_ne : ((indepCountTorus d (p ^ m) : ℤ) - 1) ≠ 0 := by
    have := two_le_indepCountTorus (d := d) (Nat.one_le_pow m p hp.pos); omega
  rw [show ((indepCountTorus d (p ^ (m + 1)) : ℤ) - 1) = ((indepCountTorus d (p ^ m) : ℤ) - 1) +
    ((indepCountTorus d (p ^ (m + 1)) : ℤ) - indepCountTorus d (p ^ m)) by ring,
    padicValInt_add_eq_of_pow_succ_dvd hp hx_ne (ih.symm ▸ hdvd), ih]

/-- Finite-level characterization of tameness: for `d ≥ 1` and prime `p`, `p ∈ Tame_d` if and only
if `ν_p(a_d(p^k) - 1) = ν_p(a_d(p) - 1)` for every `1 ≤ k ≤ ν_p(a_d(p) - 1)`. -/
theorem mem_tamePrimes_iff_forall_le {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    p ∈ tamePrimes d ↔ ∀ k : ℕ, 1 ≤ k → k ≤ padicValInt p ((indepCountTorus d p : ℤ) - 1) →
      padicValInt p ((indepCountTorus d (p ^ k) : ℤ) - 1) =
        padicValInt p ((indepCountTorus d p : ℤ) - 1) := by
  rw [mem_tamePrimes_iff, isTamePrime_iff]
  refine ⟨fun h k hk _ ↦ h.2 k hk, fun hfin ↦ ⟨hp, fun k hk ↦ ?_⟩⟩
  let v := padicValInt p ((indepCountTorus d p : ℤ) - 1)
  have hv1 := one_le_padicValInt_indepCountTorus_prime_sub_one hd hp
  change padicValInt p ((indepCountTorus d (p ^ k) : ℤ) - 1) = v
  induction k, hk using Nat.le_induction with
  | base => simp [v]
  | succ m hm ih =>
    by_cases hle_v : m + 1 ≤ v
    · exact hfin (m + 1) (by omega) hle_v
    · have hgauss := le_padicValInt_indepCountTorus_prime_pow_sub hd hp (by omega : 2 ≤ m + 1)
      rw [Nat.add_sub_cancel] at hgauss
      exact padicValInt_indepCountTorus_succ_eq hp ih
        (dvd_trans (pow_dvd_pow (p : ℤ) (by omega : v + 1 ≤ m + 1))
          (dvd_trans (pow_dvd_pow (p : ℤ) hgauss) (padicValInt_dvd _)))

/-- If `ν_p(a_d(p) - 1) = 1` (`d ≥ 1`, `p` prime), then `p ∈ Tame_d`. -/
theorem isTamePrime_of_padicValInt_eq_one {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hv : padicValInt p ((indepCountTorus d p : ℤ) - 1) = 1) : p ∈ tamePrimes d := by
  rw [mem_tamePrimes_iff_forall_le hd hp]; intro k hk1 hkv; rw [hv] at hkv
  obtain rfl : k = 1 := by omega
  rw [pow_one]

/-- If `2 ≤ ν_p(a_d(p) - 1)` and `ν_p(a_d(p^j) - a_d(p^{j - 1})) > ν_p(a_d(p) - 1)` for every
`2 ≤ j ≤ ν_p(a_d(p) - 1)`, then `p ∈ Tame_d`. -/
theorem isTamePrime_of_lt_padicValInt {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hv2 : 2 ≤ padicValInt p ((indepCountTorus d p : ℤ) - 1))
    (hlt : ∀ j, 2 ≤ j → j ≤ padicValInt p ((indepCountTorus d p : ℤ) - 1) →
      padicValInt p ((indepCountTorus d p : ℤ) - 1) <
        padicValInt p ((indepCountTorus d (p ^ j) : ℤ) - indepCountTorus d (p ^ (j - 1)))) :
    p ∈ tamePrimes d := by
  have : Fact p.Prime := ⟨hp⟩; rw [mem_tamePrimes_iff_forall_le hd hp]
  let v := padicValInt p ((indepCountTorus d p : ℤ) - 1)
  have hstep : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ v →
      padicValInt p ((indepCountTorus d (p ^ m) : ℤ) - 1) = v →
      padicValInt p ((indepCountTorus d (p ^ (m + 1)) : ℤ) - 1) = v := fun m hm hmv ihm ↦ by
    have hgt := hlt (m + 1) (by omega) hmv; rw [Nat.add_sub_cancel] at hgt
    exact padicValInt_indepCountTorus_succ_eq hp ihm
      ((padicValInt_dvd_iff (v + 1) _).mpr (Or.inr hgt))
  intro k hk1; rcases eq_or_ne k 1 with rfl | hkne1
  · intro _; rw [pow_one]
  · have hk2 : 2 ≤ k := by omega
    clear hk1 hkne1; induction k, hk2 using Nat.le_induction with
    | base => intro _; exact hstep 1 le_rfl hv2 (by rw [pow_one])
    | succ m hm ih => intro hmv; exact hstep m (by omega) hmv (ih (by omega))

end Papers.arxiv_2608_28332
