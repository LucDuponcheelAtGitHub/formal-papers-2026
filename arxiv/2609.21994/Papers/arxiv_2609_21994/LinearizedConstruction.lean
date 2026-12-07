module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Run Zheng, "Minimum distances of primitive narrow-sense BCH codes via good zero-sets",
arXiv:2609.21994 (v2), https://arxiv.org/abs/2609.21994v2. Original paper copyright (c) 2026 Run
Zheng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2609_21994.Defs

import Mathlib.FieldTheory.Separable
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# $p$-Linearized Polynomial Substitution for $\mathbb{F}_q$-Good Zero-Sets

This module formalizes the $p$-linearized polynomial substitution method from Section IV.1 (and
the Appendix) of Run Zheng, *"Minimum distances of primitive narrow-sense BCH codes via good
zero-sets"* (`arXiv:2609.21994v2`):

1. **Artin--Schreier complete splitting (`splits_X_pow_sub_X_sub_C`)**: if `K / ZMod p` is a
   finite field extension (`p` prime) and `Algebra.trace (ZMod p) K α = 0`, then
   `X ^ p - X - C α` splits completely over `K`.
2. **Single-step $p$-linearized preimage (`exists_isGoodZeroSet_pLinearizedPreimage`)**: if
   `A : Finset K` is an `F`-good zero-set whose `ZMod p`-span is a proper subspace of `K`, there
   exists `u ≠ 0` such that `A⁺ = {x ∈ K | x ^ p - u ^ (p - 1) * x ∈ A}` is an `F`-good
   zero-set with `A⁺.card = p * A.card` and `ZMod p`-span dimension `finrank + 1`.
3. **Iterated $p$-linearized enlargement (`exists_isGoodZeroSet_pLinearized_iterate`)**: iterating
   `u ≤ e * s - r` times inside `K / F` (`[F : ZMod p] = e`, `[K : F] = s`) yields an `F`-good
   zero-set `Au` of cardinality `p ^ u * A.card` and `ZMod p`-span dimension `finrank + u`.

## Main declarations

* `Papers.arxiv_2609_21994.splits_X_pow_sub_X_sub_C`: complete splitting of `X ^ p - X - C α`
  when `Algebra.trace (ZMod p) K α = 0`.
* `Papers.arxiv_2609_21994.exists_isGoodZeroSet_pLinearizedPreimage`: existence of `u ≠ 0`
  whose `x ↦ x ^ p - u ^ (p - 1) * x` preimage is an `F`-good zero-set of size `p * A.card` and
  `ZMod p`-span dimension `finrank + 1`.
* `Papers.arxiv_2609_21994.exists_isGoodZeroSet_pLinearized_iterate`: iterated `p`-linearized
  preimage enlargement yielding size `p ^ u * A.card` and `ZMod p`-span dimension `finrank + u`.

## Source correspondence

* `submission_version.tex` (`arXiv:2609.21994v2`):
  * Lemma 2: `splits_X_pow_sub_X_sub_C`.
  * Theorem 2: `exists_isGoodZeroSet_pLinearizedPreimage`.
  * Corollary 1: `exists_isGoodZeroSet_pLinearized_iterate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_21994

open Finset Polynomial

section PLinearized

/-- **Artin--Schreier splitting over finite extensions of prime fields**: for a prime `p`, a
finite field extension `K / ZMod p`, and `α : K` with `Algebra.trace (ZMod p) K α = 0`, the
polynomial `X ^ p - X - C α` splits completely over `K`. -/
theorem splits_X_pow_sub_X_sub_C {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] {α : K} (hα : Algebra.trace (ZMod p) K α = 0) :
    (X ^ p - X - C α : K[X]).Splits :=
  FiniteField.splits_X_pow_sub_X_sub_C_of_trace_eq_zero hα

private def pLinearizedMap (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra (ZMod p) K] (u : K) : K →ₗ[ZMod p] K where
  toFun x := x ^ p - u ^ (p - 1) * x
  map_add' x y := by
    have instChar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    rw [add_pow_char, mul_add]
    ring
  map_smul' a x := by
    have instChar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card]
    ring

private lemma ker_pLinearizedMap_eq_span {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] {u : K} (hu : u ≠ 0) :
    LinearMap.ker (pLinearizedMap p K u) = Submodule.span (ZMod p) ({u} : Set K) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change x ^ p - u ^ (p - 1) * x = 0 ↔ ∃ a : ZMod p, a • u = x
  constructor
  · intro hx
    have hpow : (x / u) ^ p = x / u := by
      have hx_eq : x ^ p = u ^ (p - 1) * x := sub_eq_zero.mp hx
      have hup : u ^ p = u ^ (p - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hp_pos]
      rw [div_pow, hx_eq, hup]
      have hup1 : u ^ (p - 1) ≠ 0 := pow_ne_zero _ hu
      field_simp [hu, hup1]
    rw [← Nat.card_zmod p,
      TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := ZMod p) (L := K)]
      at hpow
    obtain ⟨a, ha⟩ := hpow
    refine ⟨a, ?_⟩
    rw [Algebra.smul_def, ha, div_mul_cancel₀ _ hu]
  · rintro ⟨a, rfl⟩
    have hlin := (pLinearizedMap p K u).map_smul a u
    change (a • u) ^ p - u ^ (p - 1) * (a • u) = a • (u ^ p - u ^ (p - 1) * u) at hlin
    have hup : u ^ (p - 1) * u = u ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp_pos]
    rw [hlin, hup, sub_self, smul_zero]

private lemma exists_ne_zero_trace_mul_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Finite K] [Algebra (ZMod p) K] {V : Submodule (ZMod p) K} (hV : V ≠ ⊤) :
    ∃ c : K, c ≠ 0 ∧ ∀ x ∈ V, Algebra.trace (ZMod p) K (c * x) = 0 := by
  let Φ : K →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p) :=
    { toFun := fun c ↦
        { toFun := fun v ↦ Algebra.trace (ZMod p) K (c * v.1)
          map_add' := fun v₁ v₂ ↦ by simp [mul_add]
          map_smul' := fun a v ↦ by
            simp only [SetLike.val_smul, Algebra.mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' := fun c₁ c₂ ↦ by ext v; simp [add_mul]
      map_smul' := fun a c ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_mul_assoc, map_smul,
          LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hlt : Module.finrank (ZMod p) V < Module.finrank (ZMod p) K := by
    simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hV)
  have hcod : Module.finrank (ZMod p) (V →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) V := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hle : Module.finrank (ZMod p) (LinearMap.range Φ) ≤
      Module.finrank (ZMod p) (V →ₗ[ZMod p] ZMod p) := Submodule.finrank_le _
  have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker Φ) := by omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨c, hc0, fun x hx ↦ ?_⟩
  have h0 : Φ c = 0 := LinearMap.mem_ker.mp hc_mem
  exact DFunLike.congr_fun h0 ⟨x, hx⟩

private lemma pLinearized_fiber_props {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod p) K] {c u α : K} (hu : u ≠ 0) (hcu : c * u ^ p = 1)
    (htr : Algebra.trace (ZMod p) K (c * α) = 0) :
    let Q : K[X] := X ^ p - C (u ^ (p - 1)) * X - C α
    Q.Monic ∧ Q.natDegree = p ∧ Q.roots.Nodup ∧ Q.roots.toFinset.card = p ∧
      ∀ x : K, x ∈ Q.roots.toFinset ↔ x ^ p - u ^ (p - 1) * x = α := by
  intro Q
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have instChar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hnat_lt : ∀ a b : K, (C a * X + C b : K[X]).natDegree < (X ^ p : K[X]).natDegree := by
    intro a b
    rw [natDegree_X_pow]
    exact (natDegree_add_le _ _).trans_lt
      (max_lt_iff.mpr ⟨(natDegree_mul_le (p := C a) (q := X)).trans_lt
        (by rw [natDegree_C, natDegree_X]; omega), by simp [hp_pos]⟩)
  have hdeg_lt : ∀ a b : K, (C a * X + C b : K[X]).degree < (X ^ p : K[X]).degree :=
    fun a b ↦ degree_lt_degree (hnat_lt a b)
  have hQ_eq : Q = X ^ p - (C (u ^ (p - 1)) * X + C α) := by simp only [Q]; ring
  have hQ_monic : Q.Monic := by
    rw [hQ_eq]
    exact (monic_X_pow p).sub_of_left (hdeg_lt _ _)
  have hQ_deg : Q.natDegree = p := by
    rw [hQ_eq, natDegree_sub_eq_left_of_natDegree_lt (hnat_lt _ _), natDegree_X_pow]
  let R : K[X] := X ^ p - X - C (c * α)
  have hR_eq : R = X ^ p - (C (1 : K) * X + C (c * α)) := by
    simp only [R, C_1, one_mul]
    ring
  have hR_monic : R.Monic := by
    rw [hR_eq]
    exact (monic_X_pow p).sub_of_left (hdeg_lt _ _)
  have hR_deg : R.natDegree = p := by
    rw [hR_eq, natDegree_sub_eq_left_of_natDegree_lt (hnat_lt _ _), natDegree_X_pow]
  have hR_splits : R.Splits := splits_X_pow_sub_X_sub_C htr
  have hR_deriv : R.derivative = -1 := by
    simp only [R, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
      CharP.cast_eq_zero, C_0, zero_mul, sub_zero, zero_sub]
  have hR_sep : R.Separable := ⟨0, -1, by simp [hR_deriv]⟩
  have hR_card : R.roots.toFinset.card = p := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hR_sep), ← hR_splits.natDegree_eq_card_roots,
      hR_deg]
  have hQ_mem : ∀ x : K, x ∈ Q.roots.toFinset ↔ x ^ p - u ^ (p - 1) * x = α := fun x ↦ by
    rw [Multiset.mem_toFinset, mem_roots hQ_monic.ne_zero, IsRoot.def]
    simp only [Q, eval_sub, eval_pow, eval_X, eval_mul, eval_C, sub_eq_zero]
  have himg_sub : R.roots.toFinset.image (fun y : K ↦ u * y) ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hR_monic.ne_zero, IsRoot.def] at hy
    simp only [R, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
    rw [hQ_mem]
    have hup : u ^ (p - 1) * u = u ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp_pos]
    calc
      (u * y) ^ p - u ^ (p - 1) * (u * y)
          = u ^ p * y ^ p - (u ^ (p - 1) * u) * y := by ring
      _ = u ^ p * (y ^ p - y) := by rw [hup]; ring
      _ = u ^ p * (c * α) := by rw [hy]
      _ = (c * u ^ p) * α := by ring
      _ = α := by rw [hcu, one_mul]
  have hinj : Function.Injective (fun y : K ↦ u * y) := fun y₁ y₂ h ↦ mul_left_cancel₀ hu h
  have hle1 : p ≤ Q.roots.toFinset.card := by
    rw [← hR_card, ← Finset.card_image_of_injective R.roots.toFinset hinj]
    exact Finset.card_le_card himg_sub
  have hle2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
  have hle3 : Q.roots.card ≤ p := hQ_deg ▸ card_roots' Q
  have hQ_card_roots : Q.roots.card = p := le_antisymm hle3 (hle1.trans hle2)
  have hQ_card_fin : Q.roots.toFinset.card = p := le_antisymm (hle2.trans hle3) hle1
  have hQ_nodup : Q.roots.Nodup :=
    Multiset.dedup_eq_self.mp (Multiset.eq_of_le_of_card_le (Multiset.dedup_le Q.roots)
      (by simpa [Multiset.card_toFinset] using (hQ_card_roots.trans hQ_card_fin.symm).le))
  exact ⟨hQ_monic, hQ_deg, hQ_nodup, hQ_card_fin, hQ_mem⟩

/-- **$p$-Linearized polynomial substitution**: if `K / F` is a finite field extension of
characteristic `p` (`p` prime) and `A : Finset K` is an `F`-good zero-set whose `ZMod p`-linear
span is a proper subspace of `K`, then there exists `u : K` (`u ≠ 0`) such that the preimage
`A⁺ = {x : K | x ^ p - u ^ (p - 1) * x ∈ A}` is an `F`-good zero-set with `A⁺.card = p * A.card`
and `Module.finrank (ZMod p) (Submodule.span (ZMod p) (A⁺ : Set K)) =
Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set K)) + 1`. -/
theorem exists_isGoodZeroSet_pLinearizedPreimage {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    [Algebra (ZMod p) K]
    {A : Finset K} (hA : IsGoodZeroSet F A)
    (hspan : Submodule.span (ZMod p) (A : Set K) ≠ ⊤) :
    ∃ u : K, u ≠ 0 ∧
      let Aplus : Finset K := Finset.univ.filter fun x : K ↦ x ^ p - u ^ (p - 1) * x ∈ A
      IsGoodZeroSet F Aplus ∧ Aplus.card = p * A.card ∧
        Module.finrank (ZMod p) (Submodule.span (ZMod p) (Aplus : Set K)) =
          Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set K)) + 1 := by
  have instChar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  obtain ⟨c, hc0, htr⟩ := exists_ne_zero_trace_mul_eq_zero hspan
  have hsurj : Function.Surjective (frobenius K p) :=
    Finite.surjective_of_injective (frobenius K p).injective
  obtain ⟨u, hu_pow⟩ := hsurj c⁻¹
  change u ^ p = c⁻¹ at hu_pow
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hp_pos.ne'] at hu_pow
    exact inv_ne_zero hc0 hu_pow.symm
  have hcu : c * u ^ p = 1 := by rw [hu_pow, mul_inv_cancel₀ hc0]
  refine ⟨u, hu0, ?_⟩
  intro Aplus
  have hAplus_def : Aplus = Finset.univ.filter (fun x : K ↦ x ^ p - u ^ (p - 1) * x ∈ A) := rfl
  let Lpoly : K[X] := X ^ p - C (u ^ (p - 1)) * X
  let Q : K → K[X] := fun α ↦ Lpoly - C α
  have hQ : ∀ α ∈ A, (Q α).Monic ∧ (Q α).natDegree = p ∧ (Q α).roots.Nodup ∧
      (Q α).roots.toFinset.card = p ∧
      ∀ x : K, x ∈ (Q α).roots.toFinset ↔ x ^ p - u ^ (p - 1) * x = α := fun α hα ↦
    pLinearized_fiber_props hu0 hcu (htr α (Submodule.subset_span hα))
  have hAplus_eq : Aplus = A.biUnion fun α ↦ (Q α).roots.toFinset := by
    ext x
    rw [hAplus_def]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hx
      exact ⟨x ^ p - u ^ (p - 1) * x, hx, (hQ _ hx).2.2.2.2 x |>.mpr rfl⟩
    · rintro ⟨α, hα, hx⟩
      rw [(hQ α hα).2.2.2.2 x] at hx
      exact hx ▸ hα
  have hdisj : Set.PairwiseDisjoint (A : Set K) fun α ↦ (Q α).roots.toFinset := by
    intro α₁ hα₁ α₂ hα₂ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [(hQ α₁ hα₁).2.2.2.2 x] at hx₁
      rw [(hQ α₂ hα₂).2.2.2.2 x] at hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hcard : Aplus.card = p * A.card := by
    rw [hAplus_eq, Finset.card_biUnion hdisj]
    have hsum : ∑ α ∈ A, (Q α).roots.toFinset.card = ∑ _α ∈ A, p :=
      Finset.sum_congr rfl fun α hα ↦ (hQ α hα).2.2.2.1
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hPA_comp : Polynomial.vanishingPoly Aplus = (Polynomial.vanishingPoly A).comp Lpoly := by
    let Pcomp : K[X] := ∏ α ∈ A, Q α
    have hPcomp_monic : Pcomp.Monic := monic_prod_of_monic A Q fun α hα ↦ (hQ α hα).1
    have hPcomp_deg : Pcomp.natDegree = Aplus.card := by
      rw [natDegree_prod_of_monic A Q fun α hα ↦ (hQ α hα).1]
      have hsum : ∑ α ∈ A, (Q α).natDegree = ∑ _α ∈ A, p :=
        Finset.sum_congr rfl fun α hα ↦ (hQ α hα).2.1
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, hcard]
    have hPcomp_roots : ∀ x ∈ Aplus, Pcomp.eval x = 0 := by
      intro x hx
      rw [hAplus_eq, Finset.mem_biUnion] at hx
      obtain ⟨α, hα, hxα⟩ := hx
      have hev : (Q α).eval x = 0 := by
        rw [Multiset.mem_toFinset, mem_roots (hQ α hα).1.ne_zero, IsRoot.def] at hxα
        exact hxα
      simp only [Pcomp, eval_prod]
      exact Finset.prod_eq_zero hα hev
    rw [← Polynomial.vanishingPoly_eq_of_monic_of_roots hPcomp_monic hPcomp_deg hPcomp_roots,
      Polynomial.vanishingPoly_def, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    simp [Q]
  have hgood : IsGoodZeroSet F Aplus := by
    rcases hA with ⟨h0A, lam, hlam0, hderiv⟩
    have h0_mem : (0 : K) ∈ Aplus := by
      rw [hAplus_def]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_pow hp_pos.ne',
        mul_zero, sub_zero]
      exact h0A
    refine ⟨h0_mem, -u ^ (p - 1) * lam, mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hu0)) hlam0,
      fun x hx ↦ ?_⟩
    have hLx_mem : Lpoly.eval x ∈ A := by
      rw [hAplus_def] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simpa [Lpoly] using hx
    obtain ⟨c, hc0, hca⟩ := hderiv (Lpoly.eval x) hLx_mem
    refine ⟨c, hc0, ?_⟩
    have hL_deriv : Lpoly.derivative = -C (u ^ (p - 1)) := by
      simp only [Lpoly, derivative_sub, derivative_X_pow, derivative_mul, derivative_C, zero_mul,
        derivative_X, mul_one, zero_add, CharP.cast_eq_zero, C_0, zero_sub]
    rw [hPA_comp, Polynomial.derivative_comp, eval_mul, eval_comp, hL_deriv, eval_neg, eval_C,
      hca]
    ring
  have hdim : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Aplus : Set K)) =
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set K)) + 1 := by
    let L : K →ₗ[ZMod p] K := pLinearizedMap p K u
    have himg : Aplus.image L = A := by
      ext α
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hAplus_def] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx
      · intro hα
        have hpos : 0 < (Q α).roots.card := by
          rw [← Multiset.toFinset_card_of_nodup (hQ α hα).2.2.1, (hQ α hα).2.2.2.1]
          exact hp_pos
        obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        have hx' : x ∈ (Q α).roots.toFinset := Multiset.mem_toFinset.mpr hx
        have hx_eq : x ^ p - u ^ (p - 1) * x = α := ((hQ α hα).2.2.2.2 x).mp hx'
        refine ⟨x, ?_, hx_eq⟩
        rw [hAplus_def]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx_eq]
        exact hα
    let W : Submodule (ZMod p) K := Submodule.span (ZMod p) (Aplus : Set K)
    have hker_le : LinearMap.ker L ≤ W := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      change x ^ p - u ^ (p - 1) * x = 0 at hx
      have hxA : x ∈ Aplus := by
        rw [hAplus_def]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx]
        exact hA.zero_mem
      exact Submodule.subset_span hxA
    let LW : W →ₗ[ZMod p] K := L.domRestrict W
    have hrange : LinearMap.range LW = Submodule.span (ZMod p) (A : Set K) := by
      rw [LinearMap.range_domRestrict, Submodule.map_span, ← Finset.coe_image, himg]
    have hker_iso : LinearMap.ker LW ≃ₗ[ZMod p] LinearMap.ker L :=
      { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hker_le hx⟩, hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker LW) = 1 := by
      rw [hker_iso.finrank_eq, ker_pLinearizedMap_eq_span hu0, finrank_span_singleton hu0]
    have hrk := LinearMap.finrank_range_add_finrank_ker LW
    rw [hrange, hker_dim] at hrk
    exact hrk.symm
  exact ⟨hgood, hcard, hdim⟩

/-- **Iterated $p$-linearized polynomial substitution**: for a prime `p`, a finite extension `F`
of `ZMod p` of degree `e = Module.finrank (ZMod p) F`, a finite extension `K / F` of degree `s`,
and an `F`-good zero-set `A : Finset K` with
`Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set K)) ≤ r`, for every `u ≤ e * s - r`
there exists an `F`-good zero-set `Au : Finset K` with `Au.card = p ^ u * A.card` and
`Module.finrank (ZMod p) (Submodule.span (ZMod p) (Au : Set K)) =
Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set K)) + u`. -/
theorem exists_isGoodZeroSet_pLinearized_iterate {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Field K] [Finite K] [Algebra F K]
    [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {s : ℕ} (hs : Module.finrank F K = s)
    {A : Finset K} (hA : IsGoodZeroSet F A)
    {r : ℕ} (hr : Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set K)) ≤ r)
    {u : ℕ} (hu : u ≤ Module.finrank (ZMod p) F * s - r) :
    ∃ Au : Finset K, IsGoodZeroSet F Au ∧ Au.card = p ^ u * A.card ∧
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (Au : Set K)) =
        Module.finrank (ZMod p) (Submodule.span (ZMod p) (A : Set K)) + u := by
  have htower : IsScalarTower (ZMod p) F K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have hfinK : Module.finrank (ZMod p) K = Module.finrank (ZMod p) F * s := by
    rw [← hs, Module.finrank_mul_finrank (ZMod p) F K]
  induction u with
  | zero =>
    exact ⟨A, hA, by simp, by simp⟩
  | succ u ih =>
    let _ := Fintype.ofFinite K
    let _ := Classical.decEq K
    obtain ⟨Au, hAu, hAu_card, hAu_dim⟩ := ih (by omega)
    have hlt : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Au : Set K)) <
        Module.finrank (ZMod p) K := by
      rw [hAu_dim, hfinK]
      omega
    have hspan : Submodule.span (ZMod p) (Au : Set K) ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨v, _, hAu_plus, hAu_plus_card, hAu_plus_dim⟩ :=
      exists_isGoodZeroSet_pLinearizedPreimage hAu hspan
    refine ⟨_, hAu_plus, ?_, ?_⟩
    · rw [hAu_plus_card, hAu_card, pow_succ']
      ring
    · rw [hAu_plus_dim, hAu_dim]
      ring

end PLinearized

end Papers.arxiv_2609_21994
