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

public import Papers.arxiv_2605_11545.ReedMuller

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Pushforward Weight Lemma for Binary Reed–Muller Duals

This module proves `exists_rmDual_dist_lt_of_pushforward_lt`, the core coding-theoretic induction
underlying the Dinur–Guruswami multiplier codimension bound and the Khot–Saket correlation bound:
if $4 B^2 < 2^r$ and $2 B < 2^{r + 1}$, and every linear pushforward
$\pi_* f : \mathbb{F}_2^r \to \mathbb{F}_2$ of a function $f : \mathbb{F}_2^m \to \mathbb{F}_2$
has Hamming weight strictly less than $B$, then $f$ lies at Hamming distance strictly less than
$B$ from $\mathrm{RM}(r, m)^\perp$.
-/

public section

namespace Papers.arxiv_2605_11545

open Finset Submodule
open scoped BigOperators

private theorem add_self_fun {α : Type*} (x : α → ZMod 2) : x + x = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (x i)

private theorem card_eq_two_pow_finrank (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have h := Fintype.card_congr (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  simpa [Fintype.card_pi, ZMod.card] using h

/-- Helper: given a nonzero vector `v ∈ 𝔽₂^{m+1}`, there is a surjective linear map
`q : 𝔽₂^{m+1} → 𝔽₂^m` whose kernel is `span {v}`. -/
private theorem exists_quot_map_of_ne_zero {m : ℕ} {v : Fin (m + 1) → ZMod 2} (hv : v ≠ 0) :
    ∃ q : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2),
      Function.Surjective q ∧ ∀ x, q x = 0 ↔ x = 0 ∨ x = v := by
  classical
  let K : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2) := Submodule.span (ZMod 2) {v}
  have hKdim : Module.finrank (ZMod 2) K = 1 :=
    finrank_span_singleton hv
  let Q := (Fin (m + 1) → ZMod 2) ⧸ K
  have hQdim : Module.finrank (ZMod 2) Q = m := by
    have hrn := Submodule.finrank_quotient_add_finrank K
    have hdom : Module.finrank (ZMod 2) (Fin (m + 1) → ZMod 2) = m + 1 := by simp
    rw [hKdim, hdom] at hrn
    dsimp only [Q]
    omega
  let e : Q ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofFinrankEq Q (Fin m → ZMod 2) (by rw [hQdim]; simp)
  refine ⟨e.toLinearMap.comp K.mkQ, e.surjective.comp (Submodule.mkQ_surjective K), fun x => ?_⟩
  have hmk : K.mkQ x = 0 ↔ x ∈ K := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff e e.injective, hmk,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hval c with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- Helper: if `π₁` is surjective and `ker π₁ ≤ ker π₂`, then `π₂ = f ∘ π₁` for some linear `f`.
-/
private theorem exists_factor_of_ker_le {m₁ m₂ m₃ : ℕ}
    (π₁ : (Fin m₁ → ZMod 2) →ₗ[ZMod 2] (Fin m₂ → ZMod 2))
    (π₂ : (Fin m₁ → ZMod 2) →ₗ[ZMod 2] (Fin m₃ → ZMod 2))
    (hsurj : Function.Surjective π₁) (hker : LinearMap.ker π₁ ≤ LinearMap.ker π₂) :
    ∃ f : (Fin m₂ → ZMod 2) →ₗ[ZMod 2] (Fin m₃ → ZMod 2), f.comp π₁ = π₂ := by
  let q : ((Fin m₁ → ZMod 2) ⧸ LinearMap.ker π₁) →ₗ[ZMod 2] (Fin m₃ → ZMod 2) :=
    Submodule.liftQ (LinearMap.ker π₁) π₂ hker
  let e : ((Fin m₁ → ZMod 2) ⧸ LinearMap.ker π₁) ≃ₗ[ZMod 2] (Fin m₂ → ZMod 2) :=
    (π₁.quotKerEquivRange).trans (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hsurj))
  refine ⟨q.comp e.symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  have he : e ((LinearMap.ker π₁).mkQ x) = π₁ x := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← he, LinearEquiv.symm_apply_apply]
  rfl

/-- Helper: if for every basis vector `b i` of `𝔽₂^{m+1}`, the pushforward of `g` along the
quotient by `b i` lies in `rmDual m r`, then `g ∈ rmDual (m + 1) r`. -/
private theorem mem_rmDual_of_pushforward_basis {m r : ℕ} (hmr : r ≤ m)
    {g : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (b : Module.Basis (Fin (m + 1)) (ZMod 2) (Fin (m + 1) → ZMod 2))
    (hdir : ∀ i : Fin (m + 1), ∃ q : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2),
      (∀ x, q x = 0 ↔ x = 0 ∨ x = b i) ∧ pushforwardFun q g ∈ rmDual m r) :
    g ∈ rmDual (m + 1) r := by
  classical
  let Φ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    b.equivFun.symm
  let g' : (Fin (m + 1) → ZMod 2) → ZMod 2 := pullbackFun Φ.toLinearMap g
  have hΦ_std : ∀ i : Fin (m + 1), Φ (Pi.single i 1) = b i := by
    intro i
    apply b.equivFun.injective
    ext j
    simp [Φ, Pi.single_apply]
  have hcoord_dual : ∀ i : Fin (m + 1),
      let proj_i : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
        { toFun := fun x j => x (i.succAbove j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      pushforwardFun proj_i g' ∈ rmDual m r := by
    intro i proj_i
    obtain ⟨q, hqker, hqdual⟩ := hdir i
    have hker_proj : ∀ x, proj_i x = 0 ↔ x = 0 ∨ x = Pi.single i 1 := by
      intro x
      constructor
      · intro hx
        have hother : ∀ k : Fin (m + 1), k ≠ i → x k = 0 := by
          intro k hki
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          exact congrFun hx j
        rcases isBoolVec_zmod2 x i with h0 | h1
        · left; funext k
          by_cases hki : k = i
          · subst hki; exact h0
          · exact hother k hki
        · right; funext k
          by_cases hki : k = i
          · subst hki; simp [h1]
          · simp [hki, hother k hki]
      · rintro (rfl | rfl)
        · rfl
        · funext j; simp [proj_i, Fin.succAbove_ne]
    have hsurj_q : Function.Surjective (q.comp Φ.toLinearMap) := by
      have hker_q : LinearMap.ker q = Submodule.span (ZMod 2) {b i} := by
        ext x
        simp only [LinearMap.mem_ker, hqker, Submodule.mem_span_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
        · rintro ⟨c, rfl⟩
          have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases hval c with rfl | rfl <;> simp
      have hdim_k : Module.finrank (ZMod 2) (LinearMap.ker q) = 1 := by
        rw [hker_q]
        exact finrank_span_singleton (b.ne_zero i)
      have hrn := LinearMap.finrank_range_add_finrank_ker q
      have hdom : Module.finrank (ZMod 2) (Fin (m + 1) → ZMod 2) = m + 1 := by simp
      rw [hdim_k, hdom] at hrn
      have htop : LinearMap.range q = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simp; omega)
      exact (LinearMap.range_eq_top.1 htop).comp Φ.surjective
    have hker_le : LinearMap.ker (q.comp Φ.toLinearMap) ≤ LinearMap.ker proj_i := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, hqker] at hx
      rw [LinearMap.mem_ker, hker_proj]
      rcases hx with h0 | hbi
      · exact Or.inl (Φ.injective (by simpa using h0))
      · exact Or.inr (Φ.injective (by rw [hΦ_std i]; exact hbi))
    obtain ⟨f, hf⟩ := exists_factor_of_ker_le (q.comp Φ.toLinearMap) proj_i hsurj_q hker_le
    have hpf_eq : pushforwardFun (q.comp Φ.toLinearMap) g' = pushforwardFun q g := by
      rw [pushforwardFun_comp]
      congr 1
      funext y
      simp only [pushforwardFun_apply, g', pullbackFun_apply]
      rw [Finset.sum_eq_single (Φ.symm y)]
      · simp
      · intro x hx hne
        have hxy : Φ x = y := (Finset.mem_filter.1 hx).2
        exact False.elim (hne (by rw [← hxy, LinearEquiv.symm_apply_apply]))
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩))
    rw [← hf, pushforwardFun_comp, hpf_eq]
    exact pushforwardFun_mem_rmDual f hqdual
  -- Deduce `g' ∈ rmCode (m + 1) (m - r) = rmDual (m + 1) r` by checking monomial coefficients.
  have hg'_mem : g' ∈ rmCode (m + 1) (m - r) := by
    rw [mem_rmCode_iff]
    intro S hS
    by_contra hgt
    have hpos : 0 < S.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    let proj_i : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := fun x j => x (i.succAbove j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hpf_dual : pushforwardFun proj_i g' ∈ rmDual m r := hcoord_dual i
    have hpf_monom : ∀ T : Finset (Fin (m + 1)),
        pushforwardFun proj_i (rmMonom (m + 1) T) =
          if i ∈ T then
            rmMonom m ((T.erase i).preimage i.succAbove Fin.succAbove_right_injective.injOn)
          else 0 := by
      intro T
      funext y
      let y0 : Fin (m + 1) → ZMod 2 := i.insertNth 0 y
      let y1 : Fin (m + 1) → ZMod 2 := i.insertNth 1 y
      have hfib : Finset.univ.filter (fun x => proj_i x = y) = {y0, y1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hxy
          rcases isBoolVec_zmod2 x i with h0 | h1
          · left; funext k
            by_cases hki : k = i
            · subst hki; simp [y0, h0]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
              simpa [y0, proj_i] using (congrFun hxy j)
          · right; funext k
            by_cases hki : k = i
            · subst hki; simp [y1, h1]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
              simpa [y1, proj_i] using (congrFun hxy j)
        · rintro (rfl | rfl) <;> funext j <;> simp [proj_i, y0, y1]
      have hne01 : y0 ≠ y1 := fun h => by
        have := congrFun h i
        simp [y0, y1] at this
      simp only [pushforwardFun_apply, hfib, Finset.sum_pair hne01]
      by_cases hiT : i ∈ T
      · rw [ite_eq_left hiT]
        have hval0 : rmMonom (m + 1) T y0 = 0 :=
          Finset.prod_eq_zero hiT (by simp [y0])
        have hval1 : rmMonom (m + 1) T y1 =
            rmMonom m ((T.erase i).preimage i.succAbove
              Fin.succAbove_right_injective.injOn) y := by
          simp only [rmMonom_apply]
          rw [← Finset.mul_prod_erase T _ hiT]
          simp only [y1, Fin.insertNth_apply_same, one_mul]
          refine Finset.prod_bij
            (fun k hk => (Fin.exists_succAbove_eq (Finset.mem_erase.1 hk).1).choose)
            ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_preimage,
              (Fin.exists_succAbove_eq (Finset.mem_erase.1 hk).1).choose_spec]
            exact hk
          · intro k₁ hk₁ k₂ hk₂ h
            have h1 := (Fin.exists_succAbove_eq (Finset.mem_erase.1 hk₁).1).choose_spec
            have h2 := (Fin.exists_succAbove_eq (Finset.mem_erase.1 hk₂).1).choose_spec
            rw [← h1, ← h2, h]
          · intro j hj
            refine ⟨i.succAbove j, Finset.mem_preimage.1 hj, ?_⟩
            exact Fin.succAbove_right_injective
              (Fin.exists_succAbove_eq
                (Finset.mem_erase.1 (Finset.mem_preimage.1 hj)).1).choose_spec
          · intro k hk
            have hspec := (Fin.exists_succAbove_eq (Finset.mem_erase.1 hk).1).choose_spec
            conv_lhs => rw [← hspec]
            simp
        rw [hval0, zero_add, hval1]
      · rw [ite_eq_right hiT]
        have heq : rmMonom (m + 1) T y0 = rmMonom (m + 1) T y1 := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hki : k ≠ i := fun h => hiT (h ▸ hk)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp [y0, y1]
        rw [heq]
        have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
        exact h2 _
    have hpf_lin : pushforwardFun proj_i g' =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (m + 1)) => i ∈ T),
          (rmMonomBasis (m + 1)).repr g' T •
            rmMonom m ((T.erase i).preimage i.succAbove Fin.succAbove_right_injective.injOn) := by
      have hrepr := (rmMonomBasis (m + 1)).sum_repr g'
      conv_lhs => rw [← hrepr]
      have hpf_sum : ∀ s : Finset (Finset (Fin (m + 1))),
          pushforwardFun proj_i
            (∑ T ∈ s, (rmMonomBasis (m + 1)).repr g' T • rmMonom (m + 1) T) =
          ∑ T ∈ s, (rmMonomBasis (m + 1)).repr g' T •
            pushforwardFun proj_i (rmMonom (m + 1) T) := by
        intro s
        induction s using Finset.induction_on with
        | empty => funext y; simp [pushforwardFun_apply]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, pushforwardFun_add, ih, Finset.sum_insert ha]
          congr 1
          funext y
          simp [pushforwardFun_apply, Finset.mul_sum]
      simp only [rmMonomBasis_apply]
      rw [hpf_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hpf_monom T]
      split_ifs <;> simp
    let S' : Finset (Fin m) :=
      (S.erase i).preimage i.succAbove Fin.succAbove_right_injective.injOn
    have hS'_card : S'.card = S.card - 1 := by
      have himg : S'.image i.succAbove = S.erase i := by
        ext k
        simp only [S', Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 hk).1
          exact ⟨j, hk, rfl⟩
      rw [← Finset.card_image_of_injective S' Fin.succAbove_right_injective, himg,
        Finset.card_erase_of_mem hi]
    have hcoeff_S' : (rmMonomBasis m).repr (pushforwardFun proj_i g') S' =
        (rmMonomBasis (m + 1)).repr g' S := by
      change (Finsupp.lapply (R := ZMod 2) S')
        ((rmMonomBasis m).repr (pushforwardFun proj_i g')) = _
      rw [hpf_lin, map_sum, map_sum]
      rw [Finset.sum_eq_single S]
      · rw [map_smul, map_smul, smul_eq_mul, ← rmMonomBasis_apply, Module.Basis.repr_self]
        change ((rmMonomBasis (m + 1)).repr g') S * Finsupp.single S' (1 : ZMod 2) S' = _
        simp
      · intro T hT hTS
        rw [map_smul, map_smul, smul_eq_mul, ← rmMonomBasis_apply, Module.Basis.repr_self]
        have hne : (T.erase i).preimage i.succAbove Fin.succAbove_right_injective.injOn ≠ S' := by
          intro heq
          have h1 := congrArg (Finset.image i.succAbove) heq
          have himgT : ((T.erase i).preimage i.succAbove
              Fin.succAbove_right_injective.injOn).image i.succAbove = T.erase i := by
            ext k; simp only [Finset.mem_image, Finset.mem_preimage]
            exact ⟨fun ⟨j, hj, hjk⟩ => hjk ▸ hj, fun hk =>
              let ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 hk).1
              ⟨j, hj.symm ▸ hk, hj⟩⟩
          have himgS : S'.image i.succAbove = S.erase i := by
            ext k; simp only [S', Finset.mem_image, Finset.mem_preimage]
            exact ⟨fun ⟨j, hj, hjk⟩ => hjk ▸ hj, fun hk =>
              let ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 hk).1
              ⟨j, hj.symm ▸ hk, hj⟩⟩
          rw [himgT, himgS] at h1
          have hiT : i ∈ T := (Finset.mem_filter.1 hT).2
          apply hTS
          rw [← Finset.insert_erase hiT, ← Finset.insert_erase hi, h1]
        change ((rmMonomBasis (m + 1)).repr g') T *
          Finsupp.single ((T.erase i).preimage i.succAbove
            Fin.succAbove_right_injective.injOn) (1 : ZMod 2) S' = 0
        rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
    by_cases hrm_lt : r < m
    · rw [rmDual_eq_rmCode hrm_lt, mem_rmCode_iff] at hpf_dual
      have hle := hpf_dual S' (by rw [hcoeff_S']; exact hS)
      omega
    · rw [rmDual_eq_bot (by omega), Submodule.mem_bot] at hpf_dual
      rw [hpf_dual, map_zero, Finsupp.zero_apply] at hcoeff_S'
      exact hS hcoeff_S'.symm
  have hg'_dual : g' ∈ rmDual (m + 1) r := by
    rw [rmDual_eq_rmCode (by omega), show m + 1 - r - 1 = m - r by omega]
    exact hg'_mem
  rw [mem_rmDual]
  intro q hq
  have heq : dotProdFun g q = dotProdFun g' (pullbackFun Φ.toLinearMap q) := by
    simp only [dotProdFun_eq_sum, g', pullbackFun_apply]
    exact (Equiv.sum_comp Φ.toEquiv fun x => g x * q x).symm
  rw [heq]
  exact mem_rmDual.1 hg'_dual (pullbackFun Φ.toLinearMap q)
    (pullbackFun_mem_rmCode Φ.toLinearMap hq)

/-- **Pushforward Weight Lemma**: if $4 B^2 < 2^r$ and $2 B < 2^{r + 1}$, and every linear
pushforward $\pi_* f : \mathbb{F}_2^r \to \mathbb{F}_2$ of $f : \mathbb{F}_2^m \to \mathbb{F}_2$
has Hamming weight strictly less than $B$, then $f$ is at Hamming distance strictly less than $B$
from $\mathrm{RM}(r, m)^\perp$. -/
theorem exists_rmDual_dist_lt_of_pushforward_lt {r B : ℕ}
    (hB2 : 4 * B ^ 2 < 2 ^ r) (hB1 : 2 * B < 2 ^ (r + 1)) :
    ∀ {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2),
      (∀ π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2),
        hammingWeight (pushforwardFun π f) < B) →
      ∃ p ∈ rmDual m r, hammingWeight (f + p) < B
  | m, f, hpush => by
    classical
    by_cases hmr : m ≤ r
    · let ι : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
        { toFun := fun x j => if h : j.val < m then x ⟨j.val, h⟩ else 0
          map_add' := fun x y => by funext j; dsimp; split_ifs <;> simp
          map_smul' := fun c x => by funext j; dsimp; split_ifs <;> simp }
      have hinj : Function.Injective ι := by
        intro x y hxy
        funext i
        have hi : i.val < r := lt_of_lt_of_le i.isLt hmr
        have := congrFun hxy ⟨i.val, hi⟩
        simpa [ι, i.isLt] using this
      have hwt : hammingWeight (pushforwardFun ι f) = hammingWeight f := by
        refine Finset.card_bij (fun y hy => ?_) ?_ ?_ ?_
        · have hne := (Finset.mem_filter.1 hy).2
          simp only [pushforwardFun_apply] at hne
          exact (Finset.exists_ne_zero_of_sum_ne_zero hne).choose
        · intro y hy
          have hne := (Finset.mem_filter.1 hy).2
          simp only [pushforwardFun_apply] at hne
          have hspec := (Finset.exists_ne_zero_of_sum_ne_zero hne).choose_spec
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hspec.2⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          have hne₁ := (Finset.mem_filter.1 hy₁).2
          have hne₂ := (Finset.mem_filter.1 hy₂).2
          simp only [pushforwardFun_apply] at hne₁ hne₂
          have h1 := (Finset.mem_filter.1
            (Finset.exists_ne_zero_of_sum_ne_zero hne₁).choose_spec.1).2
          have h2 := (Finset.mem_filter.1
            (Finset.exists_ne_zero_of_sum_ne_zero hne₂).choose_spec.1).2
          rw [← h1, ← h2, heq]
        · intro x hx
          refine ⟨ι x, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hfib : Finset.univ.filter (fun z => ι z = ι x) = {x} := by
              ext z; simp [hinj.eq_iff]
            simp only [pushforwardFun_apply, hfib, Finset.sum_singleton]
            exact (Finset.mem_filter.1 hx).2
          · have hne : pushforwardFun ι f (ι x) ≠ 0 := by
              have hfib : Finset.univ.filter (fun z => ι z = ι x) = {x} := by
                ext z; simp [hinj.eq_iff]
              simp only [pushforwardFun_apply, hfib, Finset.sum_singleton]
              exact (Finset.mem_filter.1 hx).2
            have h1 := (Finset.mem_filter.1
              (Finset.exists_ne_zero_of_sum_ne_zero hne).choose_spec.1).2
            exact hinj h1
      exact ⟨0, Submodule.zero_mem _, by simpa [hwt] using hpush ι⟩
    · cases m with
      | zero => omega
      | succ m' =>
        have hm'r : r ≤ m' := by omega
        have hstep : ∀ v : Fin (m' + 1) → ZMod 2, v ≠ 0 →
            ∃ q : (Fin (m' + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2),
              Function.Surjective q ∧ (∀ x, q x = 0 ↔ x = 0 ∨ x = v) ∧
              ∃ E : Finset (Fin m' → ZMod 2), E.card < B ∧
                pushforwardFun q f + finsetInd E ∈ rmDual m' r := by
          intro v hv
          obtain ⟨q, hsurj, hker⟩ := exists_quot_map_of_ne_zero hv
          have ih := exists_rmDual_dist_lt_of_pushforward_lt hB2 hB1 (m := m')
            (pushforwardFun q f) (fun π => by
              rw [← pushforwardFun_comp]
              exact hpush (π.comp q))
          obtain ⟨p, hp, hwt⟩ := ih
          let E : Finset (Fin m' → ZMod 2) :=
            Finset.univ.filter fun y => (pushforwardFun q f + p) y ≠ 0
          have hEcard : E.card < B := hwt
          have hEeq : pushforwardFun q f + finsetInd E = p := by
            have h1 : finsetInd E = pushforwardFun q f + p := finsetInd_support _
            rw [h1, ← add_assoc, hammingWeight_add_self, zero_add]
          exact ⟨q, hsurj, hker, E, hEcard, hEeq ▸ hp⟩
        let nz := {v : Fin (m' + 1) → ZMod 2 // v ≠ 0}
        let qv : nz → ((Fin (m' + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2)) :=
          fun v => (hstep v.1 v.2).choose
        have hqv_surj : ∀ v : nz, Function.Surjective (qv v) :=
          fun v => (hstep v.1 v.2).choose_spec.1
        have hqv_ker : ∀ v : nz, ∀ x, qv v x = 0 ↔ x = 0 ∨ x = v.1 :=
          fun v => (hstep v.1 v.2).choose_spec.2.1
        let Ev : nz → Finset (Fin m' → ZMod 2) :=
          fun v => (hstep v.1 v.2).choose_spec.2.2.choose
        have hEv_card : ∀ v : nz, (Ev v).card < B :=
          fun v => (hstep v.1 v.2).choose_spec.2.2.choose_spec.1
        have hEv_dual : ∀ v : nz, pushforwardFun (qv v) f + finsetInd (Ev v) ∈ rmDual m' r :=
          fun v => (hstep v.1 v.2).choose_spec.2.2.choose_spec.2
        have hcompat : ∀ (v w : nz) {m'' : ℕ}
            (rw_ : (Fin m' → ZMod 2) →ₗ[ZMod 2] (Fin m'' → ZMod 2))
            (rv_ : (Fin m' → ZMod 2) →ₗ[ZMod 2] (Fin m'' → ZMod 2)),
            rw_.comp (qv v) = rv_.comp (qv w) →
            pushforwardFun rw_ (finsetInd (Ev v)) = pushforwardFun rv_ (finsetInd (Ev w)) := by
          intro v w m'' rw_ rv_ hcomp
          have h1 : pushforwardFun rw_ (pushforwardFun (qv v) f + finsetInd (Ev v)) ∈
              rmDual m'' r := pushforwardFun_mem_rmDual rw_ (hEv_dual v)
          have h2 : pushforwardFun rv_ (pushforwardFun (qv w) f + finsetInd (Ev w)) ∈
              rmDual m'' r := pushforwardFun_mem_rmDual rv_ (hEv_dual w)
          have hsum := Submodule.add_mem _ h1 h2
          rw [pushforwardFun_add, pushforwardFun_add, ← pushforwardFun_comp,
            ← pushforwardFun_comp, hcomp] at hsum
          have hcancel :
              (pushforwardFun (rv_.comp (qv w)) f + pushforwardFun rw_ (finsetInd (Ev v))) +
              (pushforwardFun (rv_.comp (qv w)) f + pushforwardFun rv_ (finsetInd (Ev w))) =
              pushforwardFun rw_ (finsetInd (Ev v)) + pushforwardFun rv_ (finsetInd (Ev w)) := by
            funext z
            have hz : ∀ a b c : ZMod 2, (a + b) + (a + c) = b + c := by decide
            exact hz _ _ _
          rw [hcancel] at hsum
          have hwt : hammingWeight (pushforwardFun rw_ (finsetInd (Ev v)) +
              pushforwardFun rv_ (finsetInd (Ev w))) < 2 ^ (r + 1) := by
            calc hammingWeight (pushforwardFun rw_ (finsetInd (Ev v)) +
                  pushforwardFun rv_ (finsetInd (Ev w)))
                ≤ hammingWeight (pushforwardFun rw_ (finsetInd (Ev v))) +
                  hammingWeight (pushforwardFun rv_ (finsetInd (Ev w))) := hammingWeight_add_le _ _
              _ ≤ hammingWeight (finsetInd (Ev v)) + hammingWeight (finsetInd (Ev w)) :=
                  Nat.add_le_add (hammingWeight_pushforward_le _ _)
                    (hammingWeight_pushforward_le _ _)
              _ = (Ev v).card + (Ev w).card := by
                  rw [hammingWeight_finsetInd, hammingWeight_finsetInd]
              _ < 2 * B := by have := hEv_card v; have := hEv_card w; omega
              _ < 2 ^ (r + 1) := hB1
          have hzero : pushforwardFun rw_ (finsetInd (Ev v)) +
              pushforwardFun rv_ (finsetInd (Ev w)) = 0 := by
            by_contra hne
            have hge := two_pow_succ_le_hammingWeight_of_mem_rmDual hsum hne
            omega
          have := congrArg (· + pushforwardFun rv_ (finsetInd (Ev w))) hzero
          simpa [add_assoc, hammingWeight_add_self] using this
        by_cases hB0 : B = 0
        · exfalso
          subst hB0
          exact Nat.not_lt_zero _ (hpush 0)
        have hBpos : 1 ≤ B := Nat.pos_of_ne_zero hB0
        have hrpos : 1 ≤ r := by
          by_contra hr0
          have hr0' : r = 0 := by omega
          rw [hr0', pow_zero] at hB2
          nlinarith
        have hm'pos : 1 ≤ m' := hrpos.trans hm'r
        have hnz_ne : (Finset.univ : Finset nz).Nonempty := by
          refine ⟨⟨Pi.single 0 1, fun h => ?_⟩, Finset.mem_univ _⟩
          have := congrFun h 0
          simp at this
        obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset nz)
          (fun v => (Ev v).card) hnz_ne
        set t := (Ev v₀).card with ht_def
        have htB : t < B := hEv_card v₀
        by_cases ht0 : t = 0
        · refine ⟨f, ?_, by rw [hammingWeight_add_self, hammingWeight_eq_zero_iff.2 rfl]; omega⟩
          refine mem_rmDual_of_pushforward_basis hm'r (Pi.basisFun (ZMod 2) (Fin (m' + 1)))
            fun i => ?_
          let vi : nz := ⟨Pi.single i 1, fun h => by
            have := congrFun h i; simp at this⟩
          have hEvi : Ev vi = ∅ := Finset.card_eq_zero.1 (by
            have := hv₀_max vi (Finset.mem_univ vi); omega)
          have hdual := hEv_dual vi
          rw [hEvi] at hdual
          have hind0 : finsetInd (∅ : Finset (Fin m' → ZMod 2)) = 0 := by
            funext y; simp [finsetInd_apply]
          rw [hind0, add_zero] at hdual
          exact ⟨qv vi, fun x => by simpa [vi, Pi.basisFun_apply] using hqv_ker vi x, hdual⟩
        have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht0
        let U : Finset (Fin (m' + 1) → ZMod 2) := Finset.univ.filter fun x => qv v₀ x ∈ Ev v₀
        have hU_card : U.card = 2 * t := by
          have hfib : ∀ y ∈ Ev v₀,
              (Finset.univ.filter fun x => qv v₀ x = y).card = 2 := by
            intro y _
            obtain ⟨x₀, rfl⟩ := hqv_surj v₀ y
            have hset : Finset.univ.filter (fun x => qv v₀ x = qv v₀ x₀) = {x₀, x₀ + v₀.1} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              have hsub : qv v₀ x = qv v₀ x₀ ↔ qv v₀ (x + x₀) = 0 := by
                rw [map_add]
                constructor
                · intro h; rw [h]; exact add_self_fun _
                · intro h
                  have := congrArg (· + qv v₀ x₀) h
                  simpa [add_assoc, add_self_fun] using this
              rw [hsub, hqv_ker v₀]
              constructor
              · rintro (h0 | hv)
                · left
                  have := congrArg (· + x₀) h0
                  simpa [add_assoc, add_self_fun] using this
                · right
                  funext j
                  have hj := congrFun hv j
                  have h2 : ∀ a b c : ZMod 2, a + b = c → a = b + c := by decide
                  exact h2 _ _ _ hj
              · rintro (rfl | rfl)
                · exact Or.inl (add_self_fun _)
                · right
                  funext j
                  have hz : ∀ a b : ZMod 2, (a + b) + a = b := by decide
                  exact hz _ _
            rw [hset, Finset.card_pair]
            intro heq
            have := congrArg (· + x₀) heq
            have hv0 : v₀.1 = 0 := by
              funext j
              have hz := congrFun this j
              have h2 : ∀ a b : ZMod 2, a + a = a + b + a → b = 0 := by decide
              exact h2 (x₀ j) (v₀.1 j) hz
            exact v₀.2 hv0
          calc U.card
              = ∑ y ∈ Ev v₀, (Finset.univ.filter fun x => qv v₀ x = y).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext x; simp [U]
                · intro y₁ _ y₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]
                  intro x h1 h2
                  exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
            _ = ∑ _ ∈ Ev v₀, 2 := Finset.sum_congr rfl hfib
            _ = 2 * t := by simp [ht_def, mul_comm]
        let ΔU : Finset (Fin (m' + 1) → ZMod 2) := (U ×ˢ U).image fun p => p.1 + p.2
        have hΔU_card : ΔU.card ≤ 2 * t ^ 2 := by
          have hsub : ΔU ⊆ insert 0 ((U.powersetCard 2).image fun s => ∑ x ∈ s, x) := by
            intro d hd
            rcases Finset.mem_image.1 hd with ⟨⟨x, y⟩, hxy, rfl⟩
            obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
            by_cases heq : x = y
            · subst heq
              dsimp only
              rw [add_self_fun]
              exact Finset.mem_insert_self 0 _
            · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨{x, y}, ?_, ?_⟩)
              · rw [Finset.mem_powersetCard]
                exact ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy),
                  Finset.card_pair heq⟩
              · exact Finset.sum_pair heq
          have hle1 : ΔU.card ≤ 1 + (U.powersetCard 2).card := by
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_insert_le 0 ((U.powersetCard 2).image fun s => ∑ x ∈ s, x)
            have h3 : ((U.powersetCard 2).image fun s => ∑ x ∈ s, x).card ≤
                (U.powersetCard 2).card := Finset.card_image_le
            omega
          rw [Finset.card_powersetCard, hU_card, Nat.choose_two_right] at hle1
          have hdiv : 2 * t * (2 * t - 1) / 2 = t * (2 * t - 1) := by
            rw [mul_assoc, Nat.mul_div_right _ (by omega)]
          rw [hdiv] at hle1
          have h2 : 1 + t * (2 * t - 1) ≤ 2 * t ^ 2 := by
            have h2t : 1 ≤ 2 * t := by omega
            zify [h2t]
            nlinarith
          exact hle1.trans h2
        have h0_mem_ΔU : (0 : Fin (m' + 1) → ZMod 2) ∈ ΔU := by
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 htpos
          obtain ⟨x₀, hx₀⟩ := hqv_surj v₀ y₀
          have hx₀U : x₀ ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀.symm ▸ hy₀⟩
          exact Finset.mem_image.2 ⟨(x₀, x₀), Finset.mem_product.2 ⟨hx₀U, hx₀U⟩,
            add_self_fun x₀⟩
        have hv₀_mem_ΔU : v₀.1 ∈ ΔU := by
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 htpos
          obtain ⟨x₀, hx₀⟩ := hqv_surj v₀ y₀
          have hx₀U : x₀ ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀.symm ▸ hy₀⟩
          have hx₁U : x₀ + v₀.1 ∈ U := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [map_add, (hqv_ker v₀ v₀.1).2 (Or.inr rfl), add_zero, hx₀]
            exact hy₀
          refine Finset.mem_image.2 ⟨(x₀, x₀ + v₀.1), Finset.mem_product.2 ⟨hx₀U, hx₁U⟩, ?_⟩
          funext j
          have hz : ∀ a b : ZMod 2, a + (a + b) = b := by decide
          exact hz _ _
        have hlift : ∀ (w : Fin (m' + 1) → ZMod 2) (hw : w ∉ ΔU),
            let wn : nz := ⟨w, fun h => hw (h ▸ h0_mem_ΔU)⟩
            ∃ E : Finset (Fin (m' + 1) → ZMod 2),
              E ⊆ U ∧ E.card = t ∧
              pushforwardFun (qv v₀) (finsetInd E) = finsetInd (Ev v₀) ∧
              pushforwardFun (qv wn) (finsetInd E) = finsetInd (Ev wn) := by
          intro w hw wn
          have hw_ne_v0 : w ≠ v₀.1 := fun h => hw (h ▸ hv₀_mem_ΔU)
          have hqvw_ne : qv v₀ w ≠ 0 := by
            intro h0
            rcases (hqv_ker v₀ w).1 h0 with h | h
            · exact wn.2 h
            · exact hw_ne_v0 h
          obtain ⟨m'', hm''⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm'pos)
          subst hm''
          obtain ⟨rw2, _, hrw2_ker⟩ := exists_quot_map_of_ne_zero hqvw_ne
          have hker_vw : ∀ x, (rw2.comp (qv v₀)) x = 0 ↔
              x = 0 ∨ x = v₀.1 ∨ x = w ∨ x = v₀.1 + w := by
            intro x
            rw [LinearMap.comp_apply, hrw2_ker, hqv_ker v₀]
            constructor
            · rintro (h | h)
              · rcases h with rfl | rfl <;> simp
              · have hsub : qv v₀ (x + w) = 0 := by
                  rw [map_add, h]; exact add_self_fun _
                rcases (hqv_ker v₀ _).1 hsub with h0 | hv
                · right; right; left
                  have := congrArg (· + w) h0
                  simpa [add_assoc, add_self_fun] using this
                · right; right; right
                  have := congrArg (· + w) hv
                  simpa [add_assoc, add_self_fun] using this
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr rfl
              · right; rw [map_add, (hqv_ker v₀ v₀.1).2 (Or.inr rfl), zero_add]
          have hker_le : LinearMap.ker (qv wn) ≤ LinearMap.ker (rw2.comp (qv v₀)) := by
            intro x hx
            rw [LinearMap.mem_ker, hqv_ker wn] at hx
            rw [LinearMap.mem_ker, hker_vw]
            rcases hx with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
          obtain ⟨rv2, hrv2⟩ := exists_factor_of_ker_le (qv wn) (rw2.comp (qv v₀))
            (hqv_surj wn) hker_le
          have hcomp_eq := hcompat v₀ wn rw2 rv2 hrv2.symm
          have hrw2_inj : Set.InjOn rw2 (Ev v₀ : Set _) := by
            intro y₁ hy₁ y₂ hy₂ heq
            by_contra hne
            obtain ⟨x₁, rfl⟩ := hqv_surj v₀ y₁
            obtain ⟨x₂, rfl⟩ := hqv_surj v₀ y₂
            have hx₁U : x₁ ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy₁⟩
            have hx₂U : x₂ ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy₂⟩
            have h0 : rw2 (qv v₀ (x₁ + x₂)) = 0 := by
              rw [map_add, map_add, heq]; exact add_self_fun _
            rcases (hker_vw (x₁ + x₂)).1 h0 with h | h | h | h
            · have : x₁ = x₂ := by
                have := congrArg (· + x₂) h
                simpa [add_assoc, add_self_fun] using this
              exact hne (congrArg (qv v₀) this)
            · apply hne
              have : x₁ = x₂ + v₀.1 := by
                funext j
                have hj := congrFun h j
                have h2 : ∀ a b c : ZMod 2, a + b = c → a = b + c := by decide
                exact h2 _ _ _ hj
              rw [this, map_add, (hqv_ker v₀ v₀.1).2 (Or.inr rfl), add_zero]
            · exact hw (Finset.mem_image.2 ⟨(x₁, x₂), Finset.mem_product.2 ⟨hx₁U, hx₂U⟩, h⟩)
            · have hx₂'U : x₂ + v₀.1 ∈ U := by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [map_add, (hqv_ker v₀ v₀.1).2 (Or.inr rfl), add_zero]
                exact hy₂
              refine hw (Finset.mem_image.2
                ⟨(x₁, x₂ + v₀.1), Finset.mem_product.2 ⟨hx₁U, hx₂'U⟩, ?_⟩)
              funext j
              have hj := congrFun h j
              have hz : ∀ a b c d : ZMod 2, a + b = c + d → a + (b + c) = d := by decide
              exact hz _ _ _ _ hj
          have hpf_rw2 : pushforwardFun rw2 (finsetInd (Ev v₀)) =
              finsetInd ((Ev v₀).image rw2) := by
            funext z
            simp only [pushforwardFun_apply, finsetInd_apply]
            by_cases hz : z ∈ (Ev v₀).image rw2
            · rw [ite_eq_left hz]
              rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
              rw [Finset.sum_eq_single y]
              · simp [hy]
              · intro y' hy' hy'ne
                have hy'eq : rw2 y' = rw2 y := (Finset.mem_filter.1 hy').2
                by_cases hy'E : y' ∈ Ev v₀
                · exact False.elim (hy'ne (hrw2_inj hy'E hy hy'eq))
                · simp [hy'E]
              · intro hnot
                exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
            · rw [ite_eq_right hz]
              refine Finset.sum_eq_zero fun y hy => ?_
              have hyeq : rw2 y = z := (Finset.mem_filter.1 hy).2
              have hnot : y ∉ Ev v₀ := fun hyE => hz (Finset.mem_image.2 ⟨y, hyE, hyeq⟩)
              simp [hnot]
          have hwt_img : hammingWeight (pushforwardFun rv2 (finsetInd (Ev wn))) = t := by
            rw [← hcomp_eq, hpf_rw2, hammingWeight_finsetInd,
              Finset.card_image_of_injOn hrw2_inj]
          have hEvw_card : (Ev wn).card = t := by
            have hle : (Ev wn).card ≤ t := hv₀_max wn (Finset.mem_univ wn)
            have hge : t ≤ (Ev wn).card := by
              rw [← hwt_img, ← hammingWeight_finsetInd (Ev wn)]
              exact hammingWeight_pushforward_le rv2 (finsetInd (Ev wn))
            omega
          have himg_eq : (Ev wn).image rv2 = (Ev v₀).image rw2 := by
            have hsub : (Ev v₀).image rw2 ⊆ (Ev wn).image rv2 := by
              intro z hz
              have h1 : pushforwardFun rv2 (finsetInd (Ev wn)) z = 1 := by
                rw [← hcomp_eq, hpf_rw2, finsetInd_apply, ite_eq_left hz]
              simp only [pushforwardFun_apply] at h1
              obtain ⟨y, hy, hy1⟩ := Finset.exists_ne_zero_of_sum_ne_zero
                (by rw [h1]; decide)
              have hyE : y ∈ Ev wn := by
                by_contra hnot; simp [finsetInd_apply, hnot] at hy1
              exact Finset.mem_image.2 ⟨y, hyE, (Finset.mem_filter.1 hy).2⟩
            have hcard1 : ((Ev v₀).image rw2).card = t := Finset.card_image_of_injOn hrw2_inj
            have hcard2 : ((Ev wn).image rv2).card ≤ t :=
              Finset.card_image_le.trans hEvw_card.le
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hrv2_inj : Set.InjOn rv2 (Ev wn : Set _) := by
            have hcard : ((Ev wn).image rv2).card = (Ev wn).card := by
              rw [himg_eq, Finset.card_image_of_injOn hrw2_inj, hEvw_card]
            exact Finset.injOn_of_card_image_eq hcard
          let E : Finset (Fin (m'' + 1 + 1) → ZMod 2) := U.filter fun x => qv wn x ∈ Ev wn
          have hE_sub : E ⊆ U := Finset.filter_subset _ _
          have hqv0_bij : ∀ y ∈ Ev v₀, ∃! x ∈ E, qv v₀ x = y := by
            intro y hy
            have hzy : rw2 y ∈ (Ev wn).image rv2 := by
              rw [himg_eq]; exact Finset.mem_image.2 ⟨y, hy, rfl⟩
            rcases Finset.mem_image.1 hzy with ⟨z, hz, hrz⟩
            obtain ⟨a, ha⟩ := hqv_surj v₀ y
            obtain ⟨b, hb⟩ := hqv_surj wn z
            have hsame : rw2 (qv v₀ (a + b)) = 0 := by
              rw [map_add, map_add, ha, ← hrz, ← hb]
              have hbw : rw2 (qv v₀ b) = rv2 (qv wn b) :=
                (LinearMap.congr_fun hrv2 b).symm
              rw [hbw, add_self_fun]
            have hex : ∃ x, qv v₀ x = y ∧ qv wn x = z := by
              rcases (hker_vw (a + b)).1 hsame with h | h | h | h
              · refine ⟨a, ha, ?_⟩
                have hab : a = b := by
                  have := congrArg (· + b) h
                  simpa [add_assoc, add_self_fun] using this
                rw [hab, hb]
              · refine ⟨b, ?_, hb⟩
                have hab : b = a + v₀.1 := by
                  funext j
                  have hj := congrFun h j
                  have h2 : ∀ p q r : ZMod 2, p + q = r → q = p + r := by decide
                  exact h2 _ _ _ hj
                rw [hab, map_add, ha, (hqv_ker v₀ v₀.1).2 (Or.inr rfl), add_zero]
              · refine ⟨a, ha, ?_⟩
                have hab : a = b + w := by
                  funext j
                  have hj := congrFun h j
                  have h2 : ∀ p q r : ZMod 2, p + q = r → p = q + r := by decide
                  exact h2 _ _ _ hj
                rw [hab, map_add, hb, (hqv_ker wn w).2 (Or.inr rfl), add_zero]
              · refine ⟨a + v₀.1, ?_, ?_⟩
                · rw [map_add, ha, (hqv_ker v₀ v₀.1).2 (Or.inr rfl), add_zero]
                · have hab : a + v₀.1 = b + w := by
                    funext j
                    have hj := congrFun h j
                    have h2 : ∀ p q r s : ZMod 2, p + q = r + s → p + r = q + s := by decide
                    exact h2 _ _ _ _ hj
                  rw [hab, map_add, hb, (hqv_ker wn w).2 (Or.inr rfl), add_zero]
            rcases hex with ⟨x, hxy, hxz⟩
            refine ⟨x, ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
              hxy.symm ▸ hy⟩, hxz.symm ▸ hz⟩, hxy⟩, ?_⟩
            rintro x' ⟨hx'E, hx'y⟩
            have hx'z : qv wn x' ∈ Ev wn := (Finset.mem_filter.1 hx'E).2
            have hrv_eq : rv2 (qv wn x') = rv2 z := by
              rw [← LinearMap.comp_apply, hrv2, LinearMap.comp_apply, hx'y, ← hrz]
            have hqwn_eq : qv wn x' = qv wn x := by
              rw [hxz]; exact hrv2_inj hx'z hz hrv_eq
            have h0v : qv v₀ (x' + x) = 0 := by
              rw [map_add, hx'y, hxy]; exact add_self_fun _
            have h0w : qv wn (x' + x) = 0 := by
              rw [map_add, hqwn_eq]; exact add_self_fun _
            rcases (hqv_ker v₀ _).1 h0v with h0 | hv
            · have := congrArg (· + x) h0
              simpa [add_assoc, add_self_fun] using this
            · rcases (hqv_ker wn _).1 h0w with h0 | hw'
              · have := congrArg (· + x) h0
                simpa [add_assoc, add_self_fun] using this
              · exact False.elim (hw_ne_v0 (hw'.symm.trans hv))
          have hE_card : E.card = t := by
            have h1 : E.card = (Ev v₀).card := by
              refine Finset.card_bij (fun x _ => qv v₀ x) ?_ ?_ ?_
              · intro x hx
                exact (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
              · intro x₁ hx₁ x₂ hx₂ h
                obtain ⟨x, _, huniq⟩ := hqv0_bij (qv v₀ x₁)
                  (Finset.mem_filter.1 (Finset.mem_filter.1 hx₁).1).2
                rw [huniq x₁ ⟨hx₁, rfl⟩, huniq x₂ ⟨hx₂, h.symm⟩]
              · intro y hy
                obtain ⟨x, ⟨hxE, hxy⟩, _⟩ := hqv0_bij y hy
                exact ⟨x, hxE, hxy⟩
            exact h1
          have hpf_v0 : pushforwardFun (qv v₀) (finsetInd E) = finsetInd (Ev v₀) := by
            funext y
            simp only [pushforwardFun_apply, finsetInd_apply]
            by_cases hy : y ∈ Ev v₀
            · rw [ite_eq_left hy]
              obtain ⟨x, ⟨hxE, hxy⟩, huniq⟩ := hqv0_bij y hy
              rw [Finset.sum_eq_single x]
              · simp [hxE]
              · intro x' hx' hx'ne
                by_cases hx'E : x' ∈ E
                · exact False.elim (hx'ne (huniq x' ⟨hx'E, (Finset.mem_filter.1 hx').2⟩))
                · simp [hx'E]
              · intro hnot
                exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩))
            · rw [ite_eq_right hy]
              refine Finset.sum_eq_zero fun x hx => ?_
              have hnot : x ∉ E := fun hxE =>
                hy ((Finset.mem_filter.1 hx).2 ▸
                  (Finset.mem_filter.1 (Finset.mem_filter.1 hxE).1).2)
              simp [hnot]
          have hqv_wn_inj : Set.InjOn (qv wn) (E : Set _) := by
            intro x₁ hx₁ x₂ hx₂ h
            have h1 := congrArg rv2 h
            rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hrv2,
              LinearMap.comp_apply, LinearMap.comp_apply] at h1
            have hy1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx₁).1).2
            have hy2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx₂).1).2
            have hy_eq : qv v₀ x₁ = qv v₀ x₂ := hrw2_inj hy1 hy2 h1
            obtain ⟨x, _, huniq⟩ := hqv0_bij (qv v₀ x₁) hy1
            rw [huniq x₁ ⟨hx₁, rfl⟩, huniq x₂ ⟨hx₂, hy_eq.symm⟩]
          have himg_wn : E.image (qv wn) = Ev wn := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro z hz
              rcases Finset.mem_image.1 hz with ⟨x, hxE, rfl⟩
              exact (Finset.mem_filter.1 hxE).2
            · rw [Finset.card_image_of_injOn hqv_wn_inj, hE_card, hEvw_card]
          have hpf_wn : pushforwardFun (qv wn) (finsetInd E) = finsetInd (Ev wn) := by
            funext z
            simp only [pushforwardFun_apply, finsetInd_apply]
            by_cases hz : z ∈ Ev wn
            · rw [ite_eq_left hz, ← himg_wn] at *
              rcases Finset.mem_image.1 hz with ⟨x, hxE, rfl⟩
              rw [Finset.sum_eq_single x]
              · simp [hxE]
              · intro x' hx' hx'ne
                by_cases hx'E : x' ∈ E
                · exact False.elim (hx'ne (hqv_wn_inj hx'E hxE (Finset.mem_filter.1 hx').2))
                · simp [hx'E]
              · intro hnot
                exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
            · rw [ite_eq_right hz]
              refine Finset.sum_eq_zero fun x hx => ?_
              have hnot : x ∉ E := fun hxE =>
                hz ((Finset.mem_filter.1 hx).2 ▸ (Finset.mem_filter.1 hxE).2)
              simp [hnot]
          exact ⟨E, hE_sub, hE_card, hpf_v0, hpf_wn⟩
        have hΔU_lt : ΔU.card < 2 ^ m' := by
          have h1 : 2 * t ^ 2 < 2 * B ^ 2 := by nlinarith
          have h2 : 2 * B ^ 2 < 4 * B ^ 2 := by nlinarith
          have h3 : 2 ^ r ≤ 2 ^ m' := Nat.pow_le_pow_right (by omega) hm'r
          omega
        have hex_w1 : ∃ w₁ : Fin (m' + 1) → ZMod 2, w₁ ∉ ΔU := by
          by_contra hall
          push Not at hall
          have hcard : Fintype.card (Fin (m' + 1) → ZMod 2) ≤ ΔU.card :=
            Finset.card_le_card fun x _ => hall x
          have hdom : Fintype.card (Fin (m' + 1) → ZMod 2) = 2 ^ (m' + 1) := by
            rw [Fintype.card_pi]; simp [ZMod.card]
          rw [hdom, pow_succ] at hcard
          omega
        obtain ⟨w₁, hw₁⟩ := hex_w1
        let w₁n : nz := ⟨w₁, fun h => hw₁ (h ▸ h0_mem_ΔU)⟩
        obtain ⟨E, hEU, hEcard, _, hE_w1⟩ := hlift w₁ hw₁
        let Bset : Finset (Fin (m' + 1) → ZMod 2) := ΔU ∪ ΔU.image (w₁ + ·)
        have hBset_lt : Bset.card < 2 ^ m' := by
          have hle : Bset.card ≤ ΔU.card + (ΔU.image (w₁ + ·)).card := Finset.card_union_le _ _
          have himg : (ΔU.image (w₁ + ·)).card ≤ ΔU.card := Finset.card_image_le
          have h1 : 4 * t ^ 2 < 4 * B ^ 2 := by nlinarith
          have h2 : 2 ^ r ≤ 2 ^ m' := Nat.pow_le_pow_right (by omega) hm'r
          omega
        have hgood : ∀ (w : Fin (m' + 1) → ZMod 2) (hw : w ∉ Bset),
            let wn : nz := ⟨w, fun h => hw (Finset.mem_union_left _ (h ▸ h0_mem_ΔU))⟩
            pushforwardFun (qv wn) (f + finsetInd E) ∈ rmDual m' r := by
          intro w hw wn
          have hw_not_Δ : w ∉ ΔU := fun h => hw (Finset.mem_union_left _ h)
          have hw_not_shift : w ∉ ΔU.image (w₁ + ·) := fun h => hw (Finset.mem_union_right _ h)
          have hw_ne_w1 : w ≠ w₁ := fun h =>
            hw_not_shift (Finset.mem_image.2 ⟨0, h0_mem_ΔU, by rw [add_zero, h]⟩)
          obtain ⟨Ew, hEwU, _, _, hEw_w⟩ := hlift w hw_not_Δ
          have hEw_eq : Ew = E := by
            have hq_ne : qv w₁n w ≠ 0 := by
              intro h0
              rcases (hqv_ker w₁n w).1 h0 with h | h
              · exact wn.2 h
              · exact hw_ne_w1 h
            obtain ⟨m'', hm''⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm'pos)
            subst hm''
            obtain ⟨rw2, _, hrw2_ker⟩ := exists_quot_map_of_ne_zero hq_ne
            have hker_12 : ∀ x, (rw2.comp (qv w₁n)) x = 0 ↔
                x = 0 ∨ x = w₁ ∨ x = w ∨ x = w₁ + w := by
              intro x
              rw [LinearMap.comp_apply, hrw2_ker, hqv_ker w₁n]
              constructor
              · rintro (h | h)
                · rcases h with rfl | rfl <;> simp
                · have hsub : qv w₁n (x + w) = 0 := by
                    rw [map_add, h]; exact add_self_fun _
                  rcases (hqv_ker w₁n _).1 hsub with h0 | hw1'
                  · right; right; left
                    have := congrArg (· + w) h0
                    simpa [add_assoc, add_self_fun] using this
                  · right; right; right
                    have := congrArg (· + w) hw1'
                    simpa [add_assoc, add_self_fun] using this
              · rintro (rfl | rfl | rfl | rfl)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr rfl
                · right; rw [map_add, (hqv_ker w₁n w₁).2 (Or.inr rfl), zero_add]
            have hker_le : LinearMap.ker (qv wn) ≤ LinearMap.ker (rw2.comp (qv w₁n)) := by
              intro x hx
              rw [LinearMap.mem_ker, hqv_ker wn] at hx
              rw [LinearMap.mem_ker, hker_12]
              rcases hx with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
            obtain ⟨rv2, hrv2⟩ := exists_factor_of_ker_le (qv wn) (rw2.comp (qv w₁n))
              (hqv_surj wn) hker_le
            have hcomp_12 := hcompat w₁n wn rw2 rv2 hrv2.symm
            have hpf_eq :
                pushforwardFun (rw2.comp (qv w₁n)) (finsetInd E + finsetInd Ew) = 0 := by
              rw [pushforwardFun_add, pushforwardFun_comp, hE_w1, ← hrv2, pushforwardFun_comp,
                hEw_w, hcomp_12, hammingWeight_add_self]
            by_contra hne
            have hsymm : ∃ x, (finsetInd E + finsetInd Ew) x ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hne
              ext x
              have hx := hall x
              by_cases h1 : x ∈ E <;> by_cases h2 : x ∈ Ew
              · simp [h1, h2]
              · simp only [Pi.add_apply, finsetInd_apply, ite_eq_left h1, ite_eq_right h2,
                  add_zero] at hx
                exact absurd hx (by decide)
              · simp only [Pi.add_apply, finsetInd_apply, ite_eq_right h1, ite_eq_left h2,
                  zero_add] at hx
                exact absurd hx (by decide)
              · simp [h1, h2]
            obtain ⟨x, hx⟩ := hsymm
            have hxU : x ∈ U := by
              by_cases h1 : x ∈ E
              · exact hEU h1
              · by_cases h2 : x ∈ Ew
                · exact hEwU h2
                · simp [finsetInd_apply, h1, h2] at hx
            have hfib0 := congrFun hpf_eq ((rw2.comp (qv w₁n)) x)
            simp only [pushforwardFun_apply, Pi.zero_apply] at hfib0
            have hex_y : ∃ y ∈ Finset.univ.filter (fun z => (rw2.comp (qv w₁n)) z =
                (rw2.comp (qv w₁n)) x), y ≠ x ∧ (finsetInd E + finsetInd Ew) y ≠ 0 := by
              by_contra hno
              push Not at hno
              rw [Finset.sum_eq_single x] at hfib0
              · exact hx hfib0
              · intro y hy hyx; exact hno y hy hyx
              · intro hnot
                exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
            rcases hex_y with ⟨y, hyfib, hyx, hyne⟩
            have hyU : y ∈ U := by
              by_cases h1 : y ∈ E
              · exact hEU h1
              · by_cases h2 : y ∈ Ew
                · exact hEwU h2
                · simp [finsetInd_apply, h1, h2] at hyne
            have hxy_ker : (rw2.comp (qv w₁n)) (x + y) = 0 := by
              rw [map_add, (Finset.mem_filter.1 hyfib).2]
              exact add_self_fun _
            have hxy_Δ : x + y ∈ ΔU :=
              Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hxU, hyU⟩, rfl⟩
            rcases (hker_12 (x + y)).1 hxy_ker with h0 | hw1' | hw' | hsum
            · apply hyx
              have := congrArg (· + y) h0
              simpa [add_assoc, add_self_fun] using this.symm
            · exact hw₁ (hw1' ▸ hxy_Δ)
            · exact hw_not_Δ (hw' ▸ hxy_Δ)
            · refine hw_not_shift (Finset.mem_image.2 ⟨x + y, hxy_Δ, ?_⟩)
              rw [hsum]
              funext j
              have hz : ∀ a b : ZMod 2, a + (a + b) = b := by decide
              exact hz _ _
          rw [pushforwardFun_add, ← hEw_eq, hEw_w]
          exact hEv_dual wn
        let goodSet : Set (Fin (m' + 1) → ZMod 2) := {w | w ∉ Bset}
        have hspan : Submodule.span (ZMod 2) goodSet = ⊤ := by
          by_contra hne
          have hlt : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) goodSet) < m' + 1 := by
            have := Submodule.finrank_lt hne
            simpa using this
          have hle_m' : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) goodSet) ≤ m' := by omega
          have hcard_span : Fintype.card (Submodule.span (ZMod 2) goodSet) ≤ 2 ^ m' := by
            rw [card_eq_two_pow_finrank]
            exact Nat.pow_le_pow_right (by omega) hle_m'
          have hcover : (Finset.univ : Finset (Fin (m' + 1) → ZMod 2)) ⊆
              Bset ∪ (Finset.univ.filter fun w => w ∈ Submodule.span (ZMod 2) goodSet) := by
            intro w _
            by_cases hw : w ∈ Bset
            · exact Finset.mem_union_left _ hw
            · exact Finset.mem_union_right _
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, Submodule.subset_span hw⟩)
          have htot := Finset.card_le_card hcover
          have hunion := Finset.card_union_le Bset
            (Finset.univ.filter fun w => w ∈ Submodule.span (ZMod 2) goodSet)
          have hfilt_card :
              (Finset.univ.filter fun w => w ∈ Submodule.span (ZMod 2) goodSet).card =
              Fintype.card (Submodule.span (ZMod 2) goodSet) := by
            rw [Fintype.card_subtype]
          have hdom : (Finset.univ : Finset (Fin (m' + 1) → ZMod 2)).card = 2 ^ (m' + 1) := by
            rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
          rw [hdom, pow_succ] at htot
          omega
        obtain ⟨I, hIsub, hIspan, hIli⟩ :=
          exists_linearIndependent (ZMod 2) goodSet
        let : Fintype I := (Set.toFinite I).fintype
        have hIspan_top :
            Submodule.span (ZMod 2) (Set.range (Subtype.val : I → Fin (m' + 1) → ZMod 2)) = ⊤ := by
          simpa [Subtype.range_coe] using hIspan.trans hspan
        let bI := Module.Basis.mk hIli hIspan_top.ge
        have hIcard : Fintype.card I = m' + 1 := by
          have h1 := Module.finrank_eq_card_basis bI
          simpa using h1.symm
        let eI : Fin (m' + 1) ≃ I := (Fintype.equivFinOfCardEq hIcard).symm
        let b : Module.Basis (Fin (m' + 1)) (ZMod 2) (Fin (m' + 1) → ZMod 2) := bI.reindex eI.symm
        have hb_good : ∀ i : Fin (m' + 1), b i ∉ Bset := fun i => by
          have hmem : (eI i).1 ∈ I := (eI i).2
          have hbi : b i = (eI i).1 := by simp [b, bI]
          rw [hbi]
          exact hIsub hmem
        have hdual : f + finsetInd E ∈ rmDual (m' + 1) r := by
          refine mem_rmDual_of_pushforward_basis hm'r b fun i => ?_
          let wi : nz := ⟨b i, fun h => hb_good i (Finset.mem_union_left _ (h ▸ h0_mem_ΔU))⟩
          exact ⟨qv wi, hqv_ker wi, hgood (b i) (hb_good i)⟩
        refine ⟨f + finsetInd E, hdual, ?_⟩
        have hadd : f + (f + finsetInd E) = finsetInd E := by
          rw [← add_assoc, hammingWeight_add_self, zero_add]
        rw [hadd, hammingWeight_finsetInd, hEcard]
        exact htB

end Papers.arxiv_2605_11545
