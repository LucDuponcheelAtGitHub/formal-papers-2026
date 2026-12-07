module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.SchreierSims
public import Papers.arxiv_2609_00499.PermEncoding

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Complexity Bounds for Accessible Schreier–Sims

Polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`) formalization of the uniform
Furst–Hopcroft–Luks accessible Schreier–Sims lemma from Anatole Dahan,
*Subgroup Accessibility in Group Order Logic* (`arXiv:2609.00499`, `prelim.tex:206-215`,
`lem:accessible_schreier_sims`):

- `pointStabChain`, `accessibleSgsConsAlg`, `accessibleSgsConsAlg_computableInPolyTime`,
  `accessibleSgsConsAlg_correct`, `lem_accessible_schreier_sims`.

The companion polynomial-time generator construction for `Aut(K_{n,n})`
(`lem_symmetric_generators_limit_poly`, `limits.tex:29-36, 48-51`) and permutation-table
encodings are re-exported via `Papers.arxiv_2609_00499.PermEncoding`.
-/

public section

namespace Papers.arxiv_2609_00499

open Turing.MultiTapeTM

private abbrev FP := @PolyTimeOn
private abbrev eB := encNat
private abbrev eL := encNatList
private abbrev eU := encUnary
private abbrev eP := @encPair
private abbrev eId := encBits
private abbrev fpFst := @computableInPolyTime_fst
private abbrev fpSnd := @computableInPolyTime_snd
private abbrev fpId := @computableInPolyTime_id
private abbrev fpIte := @PolyTimeOn.ite
private abbrev fpBuild := @computableInPolyTime_build_binNatList

section FPCombinators
variable {α : Type} {ea : α ↪ List Bool} {f g : α → ℕ} {xs : α → List ℕ}
private lemma fp_add (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma fp_sub (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma fp_mul (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma fp_div (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma fp_mod (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma fp_lt (hf : FP ea eU f) (hg : FP ea eU g) :
    FP ea encBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma fp_eq (hf : FP ea eU f) (hg : FP ea eU g) :
    FP ea encBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma fp_getD (hxs : FP ea eL xs) (hf : FP ea eU f) :
    FP ea eB (fun x ↦ (xs x).getD (f x) 0) :=
  (hxs.prodMk hf).comp computableInPolyTime_getD_binNatList
private lemma fp_eqB (hf : FP ea eB f) (hg : FP ea eB g) :
    FP ea encBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binNat
private lemma fp_min (hf : FP ea eB f) (hg : FP ea eU g) : FP ea eU (fun x ↦ min (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_min_binNat_unary
private lemma fp_cons (hf : FP ea eB f) (hxs : FP ea eL xs) : FP ea eL (fun x ↦ f x :: xs x) :=
  (hf.prodMk hxs).comp computableInPolyTime_cons_binNatList
private lemma fp_toBin (hf : FP ea eU f) : FP ea eB f :=
  hf.comp computableInPolyTime_unary_to_binNat
private lemma fp_succ (hf : FP ea eU f) : FP ea eU (fun x ↦ f x + 1) :=
  hf.comp computableInPolyTime_succ_unary
private lemma fp_cU (c : ℕ) : FP ea eU (fun _ ↦ c) := computableInPolyTime_const ea eU c
private lemma fp_cB (c : ℕ) : FP ea eB (fun _ ↦ c) := computableInPolyTime_const ea eB c
private lemma fp_slice {o n : α → ℕ} (hxs : FP ea eL xs) (ho : FP ea eU o) (hn : FP ea eU n) :
    FP ea eL (fun x ↦ natListSlice (xs x) (o x) (n x)) :=
  ((hxs.prodMk ho).prodMk hn).comp computableInPolyTime_natListSlice
end FPCombinators

private lemma map_range_getD {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private lemma poly_nat_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun e _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab e)

/-! ### Uniform Accessible Schreier–Sims (`lem_accessible_schreier_sims`) -/

/-- Point-stabilizer chain `G = H_0 ≥ H_1 ≥ ... ≥ H_N = ⊥` on `Fin N`, where `H_j` fixes
`{0, ..., j - 1}` pointwise (`prelim.tex:193-195`). -/
def pointStabChain {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))) (j : Fin (N + 1)) :
    Subgroup (Equiv.Perm (Fin N)) where
  carrier := {σ ∈ G | ∀ x : Fin N, x.val < j.val → σ x = x}
  mul_mem' {σ τ} hσ hτ := ⟨G.mul_mem hσ.1 hτ.1, fun x hx ↦ by
    change σ (τ x) = x; rw [hτ.2 x hx, hσ.2 x hx]⟩
  one_mem' := ⟨G.one_mem, fun _ _ ↦ rfl⟩
  inv_mem' {σ} hσ := ⟨G.inv_mem hσ.1, fun x hx ↦ by
    have := congrArg (fun z ↦ σ⁻¹ z) (hσ.2 x hx); simpa using this.symm⟩

private lemma pointStabChain_zero {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))) :
    pointStabChain G 0 = G := by ext σ; simp [pointStabChain]

private lemma pointStabChain_last {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))) :
    pointStabChain G ⟨N, Nat.lt_succ_self N⟩ = ⊥ := by
  ext σ; simp only [pointStabChain, Subgroup.mem_mk, Subgroup.mem_bot]
  exact ⟨fun h ↦ Equiv.ext fun x ↦ h.2 x x.isLt, fun h ↦ h ▸ ⟨G.one_mem, fun _ _ ↦ rfl⟩⟩

private lemma pointStabChain_antitone {N : ℕ} (G : Subgroup (Equiv.Perm (Fin N))) :
    Antitone (pointStabChain G) :=
  fun _ _ hij _ hσ ↦ ⟨hσ.1, fun x hx ↦ hσ.2 x (lt_of_lt_of_le hx hij)⟩

private lemma pointStabChain_relIndex_le {N : ℕ} (G K : Subgroup (Equiv.Perm (Fin N))) (j : Fin N) :
    (pointStabChain G j.succ ⊓ K).relIndex (pointStabChain G j.castSucc ⊓ K) ≤ N := by
  let L₁ := pointStabChain G j.castSucc ⊓ K; let L₂ := pointStabChain G j.succ ⊓ K
  let f : ↥L₁ ⧸ L₂.subgroupOf L₁ → Fin N :=
    Quotient.lift (fun σ : ↥L₁ ↦ σ.1 j) fun σ₁ σ₂ hrel ↦ by
      change (QuotientGroup.leftRel (L₂.subgroupOf L₁)) σ₁ σ₂ at hrel
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel
      simpa using (congrArg σ₁.1 (hrel.1.2 j (Nat.lt_succ_self j.val))).symm
  have hinj : Function.Injective f := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂' q₁ q₂ (fun σ₁ σ₂ heq ↦ by
      apply Quotient.sound'; rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
      refine ⟨⟨G.mul_mem (G.inv_mem σ₁.2.1.1) σ₂.2.1.1, fun x hx ↦ ?_⟩,
        K.mul_mem (K.inv_mem σ₁.2.2) σ₂.2.2⟩
      have hx' : x.val < j.val + 1 := hx; change σ₁.1⁻¹ (σ₂.1 x) = x
      by_cases hlt : x.val < j.val
      · rw [σ₂.2.1.2 x hlt]; simpa using (congrArg (fun z ↦ σ₁.1⁻¹ z) (σ₁.2.1.2 x hlt)).symm
      · have hxj : x = j := Fin.ext (by omega)
        subst hxj; have h1 : σ₁.1 x = σ₂.1 x := heq; rw [← h1]; simp) hq
  exact (Nat.card_le_card_of_injective f hinj).trans_eq (Nat.card_fin N)

private lemma mem_suffixProdSet_of_mem_H' {G : Type*} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} (hpart : IsPartialSGS H T) :
    ∀ k (hk : k ≤ m) {g : G}, g ∈ SuffixProdSet T 0 → g ∈ H ⟨k, Nat.lt_succ_of_le hk⟩ →
      g ∈ SuffixProdSet T k
  | 0, _, _, hg, _ => hg
  | k + 1, hk, g, hg0, hgH => by
    have hp := (isPartialSGS_def H T).mp hpart
    have hgk := mem_suffixProdSet_of_mem_H' hpart k (Nat.le_of_lt hk) hg0
      (hp.1 (show (⟨k, _⟩ : Fin (m + 1)) ≤ ⟨k + 1, _⟩ by change k ≤ k + 1; omega) hgH)
    rw [mem_suffixProdSet_of_lt hk] at hgk; rcases hgk with ⟨t, htT, u, hu, rfl⟩
    have huH := suffixProdSet_subset_H hp.1 hp.2.1 (k + 1) hk hu
    have ht_eq := hp.2.2.2 ⟨k, hk⟩ t htT 1 (hp.2.2.1 ⟨k, hk⟩) (by
      rw [show t⁻¹ * 1 = u * (t * u)⁻¹ by group]; exact (H _).mul_mem huH ((H _).inv_mem hgH))
    simpa [ht_eq] using hu

private lemma suffixProdSet_mul_T_of_lt' {G : Type*} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} (hpart : IsPartialSGS H T)
    (hsat : ∀ a b : Fin m, ∀ x ∈ T a, ∀ y ∈ T b, x * y ∈ SuffixProdSet T 0) {k : ℕ} (hlt : k < m)
    (hih : ∀ u ∈ SuffixProdSet T (k + 1), ∀ v ∈ SuffixProdSet T (k + 1),
      u * v ∈ SuffixProdSet T (k + 1)) :
    ∀ r, r ≤ m → k < r →
      ∀ w ∈ SuffixProdSet T r, ∀ t ∈ T ⟨k, hlt⟩, w * t ∈ SuffixProdSet T k := by
  intro r _ hkr w hw t ht; have hp := (isPartialSGS_def H T).mp hpart
  by_cases hrlt : r < m
  · rw [mem_suffixProdSet_of_lt hrlt] at hw; rcases hw with ⟨s, hsT, w', hw', rfl⟩
    have hw't := suffixProdSet_mul_T_of_lt' hpart hsat hlt hih (r + 1) hrlt (by omega) w' hw' t ht
    rw [mem_suffixProdSet_of_lt hlt] at hw't; rcases hw't with ⟨t', ht'T, w'', hw'', heq⟩
    have hsH : s ∈ H ⟨k, Nat.lt_succ_of_lt hlt⟩ :=
      hp.1 (show (⟨k, _⟩ : Fin (m + 1)) ≤ ⟨r, Nat.lt_succ_of_lt hrlt⟩ by change k ≤ r; omega)
        (hp.2.1 ⟨r, hrlt⟩ hsT)
    have hst'k := mem_suffixProdSet_of_mem_H' hpart k (Nat.le_of_lt hlt)
      (hsat ⟨r, hrlt⟩ ⟨k, hlt⟩ s hsT t' ht'T) ((H _).mul_mem hsH (hp.2.1 ⟨k, hlt⟩ ht'T))
    rw [mem_suffixProdSet_of_lt hlt] at hst'k ⊢; rcases hst'k with ⟨t'', ht''T, w''', hw''', hst_eq⟩
    exact ⟨t'', ht''T, w''' * w'', hih _ hw''' _ hw'', by
      rw [mul_assoc, heq, ← mul_assoc, hst_eq, mul_assoc]⟩
  · rw [mem_suffixProdSet_of_ge (Nat.le_of_not_lt hrlt)] at hw
    rw [hw, one_mul, mem_suffixProdSet_of_lt hlt]
    exact ⟨t, ht, 1, one_mem_suffixProdSet hp.2.2.1 (k + 1), (mul_one t).symm⟩
termination_by r => m - r

private lemma suffixProdSet_mul_closed' {G : Type*} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} (hpart : IsPartialSGS H T)
    (hsat : ∀ a b : Fin m, ∀ x ∈ T a, ∀ y ∈ T b, x * y ∈ SuffixProdSet T 0) :
    ∀ k, k ≤ m → ∀ u ∈ SuffixProdSet T k, ∀ v ∈ SuffixProdSet T k, u * v ∈ SuffixProdSet T k := by
  intro k hk; have hp := (isPartialSGS_def H T).mp hpart
  by_cases hlt : k < m
  · have hih := suffixProdSet_mul_closed' hpart hsat (k + 1) hlt
    intro u hu v hv; rw [mem_suffixProdSet_of_lt hlt] at hu hv ⊢
    rcases hu with ⟨t', ht'T, w, hw, rfl⟩; rcases hv with ⟨t, htT, wv, hwv, rfl⟩
    have hwt :=
      suffixProdSet_mul_T_of_lt' hpart hsat hlt hih (k + 1) hlt (Nat.lt_succ_self k) w hw t htT
    rw [mem_suffixProdSet_of_lt hlt] at hwt; rcases hwt with ⟨t'', ht''T, w', hw', heq⟩
    have httk := mem_suffixProdSet_of_mem_H' hpart k hk (hsat ⟨k, hlt⟩ ⟨k, hlt⟩ t' ht'T t'' ht''T)
      ((H _).mul_mem (hp.2.1 ⟨k, hlt⟩ ht'T) (hp.2.1 ⟨k, hlt⟩ ht''T))
    rw [mem_suffixProdSet_of_lt hlt] at httk; rcases httk with ⟨t''', ht'''T, w'', hw'', htt_eq⟩
    exact ⟨t''', ht'''T, w'' * (w' * wv), hih _ hw'' _ (hih _ hw' _ hwv), by
      rw [← mul_assoc, mul_assoc t' w t, heq, ← mul_assoc t' t'' w', htt_eq, mul_assoc, mul_assoc]⟩
  · intro u hu v hv
    rw [mem_suffixProdSet_of_ge (Nat.le_of_not_lt hlt)] at hu hv ⊢; simp [hu, hv]
termination_by k => m - k

private lemma isSGS_of_partial_saturated {G : Type*} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} {S : Set G} [Finite (H 0)]
    (hpart : IsPartialSGS H T) (hbot : H ⟨m, Nat.lt_succ_self m⟩ = ⊥)
    (hgen : Subgroup.closure S = H 0) (hS : S ⊆ SuffixProdSet T 0)
    (hsat : ∀ a b : Fin m, ∀ x ∈ T a, ∀ y ∈ T b, x * y ∈ SuffixProdSet T 0) :
    IsSGS H (fun i ↦ (T i : Set G)) := by
  have hp := (isPartialSGS_def H T).mp hpart
  have hmul := suffixProdSet_mul_closed' hpart hsat 0 (Nat.zero_le m)
  have hsub0 := suffixProdSet_subset_H hp.1 hp.2.1 0 (Nat.zero_le m)
  have h1 := one_mem_suffixProdSet hp.2.2.1 0
  let P : Subgroup G :=
    { carrier := SuffixProdSet T 0, mul_mem' := fun hx hy ↦ hmul _ hx _ hy, one_mem' := h1
      inv_mem' := fun {x} hx ↦ by
        have hpow : ∀ n : ℕ, x ^ n ∈ SuffixProdSet T 0 := fun n ↦ by
          induction n with
          | zero => simpa using h1
          | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
        obtain ⟨n, hn, hxn⟩ :=
          isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hsub0 hx⟩ : H 0))
        have hmul1 : x ^ (n - 1) * x = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hn]; simpa using congrArg Subtype.val hxn
        exact (eq_inv_of_mul_eq_one_left hmul1).symm ▸ hpow (n - 1) }
  have hH0_le : H 0 ≤ P := by rw [← hgen, Subgroup.closure_le]; exact hS
  rw [isSGS_def]; refine ⟨hp.1, hbot, fun i ↦ ?_⟩; rw [isLeftTransversal_def]
  refine ⟨hp.2.1 i, fun g hg ↦ ?_⟩
  have hgi := mem_suffixProdSet_of_mem_H' hpart i.val (Nat.le_of_lt i.isLt)
    (hH0_le (hp.1 (Fin.zero_le i.castSucc) hg)) hg
  rw [mem_suffixProdSet_of_lt i.isLt] at hgi; rcases hgi with ⟨t, htT, u, hu, rfl⟩
  have huH : u ∈ H i.succ := suffixProdSet_subset_H hp.1 hp.2.1 (i.val + 1) i.isLt hu
  refine ⟨t, ⟨htT, by simpa using huH⟩, fun σ ⟨hσT, hσH⟩ ↦ hp.2.2.2 i σ hσT t htT (by
    rw [show σ⁻¹ * t = (σ⁻¹ * (t * u)) * u⁻¹ by group]
    exact (H i.succ).mul_mem hσH ((H i.succ).inv_mem huH))⟩

private def slotFlag (tbl : List ℕ) (B N i c : ℕ) : ℕ := tbl.getD ((i * B + c) * (N + 1)) 0
private def slotPerm (tbl : List ℕ) (B N i c : ℕ) : List ℕ :=
  natListSlice tbl ((i * B + c) * (N + 1) + 1) N

private lemma slotPerm_getElem (tbl : List ℕ) (B N i c x : ℕ)
    (hx : x < (slotPerm tbl B N i c).length) :
    (slotPerm tbl B N i c)[x] = tbl.getD ((i * B + c) * (N + 1) + 1 + x) 0 :=
  natListSlice_getElem tbl ((i * B + c) * (N + 1) + 1) N x hx

private def initTable (L B N : ℕ) : List ℕ :=
  (List.range (L * B * (N + 1))).map fun idx ↦
    let s := idx / (N + 1); let o := idx % (N + 1)
    if s % B = 0 then (if o = 0 then 1 else o - 1) else 0

private def tableInsert (tbl : List ℕ) (L B N lvl c : ℕ) (r : List ℕ) : List ℕ :=
  (List.range (L * B * (N + 1))).map fun idx ↦
    let s := idx / (N + 1); let o := idx % (N + 1)
    if s = lvl * B + c then (if o = 0 then 1 else min (r.getD (o - 1) 0) N)
    else min (tbl.getD idx 0) (N + 1)

private def chainMem (decK : (List Bool × ℕ) × List ℕ → Bool) (w : List Bool) (l i : ℕ)
    (h : List ℕ) : Bool :=
  if i < l then decK ((w, i), h) else (List.range (i + 1 - l)).all fun x ↦ decide (h.getD x 0 = x)

private def siftInit (N : ℕ) (g₀ : List ℕ) : List ℕ :=
  (List.range (N + 2)).map fun idx ↦ if idx < 2 then 0 else min (g₀.getD (idx - 2) 0) N

private def siftStepList (permSize chainLen indexBound : List Bool → ℕ)
    (decK : (List Bool × ℕ) × List ℕ → Bool) (w : List Bool) (tbl : List ℕ) (i : ℕ)
    (st : List ℕ) : List ℕ :=
  let N := permSize w; let l := chainLen w; let B := indexBound w + N + 1
  if st.getD 0 0 = 0 then
    let g := natListSlice st 2 N
    let c := firstIdx B fun c ↦
      decide (slotFlag tbl B N i c = 1) &&
        chainMem decK w l i (permInvMulTable N (slotPerm tbl B N i c) g)
    if c < B then 0 :: 0 :: permInvMulTable N (slotPerm tbl B N i c) g else 1 :: i :: g
  else st

private def tableSiftStep (permSize chainLen indexBound : List Bool → ℕ)
    (decK : (List Bool × ℕ) × List ℕ → Bool)
    (p : (((List Bool × List ℕ) × List ℕ) × ℕ) × List ℕ) : List ℕ :=
  siftStepList permSize chainLen indexBound decK p.1.1.1.1 p.1.1.1.2 p.1.2 p.2

private def tableSift (permSize chainLen indexBound : List Bool → ℕ)
    (decK : (List Bool × ℕ) × List ℕ → Bool) (w : List Bool) (tbl g₀ : List ℕ) : List ℕ :=
  iterList (tableSiftStep permSize chainLen indexBound decK)
    (fun x ↦ siftInit (permSize x.1.1) x.2) ((w, tbl), g₀) (chainLen w + permSize w)

private def siftTryInsert (permSize chainLen indexBound : List Bool → ℕ)
    (decK : (List Bool × ℕ) × List ℕ → Bool) (w : List Bool) (tbl g : List ℕ) : List ℕ :=
  let N := permSize w; let L := chainLen w + N; let B := indexBound w + N + 1
  let res := tableSift permSize chainLen indexBound decK w tbl g
  if res.getD 0 0 = 1 then
    let lvl := min (res.getD 1 0) L
    let c := firstIdx B fun c ↦ decide (slotFlag tbl B N lvl c = 0)
    if c < B then tableInsert tbl L B N lvl c (natListSlice res 2 N) else tbl
  else tbl

private def sgsStepList (permSize chainLen indexBound : List Bool → ℕ)
    (genG : List Bool → List ℕ) (decK : (List Bool × ℕ) × List ℕ → Bool)
    (w : List Bool) (t : ℕ) (tbl : List ℕ) : List ℕ :=
  let N := permSize w; let L := chainLen w + N; let B := indexBound w + N + 1
  if t < (genG w).length / N then
    let g := natListSlice (genG w) (t * N) N
    if isValidPermTable N g then siftTryInsert permSize chainLen indexBound decK w tbl g else tbl
  else
    let S := L * B
    let p := firstIdx (S * S) fun p ↦
      let s₁ := p / S; let s₂ := p % S
      decide (tbl.getD (s₁ * (N + 1)) 0 = 1) && decide (tbl.getD (s₂ * (N + 1)) 0 = 1) &&
        decide ((tableSift permSize chainLen indexBound decK w tbl
          (permMulTable N (natListSlice tbl (s₁ * (N + 1) + 1) N)
            (natListSlice tbl (s₂ * (N + 1) + 1) N))).getD 0 0 = 1)
    if p < S * S then
      let s₁ := p / S; let s₂ := p % S
      siftTryInsert permSize chainLen indexBound decK w tbl
        (permMulTable N (natListSlice tbl (s₁ * (N + 1) + 1) N)
          (natListSlice tbl (s₂ * (N + 1) + 1) N))
    else tbl

private def sgsIterTable (permSize chainLen indexBound : List Bool → ℕ)
    (genG : List Bool → List ℕ) (decK : (List Bool × ℕ) × List ℕ → Bool)
    (w : List Bool) (steps : ℕ) : List ℕ :=
  iterList (fun p : (List Bool × ℕ) × List ℕ ↦
      sgsStepList permSize chainLen indexBound genG decK p.1.1 p.1.2 p.2)
    (fun x ↦ initTable (chainLen x + permSize x) (indexBound x + permSize x + 1) (permSize x))
    w steps

/-- Uniform Furst–Hopcroft–Luks polynomial-time accessible Schreier–Sims algorithm
(`prelim.tex:203-215`): builds a fixed-capacity transversal table for the concatenated chain
`K_0 ≥ ... ≥ K_l ≥ H_1 ⊓ K_l ≥ ... ≥ H_N ⊓ K_l = ⊥` and outputs the `N * B` tail slices from
levels `i ≥ l`. -/
def accessibleSgsConsAlg (permSize chainLen indexBound : List Bool → ℕ)
    (genG : List Bool → List ℕ) (decK : (List Bool × ℕ) × List ℕ → Bool)
    (w : List Bool) : List ℕ :=
  let N := permSize w; let l := chainLen w; let L := l + N; let B := indexBound w + N + 1
  let tbl := sgsIterTable permSize chainLen indexBound genG decK w ((genG w).length / N + L * B)
  (List.range (N * B * N)).map fun idx ↦
    let slot := idx / N; let x := idx % N; let i := l + slot / B; let c := slot % B
    if slotFlag tbl B N i c = 1 then tbl.getD ((i * B + c) * (N + 1) + 1 + x) 0 else x

private lemma computableInPolyTime_chainMem {decK : (List Bool × ℕ) × List ℕ → Bool}
    (hdecK : FP (eP (eP eId eU) eL) encBool decK) :
    FP (eP (eP (eP eId eU) eU) eL) encBool
      (fun p ↦ chainMem decK p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let e1 := eP eId eU; let e2 := eP e1 eU; let e3 := eP e2 eL
  have hw := ((fpFst e2 eL).comp (fpFst e1 eU)).comp (fpFst eId eU)
  have hl := ((fpFst e2 eL).comp (fpFst e1 eU)).comp (fpSnd eId eU)
  have hi := (fpFst e2 eL).comp (fpSnd e1 eU); have hh := fpSnd e2 eL
  have hP := fp_eqB (fp_getD ((fpFst e3 eU).comp hh) (fpSnd e3 eU)) (fp_toBin (fpSnd e3 eU))
  exact (fpIte (fp_lt hi hl) (((hw.prodMk hi).prodMk hh).comp hdecK)
    ((fp_sub (fp_succ hi) hl).forall_lt hP)).of_eq fun _ ↦ by simp [chainMem]

private lemma siftInit_spec (N : ℕ) (g₀ : List ℕ) :
    (siftInit N g₀).length = N + 2 ∧ ∀ v ∈ siftInit N g₀, v ≤ N := by
  refine ⟨by simp [siftInit], fun v hv ↦ ?_⟩
  simp only [siftInit, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨_, _, rfl⟩; split_ifs <;> simp

private lemma siftStepList_spec (permSize chainLen indexBound : List Bool → ℕ)
    (decK : (List Bool × ℕ) × List ℕ → Bool) (w : List Bool) (tbl : List ℕ) {i : ℕ}
    (hi : i < chainLen w + permSize w) {st : List ℕ} (hlen : st.length = permSize w + 2)
    (hle : ∀ v ∈ st, v ≤ chainLen w + permSize w + permSize w + 1) :
    let st' := siftStepList permSize chainLen indexBound decK w tbl i st
    st'.length = permSize w + 2 ∧ ∀ v ∈ st', v ≤ chainLen w + permSize w + permSize w + 1 := by
  dsimp only [siftStepList]; split_ifs with h0 hc
  · refine ⟨by simp [permInvMulTable_length], fun v hv ↦ ?_⟩
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · omega
    · omega
    · exact (permInvMulTable_le (permSize w) _ _ hv).trans (by omega)
  · refine ⟨by simp [natListSlice_length], fun v hv ↦ ?_⟩
    simp only [List.mem_cons, mem_natListSlice] at hv
    rcases hv with rfl | rfl | ⟨x, hx, rfl⟩
    · omega
    · omega
    · have hxlt : 2 + x < st.length := by omega
      rw [show st.getD (2 + x) 0 = st[2 + x]'hxlt by simp [List.getD_eq_getElem?_getD, hxlt]]
      exact hle _ (List.getElem_mem hxlt)
  · exact ⟨hlen, hle⟩

private lemma computableInPolyTime_tableSift {permSize chainLen indexBound : List Bool → ℕ}
    {decK : (List Bool × ℕ) × List ℕ → Bool}
    (hN : FP eId eU permSize) (hl : FP eId eU chainLen) (hB : FP eId eU indexBound)
    (hdecK : FP (eP (eP eId eU) eL) encBool decK) :
    FP (eP (eP eId eL) eL) eL
      (fun x ↦ tableSift permSize chainLen indexBound decK x.1.1 x.1.2 x.2) := by
  let e1 := eP eId eL; let enc0 := eP e1 eL; let enc1 := eP enc0 eU; let encS := eP enc1 eL
  have hw0 := (fpFst e1 eL).comp (fpFst eId eL); have hN0 := hw0.comp hN
  have hinit : FP enc0 eL (fun x ↦ siftInit (permSize x.1.1) x.2) := by
    let hi := fpSnd enc0 eU
    exact (fpBuild (fp_add hN0 (fp_cU 2)) (fpIte (fp_lt hi (fp_cU 2)) (fp_cB 0)
      (fp_toBin (fp_min (fp_getD ((fpFst enc0 eU).comp (fpSnd e1 eL)) (fp_sub hi (fp_cU 2)))
        ((fpFst enc0 eU).comp hN0))))).of_eq fun _ ↦ by simp [siftInit]
  have hstep : FP encS eL (tableSiftStep permSize chainLen indexBound decK) := by
    have hp1 := fpFst enc1 eL; have hw := (hp1.comp (fpFst enc0 eU)).comp hw0
    have htbl := (hp1.comp (fpFst enc0 eU)).comp ((fpFst e1 eL).comp (fpSnd eId eL))
    have hi := hp1.comp (fpSnd enc0 eU); have hst := fpSnd enc1 eL
    have hNs := hw.comp hN; have hBs := fp_succ (fp_add (hw.comp hB) hNs)
    have hg := fp_slice hst (fp_cU 2) hNs; let pf := fpFst encS eU
    have hoff := fp_mul (fp_add (fp_mul (pf.comp hi) (pf.comp hBs)) (fpSnd encS eU))
      (fp_succ (pf.comp hNs))
    have hprodC := (((pf.comp hNs).prodMk (fp_slice (pf.comp htbl) (fp_succ hoff)
      (pf.comp hNs))).prodMk (pf.comp hg)).comp computableInPolyTime_permInvMulTable
    have hc := computableInPolyTime_firstIdx hBs
      ((fp_eqB (fp_getD (pf.comp htbl) hoff) (fp_cB 1)).and
        (((((pf.comp hw).prodMk (pf.comp (hw.comp hl))).prodMk (pf.comp hi)).prodMk hprodC).comp
          (computableInPolyTime_chainMem hdecK)))
    exact (fpIte (fp_eqB (fp_getD hst (fp_cU 0)) (fp_cB 0))
      (fpIte (fp_lt hc hBs)
        (fp_cons (fp_cB 0) (fp_cons (fp_cB 0) (((fpId encS).prodMk hc).comp hprodC)))
        (fp_cons (fp_cB 1) (fp_cons (fp_toBin hi) hg))) hst).of_eq fun _ ↦ by
      simp [tableSiftStep, siftStepList, slotFlag, slotPerm]
  rcases hN.exists_output_length_poly with ⟨PN, hPN⟩
  rcases hl.exists_output_length_poly with ⟨Pl, hPl⟩
  let S : Polynomial ℕ :=
    (PN + Polynomial.C 2) * (Polynomial.C 2 * (Pl + PN + PN + Polynomial.C 1) + Polynomial.C 2)
  refine computableInPolyTime_iterList (fp_add (hw0.comp hl) hN0) hinit hstep S fun x j hj ↦ ?_
  have hinv : ∀ k ≤ chainLen x.1.1 + permSize x.1.1,
      let s := iterList (tableSiftStep permSize chainLen indexBound decK)
        (fun y ↦ siftInit (permSize y.1.1) y.2) x k
      s.length = permSize x.1.1 + 2 ∧
        ∀ v ∈ s, v ≤ chainLen x.1.1 + permSize x.1.1 + permSize x.1.1 + 1 := fun k ↦ by
    induction k with
    | zero =>
      intro _; rw [iterList_zero]
      exact ⟨(siftInit_spec _ _).1, fun v hv ↦ ((siftInit_spec _ _).2 v hv).trans (by omega)⟩
    | succ k ih =>
      intro hk; rw [iterList_succ]; obtain ⟨hslen, hsle⟩ := ih (Nat.le_of_succ_le hk)
      exact siftStepList_spec permSize chainLen indexBound decK x.1.1 x.1.2 hk hslen hsle
  obtain ⟨hslen, hsle⟩ := hinv j hj
  have hlen_w : x.1.1.length ≤ (enc0 x).length := by
    have h1 := length_le_encPair_left eId eL x.1
    have h2 := length_le_encPair_left e1 eL x
    rw [eId, encBits_apply] at h1
    exact h1.trans h2
  have hNle : permSize x.1.1 ≤ PN.eval (enc0 x).length :=
    (show permSize x.1.1 ≤ PN.eval x.1.1.length by
      simpa [eU, encUnary_apply, encBits_apply] using hPN x.1.1).trans
      (poly_nat_eval_mono PN hlen_w)
  have hlle : chainLen x.1.1 ≤ Pl.eval (enc0 x).length :=
    (show chainLen x.1.1 ≤ Pl.eval x.1.1.length by
      simpa [eU, encUnary_apply, encBits_apply] using hPl x.1.1).trans
      (poly_nat_eval_mono Pl hlen_w)
  refine (length_encodeBinaryNatList_le_poly _ _ hsle).trans ?_
  rw [hslen]; dsimp only [S, enc0, e1] at hNle hlle ⊢
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma initTable_spec (L B N : ℕ) :
    (initTable L B N).length = L * B * (N + 1) ∧ ∀ v ∈ initTable L B N, v ≤ N + 1 := by
  refine ⟨by simp [initTable], fun v hv ↦ ?_⟩
  simp only [initTable, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨idx, _, rfl⟩
  have hmod : idx % (N + 1) < N + 1 := Nat.mod_lt idx (Nat.succ_pos N)
  split_ifs <;> omega

private lemma tableInsert_spec (tbl : List ℕ) (L B N lvl c : ℕ) (r : List ℕ) :
    (tableInsert tbl L B N lvl c r).length = L * B * (N + 1) ∧
      ∀ v ∈ tableInsert tbl L B N lvl c r, v ≤ N + 1 := by
  refine ⟨by simp [tableInsert], fun v hv ↦ ?_⟩
  simp only [tableInsert, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨_, _, rfl⟩; split_ifs <;> simp

private lemma sgsStepList_spec (permSize chainLen indexBound : List Bool → ℕ)
    (genG : List Bool → List ℕ) (decK : (List Bool × ℕ) × List ℕ → Bool) (w : List Bool) (t : ℕ)
    {tbl : List ℕ}
    (h : tbl.length = (chainLen w + permSize w) * (indexBound w + permSize w + 1) *
        (permSize w + 1) ∧ ∀ v ∈ tbl, v ≤ permSize w + 1) :
    let tbl' := sgsStepList permSize chainLen indexBound genG decK w t tbl
    tbl'.length = (chainLen w + permSize w) * (indexBound w + permSize w + 1) *
        (permSize w + 1) ∧ ∀ v ∈ tbl', v ≤ permSize w + 1 := by
  dsimp only [sgsStepList, siftTryInsert]; split_ifs <;> first | exact tableInsert_spec .. | exact h

private lemma computableInPolyTime_siftTryInsert {permSize chainLen indexBound : List Bool → ℕ}
    {decK : (List Bool × ℕ) × List ℕ → Bool}
    (hN : FP eId eU permSize) (hl : FP eId eU chainLen) (hB : FP eId eU indexBound)
    (hdecK : FP (eP (eP eId eU) eL) encBool decK) :
    FP (eP (eP eId eL) eL) eL
      (fun x ↦ siftTryInsert permSize chainLen indexBound decK x.1.1 x.1.2 x.2) := by
  let e1 := eP eId eL; let enc0 := eP e1 eL; let pf := fpFst enc0 eU; let ps := fpSnd enc0 eU
  have hw := (fpFst e1 eL).comp (fpFst eId eL); have htbl := (fpFst e1 eL).comp (fpSnd eId eL)
  have hN0 := hw.comp hN; have hL0 := fp_add (hw.comp hl) hN0
  have hB0 := fp_succ (fp_add (hw.comp hB) hN0)
  have hres := computableInPolyTime_tableSift hN hl hB hdecK
  have hlvl := fp_min (fp_getD hres (fp_cU 1)) hL0
  have hc := computableInPolyTime_firstIdx hB0
    (fp_eqB (fp_getD (pf.comp htbl)
      (fp_mul (fp_add (fp_mul (pf.comp hlvl) (pf.comp hB0)) ps) (fp_succ (pf.comp hN0)))) (fp_cB 0))
  have hr := fp_slice hres (fp_cU 2) hN0
  have hN1 := fp_succ (pf.comp hN0); have ho := fp_mod ps hN1
  have hins := fpBuild (fp_mul (fp_mul hL0 hB0) (fp_succ hN0))
    (fpIte (fp_eq (fp_div ps hN1) (fp_add (fp_mul (pf.comp hlvl) (pf.comp hB0)) (pf.comp hc)))
      (fpIte (fp_eq ho (fp_cU 0)) (fp_cB 1)
        (fp_toBin (fp_min (fp_getD (pf.comp hr) (fp_sub ho (fp_cU 1))) (pf.comp hN0))))
      (fp_toBin (fp_min (fp_getD (pf.comp htbl) ps) hN1)))
  exact (fpIte (fp_eqB (fp_getD hres (fp_cU 0)) (fp_cB 1))
    (fpIte (fp_lt hc hB0) hins htbl) htbl).of_eq fun _ ↦ by
      simp [siftTryInsert, tableInsert, slotFlag]

/-- `accessibleSgsConsAlg` runs in deterministic polynomial time (`Turing.MultiTapeTM`). -/
theorem accessibleSgsConsAlg_computableInPolyTime
    {permSize chainLen indexBound : List Bool → ℕ}
    {genG : List Bool → List ℕ} {decK : (List Bool × ℕ) × List ℕ → Bool}
    (hN : ComputableInPolyTime permSize encBits encUnary)
    (hl : ComputableInPolyTime chainLen encBits encUnary)
    (hB : ComputableInPolyTime indexBound encBits encUnary)
    (hgenG : ComputableInPolyTime genG encBits encNatList)
    (hdecK : ComputableInPolyTime decK (encPair (encPair encBits encUnary) encNatList) encBool) :
    ComputableInPolyTime (accessibleSgsConsAlg permSize chainLen indexBound genG decK)
      encBits encNatList := by
  have hN : FP eId eU permSize := hN
  have hl : FP eId eU chainLen := hl
  have hB : FP eId eU indexBound := hB
  have hgenG : FP eId eL genG := hgenG
  have hdecK : FP (eP (eP eId eU) eL) encBool decK := hdecK
  let enc1 := eP eId eU; let encS := eP enc1 eL
  have hL := fp_add hl hN; have hB' := fp_succ (fp_add hB hN)
  have hM0 := fp_div (hgenG.comp computableInPolyTime_length_binNatList) hN
  have hLB := fp_mul hL hB'
  have hinit : FP eId eL (fun w ↦
      initTable (chainLen w + permSize w) (indexBound w + permSize w + 1) (permSize w)) := by
    let pf := fpFst eId eU; let ps := fpSnd eId eU; have hN1 := fp_succ (pf.comp hN)
    have ho := fp_mod ps hN1
    exact (fpBuild (fp_mul hLB (fp_succ hN)) (fp_toBin (fpIte (fp_eq (fp_mod (fp_div ps hN1)
      (pf.comp hB')) (fp_cU 0)) (fpIte (fp_eq ho (fp_cU 0)) (fp_cU 1) (fp_sub ho (fp_cU 1)))
      (fp_cU 0)))).of_eq fun _ ↦ by simp [initTable]
  have hstep : FP encS eL
      (fun p ↦ sgsStepList permSize chainLen indexBound genG decK p.1.1 p.1.2 p.2) := by
    have hw := (fpFst enc1 eL).comp (fpFst eId eU); have ht := (fpFst enc1 eL).comp (fpSnd eId eU)
    have htbl := fpSnd enc1 eL; have hNs := hw.comp hN; have hLBs := hw.comp hLB
    have htry := computableInPolyTime_siftTryInsert hN hl hB hdecK
    have hg1 := fp_slice (hw.comp hgenG) (fp_mul ht hNs) hNs
    have hbr1 := fpIte ((hNs.prodMk hg1).comp computableInPolyTime_isValidPermTable)
      (((hw.prodMk htbl).prodMk hg1).comp htry) htbl
    let pf := fpFst encS eU; let ps := fpSnd encS eU; have hN1 := pf.comp hNs
    have htbl1 := pf.comp htbl
    have hoff1 := fp_mul (fp_div ps (pf.comp hLBs)) (fp_succ hN1)
    have hoff2 := fp_mul (fp_mod ps (pf.comp hLBs)) (fp_succ hN1)
    have hmulP := ((hN1.prodMk (fp_slice htbl1 (fp_succ hoff1) hN1)).prodMk
      (fp_slice htbl1 (fp_succ hoff2) hN1)).comp computableInPolyTime_permMulTable
    have hfailP := fp_eqB (fp_getD ((((pf.comp hw).prodMk htbl1).prodMk hmulP).comp
      (computableInPolyTime_tableSift hN hl hB hdecK)) (fp_cU 0)) (fp_cB 1)
    have hSS := hLBs.comp computableInPolyTime_sq_unary
    have hp := computableInPolyTime_firstIdx hSS
      (((fp_eqB (fp_getD htbl1 hoff1) (fp_cB 1)).and (fp_eqB (fp_getD htbl1 hoff2) (fp_cB 1))).and
        hfailP)
    exact (fpIte (fp_lt ht (hw.comp hM0)) hbr1 (fpIte (fp_lt hp hSS)
      (((hw.prodMk htbl).prodMk (((fpId encS).prodMk hp).comp hmulP)).comp htry) htbl)).of_eq
      fun _ ↦ by simp [sgsStepList]
  rcases hN.exists_output_length_poly with ⟨PN, hPN⟩
  rcases hl.exists_output_length_poly with ⟨Pl, hPl⟩
  rcases hB.exists_output_length_poly with ⟨PB, hPB⟩
  let S : Polynomial ℕ :=
    (Pl + PN) * (PB + PN + Polynomial.C 1) * (PN + Polynomial.C 1) *
      (Polynomial.C 2 * (PN + Polynomial.C 1) + Polynomial.C 2)
  have htblFinal : FP eId eL (fun w ↦ sgsIterTable permSize chainLen indexBound genG decK w
      ((genG w).length / permSize w +
        (chainLen w + permSize w) * (indexBound w + permSize w + 1))) := by
    refine computableInPolyTime_iterList (fp_add hM0 hLB) hinit hstep S fun w j _ ↦ ?_
    have hinv : ∀ k, let t := sgsIterTable permSize chainLen indexBound genG decK w k
        t.length = (chainLen w + permSize w) * (indexBound w + permSize w + 1) *
          (permSize w + 1) ∧ ∀ v ∈ t, v ≤ permSize w + 1 := fun k ↦ by
      induction k with
      | zero => dsimp only [sgsIterTable]; rw [iterList_zero]; exact initTable_spec _ _ _
      | succ k ih =>
        dsimp only [sgsIterTable]; rw [iterList_succ]
        exact sgsStepList_spec permSize chainLen indexBound genG decK w k ih
    obtain ⟨htlen, htle⟩ := hinv j
    have hNle : permSize w ≤ PN.eval w.length := by
      simpa [encUnary_apply, encBits_apply] using hPN w
    have hlle : chainLen w ≤ Pl.eval w.length := by
      simpa [encUnary_apply, encBits_apply] using hPl w
    have hBle : indexBound w ≤ PB.eval w.length := by
      simpa [encUnary_apply, encBits_apply] using hPB w
    refine (length_encodeBinaryNatList_le_poly _ _ htle).trans ?_
    rw [htlen]
    simp only [S, eId, encBits_apply, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  let pf := fpFst eId eU; let ps := fpSnd eId eU; have hN1 := pf.comp hN; have hB1 := pf.comp hB'
  have hslot := fp_div ps hN1; have hx := fp_mod ps hN1
  have hoff := fp_mul (fp_add (fp_mul (fp_add (pf.comp hl) (fp_div hslot hB1)) hB1)
    (fp_mod hslot hB1)) (fp_succ hN1)
  have htblE := pf.comp htblFinal
  exact (fpBuild (fp_mul (fp_mul hN hB') hN) (fpIte (fp_eqB (fp_getD htblE hoff) (fp_cB 1))
    (fp_getD htblE (fp_add (fp_succ hoff) hx)) (fp_toBin hx))).of_eq fun _ ↦ by
      simp [accessibleSgsConsAlg, slotFlag]

private def fullChain {N l : ℕ} (Kc : Fin (l + 1) → Subgroup (Equiv.Perm (Fin N)))
    (G : Subgroup (Equiv.Perm (Fin N))) (i : Fin (l + N + 1)) : Subgroup (Equiv.Perm (Fin N)) :=
  if h : i.val ≤ l then Kc ⟨i.val, Nat.lt_succ_of_le h⟩
  else pointStabChain G ⟨i.val - l, by omega⟩ ⊓ Kc ⟨l, Nat.lt_succ_self l⟩

private noncomputable def tableLevelSet (tbl : List ℕ) (L B N : ℕ) (i : Fin L) :
    Finset (Equiv.Perm (Fin N)) :=
  ((List.range B).filterMap fun c ↦
    if slotFlag tbl B N i.val c = 1 then natListToPerm N (slotPerm tbl B N i.val c)
    else none).toFinset

private def occCount (tbl : List ℕ) (L B N : ℕ) : ℕ :=
  ((List.range (L * B)).filter fun s ↦ decide (tbl.getD (s * (N + 1)) 0 = 1)).length

private lemma occCount_le (tbl : List ℕ) (L B N : ℕ) : occCount tbl L B N ≤ L * B :=
  (List.length_filter_le _ _).trans (by simp)

private lemma mem_tableLevelSet_iff {tbl : List ℕ} {L B N : ℕ} {i : Fin L}
    {σ : Equiv.Perm (Fin N)} :
    σ ∈ tableLevelSet tbl L B N i ↔
      ∃ c < B, slotFlag tbl B N i.val c = 1 ∧ slotPerm tbl B N i.val c = permToNatList σ := by
  simp only [tableLevelSet, List.mem_toFinset, List.mem_filterMap, List.mem_range]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun ⟨c, hc, hf, hp⟩ ↦
    ⟨c, hc, by simp only [hf, ↓reduceIte, hp, natListToPerm_permToNatList]⟩⟩
  by_cases hf : slotFlag tbl B N i.val c = 1
  · simp only [hf, ↓reduceIte] at h; exact ⟨c, hc, hf, (natListToPerm_eq_some_iff.mp h).symm⟩
  · simp only [hf, ↓reduceIte] at h; cases h

private structure TableInv {N L : ℕ} (B : ℕ) (C : Fin (L + 1) → Subgroup (Equiv.Perm (Fin N)))
    (tbl : List ℕ) : Prop where
  len : tbl.length = L * B * (N + 1)
  le_N1 : ∀ v ∈ tbl, v ≤ N + 1
  flag_bin : ∀ i < L, ∀ c < B, slotFlag tbl B N i c = 0 ∨ slotFlag tbl B N i c = 1
  col0 : ∀ i < L, slotFlag tbl B N i 0 = 1 ∧
    slotPerm tbl B N i 0 = permToNatList (1 : Equiv.Perm (Fin N))
  valid : ∀ i (hi : i < L), ∀ c < B, slotFlag tbl B N i c = 1 →
    ∃ σ : Equiv.Perm (Fin N), slotPerm tbl B N i c = permToNatList σ ∧
      σ ∈ C ⟨i, Nat.lt_succ_of_lt hi⟩
  distinct : ∀ i (hi : i < L), ∀ c₁ < B, ∀ c₂ < B,
    slotFlag tbl B N i c₁ = 1 → slotFlag tbl B N i c₂ = 1 →
    ∀ σ₁ σ₂ : Equiv.Perm (Fin N),
      slotPerm tbl B N i c₁ = permToNatList σ₁ → slotPerm tbl B N i c₂ = permToNatList σ₂ →
      σ₁⁻¹ * σ₂ ∈ C ⟨i + 1, Nat.succ_lt_succ hi⟩ → c₁ = c₂

private lemma TableInv.isPartialSGS {N L B : ℕ} {C : Fin (L + 1) → Subgroup (Equiv.Perm (Fin N))}
    {tbl : List ℕ} (hinv : TableInv B C tbl) (hanti : Antitone C) (hB : 0 < B) :
    IsPartialSGS C (tableLevelSet tbl L B N) := by
  rw [isPartialSGS_def]
  refine ⟨hanti, fun i σ hσ ↦ ?_, fun i ↦ mem_tableLevelSet_iff.mpr ⟨0, hB, hinv.col0 i.val i.isLt⟩,
    fun i σ₁ h₁ σ₂ h₂ hmul ↦ ?_⟩
  · obtain ⟨c, hc, hf, hp⟩ := mem_tableLevelSet_iff.mp hσ
    obtain ⟨τ, hτp, hτC⟩ := hinv.valid i.val i.isLt c hc hf
    exact (permToNatList_injective (hp.symm.trans hτp)) ▸ hτC
  · obtain ⟨c₁, hc₁, hf₁, hp₁⟩ := mem_tableLevelSet_iff.mp h₁
    obtain ⟨c₂, hc₂, hf₂, hp₂⟩ := mem_tableLevelSet_iff.mp h₂
    have heq := hinv.distinct i.val i.isLt c₁ hc₁ c₂ hc₂ hf₁ hf₂ σ₁ σ₂ hp₁ hp₂ hmul
    exact permToNatList_injective (hp₁.symm.trans (heq ▸ hp₂))

private lemma TableInv.exists_empty_col {N L B : ℕ}
    {C : Fin (L + 1) → Subgroup (Equiv.Perm (Fin N))} {tbl : List ℕ}
    (hinv : TableInv B C tbl) {i : Fin L} (hidx : (C i.succ).relIndex (C i.castSucc) < B) :
    ∃ c < B, slotFlag tbl B N i.val c = 0 := by
  classical
  by_contra hno; push Not at hno
  have h1 : ∀ c : Fin B, slotFlag tbl B N i.val c.val = 1 := fun c ↦
    (hinv.flag_bin i.val i.isLt c.val c.isLt).resolve_left (hno c.val c.isLt)
  let pick : Fin B → Equiv.Perm (Fin N) :=
    fun c ↦ (hinv.valid i.val i.isLt c.val c.isLt (h1 c)).choose
  have hpick : ∀ c : Fin B, slotPerm tbl B N i.val c.val = permToNatList (pick c) ∧
      pick c ∈ C i.castSucc := fun c ↦ (hinv.valid i.val i.isLt c.val c.isLt (h1 c)).choose_spec
  let f : Fin B → ↥(C i.castSucc) ⧸ (C i.succ).subgroupOf (C i.castSucc) :=
    fun c ↦ Quotient.mk'' ⟨pick c, (hpick c).2⟩
  have hinj : Function.Injective f := fun c₁ c₂ hq ↦ by
    have hrel := Quotient.exact' hq
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel
    exact Fin.ext (hinv.distinct i.val i.isLt c₁.val c₁.isLt c₂.val c₂.isLt (h1 c₁) (h1 c₂)
      (pick c₁) (pick c₂) (hpick c₁).1 (hpick c₂).1 hrel)
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin] at hle; change B ≤ (C i.succ).relIndex (C i.castSucc) at hle; omega

private lemma TableInv.one_le_occCount {N L B : ℕ}
    {C : Fin (L + 1) → Subgroup (Equiv.Perm (Fin N))} {tbl : List ℕ}
    (hinv : TableInv B C tbl) (hL : 0 < L) (hB : 0 < B) : 1 ≤ occCount tbl L B N :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mul_pos hL hB),
    decide_eq_true (by simpa [slotFlag] using (hinv.col0 0 hL).1)⟩)

private lemma tableInv_initTable {N L B : ℕ} (hB : 0 < B)
    (C : Fin (L + 1) → Subgroup (Equiv.Perm (Fin N))) : TableInv B C (initTable L B N) := by
  have hget : ∀ i < L, ∀ c < B, ∀ o < N + 1,
      (initTable L B N).getD ((i * B + c) * (N + 1) + o) 0 =
        if c = 0 then (if o = 0 then 1 else o - 1) else 0 := fun i hi c hc o ho ↦ by
    obtain ⟨hs, _, hms⟩ := block_idx_spec hi hc
    obtain ⟨hidx, hdiv, hmod⟩ := block_idx_spec hs ho
    rw [initTable, map_range_getD _ _ _ hidx]; simp only [hdiv, hmod, hms]
  have hflag : ∀ i < L, ∀ c < B, slotFlag (initTable L B N) B N i c = if c = 0 then 1 else 0 :=
    fun i hi c hc ↦ by simpa [slotFlag] using hget i hi c hc 0 (Nat.succ_pos N)
  have hperm0 : ∀ i < L,
      slotPerm (initTable L B N) B N i 0 = permToNatList (1 : Equiv.Perm (Fin N)) := fun i hi ↦
    List.ext_getElem (by rw [slotPerm, natListSlice_length, permToNatList_length]) fun x hx _ ↦ by
      have hxN : x < N := by rw [slotPerm, natListSlice_length] at hx; exact hx
      have h1 := hget i hi 0 hB (x + 1) (Nat.succ_lt_succ hxN)
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at h1
      rw [slotPerm_getElem, permToNatList_getElem]
      simpa [add_assoc, add_comm] using h1
  refine ⟨(initTable_spec L B N).1, (initTable_spec L B N).2, fun i hi c hc ↦ by
      rw [hflag i hi c hc]; split_ifs <;> simp,
    fun i hi ↦ ⟨by rw [hflag i hi 0 hB]; simp, hperm0 i hi⟩,
    fun i hi c hc hf ↦ by
      rw [hflag i hi c hc] at hf; by_cases hc0 : c = 0
      · subst hc0; exact ⟨1, hperm0 i hi, (C _).one_mem⟩
      · simp [hc0] at hf,
    fun i hi c₁ hc₁ c₂ hc₂ hf₁ hf₂ _ _ _ _ _ ↦ by
      rw [hflag i hi c₁ hc₁] at hf₁; rw [hflag i hi c₂ hc₂] at hf₂
      by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0 <;> simp_all⟩

private lemma tableInsert_preserves {N L B : ℕ} {C : Fin (L + 1) → Subgroup (Equiv.Perm (Fin N))}
    {tbl : List ℕ} (hinv : TableInv B C tbl) {lvl c : ℕ} (hlvl : lvl < L) (hc : c < B)
    (h0 : slotFlag tbl B N lvl c = 0) {r : Equiv.Perm (Fin N)}
    (hrC : r ∈ C ⟨lvl, Nat.lt_succ_of_lt hlvl⟩)
    (hrNew : ∀ σ ∈ tableLevelSet tbl L B N ⟨lvl, hlvl⟩,
      σ⁻¹ * r ∉ C ⟨lvl + 1, Nat.succ_lt_succ hlvl⟩) :
    let tbl' := tableInsert tbl L B N lvl c (permToNatList r)
    TableInv B C tbl' ∧
      (∀ j : Fin L, tableLevelSet tbl L B N j ⊆ tableLevelSet tbl' L B N j) ∧
      r ∈ tableLevelSet tbl' L B N ⟨lvl, hlvl⟩ ∧ occCount tbl' L B N = occCount tbl L B N + 1 := by
  intro tbl'
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hc
  have hget : ∀ i < L, ∀ c' < B, ∀ o < N + 1,
      tbl'.getD ((i * B + c') * (N + 1) + o) 0 =
        if i = lvl ∧ c' = c then (if o = 0 then 1 else (permToNatList r).getD (o - 1) 0)
        else tbl.getD ((i * B + c') * (N + 1) + o) 0 := fun i hi c' hc' o ho ↦ by
    obtain ⟨hs, hds, hms⟩ := block_idx_spec hi hc'
    obtain ⟨hidx, hdiv, hmod⟩ := block_idx_spec hs ho
    obtain ⟨_, hdl, hml⟩ := block_idx_spec hlvl hc
    have hseq : (i * B + c' = lvl * B + c) ↔ (i = lvl ∧ c' = c) :=
      ⟨fun h ↦ ⟨by rw [← hds, h, hdl], by rw [← hms, h, hml]⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    rw [show tbl' = tableInsert tbl L B N lvl c (permToNatList r) from rfl, tableInsert,
      map_range_getD _ _ _ hidx]
    simp only [hdiv, hmod, hseq]
    split_ifs with heq ho0
    · rfl
    · have hlt : o - 1 < N := by omega
      rw [permToNatList_getD r ⟨o - 1, hlt⟩, Nat.min_eq_left (Nat.le_of_lt (r ⟨o - 1, hlt⟩).isLt)]
    · have hlt : (i * B + c') * (N + 1) + o < tbl.length := hinv.len.symm ▸ hidx
      rw [show tbl.getD ((i * B + c') * (N + 1) + o) 0 = tbl[(i * B + c') * (N + 1) + o]'hlt by
        simp [List.getD_eq_getElem?_getD, hlt]]
      exact Nat.min_eq_left (hinv.le_N1 _ (List.getElem_mem hlt))
  have hflag : ∀ i < L, ∀ c' < B,
      slotFlag tbl' B N i c' = if i = lvl ∧ c' = c then 1 else slotFlag tbl B N i c' :=
    fun i hi c' hc' ↦ by simpa [slotFlag] using hget i hi c' hc' 0 (Nat.succ_pos N)
  have hperm_eq : ∀ i < L, ∀ c' < B, ¬(i = lvl ∧ c' = c) →
      slotPerm tbl' B N i c' = slotPerm tbl B N i c' := fun i hi c' hc' hne ↦
    List.ext_getElem (by simp [slotPerm, natListSlice_length]) fun x hx _ ↦ by
      have hxN : x < N := by simpa [slotPerm, natListSlice_length] using hx
      have h1 := hget i hi c' hc' (x + 1) (Nat.succ_lt_succ hxN)
      simp only [hne, ↓reduceIte] at h1
      rw [slotPerm_getElem, slotPerm_getElem]
      simpa [add_assoc, add_comm] using h1
  have hperm_new : slotPerm tbl' B N lvl c = permToNatList r :=
    List.ext_getElem (by rw [slotPerm, natListSlice_length, permToNatList_length]) fun x hx _ ↦ by
      have hxN : x < N := by simpa [slotPerm, natListSlice_length] using hx
      have h1 := hget lvl hlvl c hc (x + 1) (Nat.succ_lt_succ hxN)
      simp only [and_self, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at h1
      rw [permToNatList_getD r ⟨x, hxN⟩] at h1
      rw [slotPerm_getElem, permToNatList_getElem]
      simpa [add_assoc, add_comm] using h1
  have hcne0 : c ≠ 0 := fun h ↦ by have := (hinv.col0 lvl hlvl).1; rw [h] at h0; omega
  have hinv' : TableInv B C tbl' :=
    ⟨(tableInsert_spec ..).1, (tableInsert_spec ..).2,
      fun i hi c' hc' ↦ by
        rw [hflag i hi c' hc']; split_ifs
        · exact Or.inr rfl
        · exact hinv.flag_bin i hi c' hc',
      fun i hi ↦ ⟨by rw [hflag i hi 0 hBpos]; simp [hcne0.symm, (hinv.col0 i hi).1],
        by rw [hperm_eq i hi 0 hBpos (fun h ↦ hcne0 h.2.symm)]; exact (hinv.col0 i hi).2⟩,
      fun i hi c' hc' hf ↦ by
        rw [hflag i hi c' hc'] at hf; split_ifs at hf with h
        · obtain ⟨rfl, rfl⟩ := h; exact ⟨r, hperm_new, hrC⟩
        · rw [hperm_eq i hi c' hc' h]; exact hinv.valid i hi c' hc' hf,
      fun i hi c₁ hc₁ c₂ hc₂ hf₁ hf₂ σ₁ σ₂ hp₁ hp₂ hmul ↦ by
        rw [hflag i hi c₁ hc₁] at hf₁; rw [hflag i hi c₂ hc₂] at hf₂
        by_cases h1 : i = lvl ∧ c₁ = c <;> by_cases h2 : i = lvl ∧ c₂ = c
        · exact h1.2.trans h2.2.symm
        · simp only [h2, ↓reduceIte] at hf₂
          rcases h1 with ⟨hi_eq, hc1_eq⟩; subst hi_eq hc1_eq
          rw [hperm_new] at hp₁; rw [hperm_eq i hi c₂ hc₂ h2] at hp₂
          have hσ₁ : σ₁ = r := permToNatList_injective hp₁.symm
          have hσ₂ : σ₂ ∈ tableLevelSet tbl L B N ⟨i, hi⟩ :=
            mem_tableLevelSet_iff.mpr ⟨c₂, hc₂, hf₂, hp₂⟩
          have hbad : σ₂⁻¹ * r ∈ C ⟨i + 1, Nat.succ_lt_succ hi⟩ := by
            rw [show σ₂⁻¹ * r = (σ₁⁻¹ * σ₂)⁻¹ by rw [hσ₁]; group]; exact (C _).inv_mem hmul
          exact (hrNew σ₂ hσ₂ hbad).elim
        · simp only [h1, ↓reduceIte] at hf₁
          rcases h2 with ⟨hi_eq, hc2_eq⟩; subst hi_eq hc2_eq
          rw [hperm_new] at hp₂; rw [hperm_eq i hi c₁ hc₁ h1] at hp₁
          have hσ₂ : σ₂ = r := permToNatList_injective hp₂.symm
          have hσ₁ : σ₁ ∈ tableLevelSet tbl L B N ⟨i, hi⟩ :=
            mem_tableLevelSet_iff.mpr ⟨c₁, hc₁, hf₁, hp₁⟩
          exact (hrNew σ₁ hσ₁ (hσ₂ ▸ hmul)).elim
        · simp only [h1, h2, ↓reduceIte] at hf₁ hf₂
          rw [hperm_eq i hi c₁ hc₁ h1] at hp₁; rw [hperm_eq i hi c₂ hc₂ h2] at hp₂
          exact hinv.distinct i hi c₁ hc₁ c₂ hc₂ hf₁ hf₂ σ₁ σ₂ hp₁ hp₂ hmul⟩
  have hsub : ∀ j : Fin L, tableLevelSet tbl L B N j ⊆ tableLevelSet tbl' L B N j := fun j σ hσ ↦ by
    obtain ⟨c', hc', hf, hp⟩ := mem_tableLevelSet_iff.mp hσ
    have hne : ¬(j.val = lvl ∧ c' = c) := fun ⟨h1, h2⟩ ↦ by rw [h1, h2] at hf; omega
    exact mem_tableLevelSet_iff.mpr ⟨c', hc', by rw [hflag j.val j.isLt c' hc']; simp [hne, hf],
      by rw [hperm_eq j.val j.isLt c' hc' hne, hp]⟩
  have hr_mem : r ∈ tableLevelSet tbl' L B N ⟨lvl, hlvl⟩ :=
    mem_tableLevelSet_iff.mpr ⟨c, hc, by rw [hflag lvl hlvl c hc]; simp, hperm_new⟩
  have hocc : occCount tbl' L B N = occCount tbl L B N + 1 := by
    let F := ((List.range (L * B)).filter fun s ↦ decide (tbl.getD (s * (N + 1)) 0 = 1)).toFinset
    let F' := ((List.range (L * B)).filter fun s ↦ decide (tbl'.getD (s * (N + 1)) 0 = 1)).toFinset
    have hF' : F' = insert (lvl * B + c) F := by
      ext s; simp only [F, F', List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Finset.mem_insert]
      constructor
      · rintro ⟨hs, h1⟩
        have hdi : s / B < L := (Nat.div_lt_iff_lt_mul hBpos).mpr hs
        have hmi : s % B < B := Nat.mod_lt s hBpos
        have hseq : (s / B) * B + s % B = s := by rw [mul_comm, Nat.div_add_mod]
        have hf : tbl'.getD (s * (N + 1)) 0 =
            if s / B = lvl ∧ s % B = c then 1 else tbl.getD (s * (N + 1)) 0 := by
          simpa [slotFlag, hseq] using hflag (s / B) hdi (s % B) hmi
        rw [hf] at h1
        by_cases heq : s / B = lvl ∧ s % B = c
        · left; rw [← hseq, heq.1, heq.2]
        · right; simp only [heq, ↓reduceIte] at h1; exact ⟨hs, h1⟩
      · rintro (rfl | ⟨hs, h1⟩)
        · exact ⟨(block_idx_spec hlvl hc).1, by
            change slotFlag tbl' B N lvl c = 1; rw [hflag lvl hlvl c hc]; simp⟩
        · have hdi : s / B < L := (Nat.div_lt_iff_lt_mul hBpos).mpr hs
          have hmi : s % B < B := Nat.mod_lt s hBpos
          have hseq : (s / B) * B + s % B = s := by rw [mul_comm, Nat.div_add_mod]
          have hf : tbl'.getD (s * (N + 1)) 0 =
              if s / B = lvl ∧ s % B = c then 1 else tbl.getD (s * (N + 1)) 0 := by
            simpa [slotFlag, hseq] using hflag (s / B) hdi (s % B) hmi
          exact ⟨hs, by rw [hf]; split_ifs <;> first | rfl | exact h1⟩
    have hnot : lvl * B + c ∉ F := by
      simp only [F, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, not_and]
      intro _; change slotFlag tbl B N lvl c ≠ 1; omega
    have hL1 := List.toFinset_card_of_nodup
      ((List.nodup_range (n := L * B)).filter fun s ↦ decide (tbl.getD (s * (N + 1)) 0 = 1))
    have hL2 := List.toFinset_card_of_nodup
      ((List.nodup_range (n := L * B)).filter fun s ↦ decide (tbl'.getD (s * (N + 1)) 0 = 1))
    dsimp only [occCount]; rw [← hL1, ← hL2]
    change F'.card = F.card + 1; rw [hF', Finset.card_insert_of_notMem hnot]
  exact ⟨hinv', hsub, hr_mem, hocc⟩

private lemma chainMem_fullChain_iff {N l : ℕ} {G K : Subgroup (Equiv.Perm (Fin N))}
    {Kc : Fin (l + 1) → Subgroup (Equiv.Perm (Fin N))}
    {decK : (List Bool × ℕ) × List ℕ → Bool} {w : List Bool}
    (hK0 : Kc 0 = G) (hKl : Kc ⟨l, Nat.lt_succ_self l⟩ = K) (hKanti : Antitone Kc)
    (hdec : ∀ i (hi : i < l) (σ : Equiv.Perm (Fin N)), σ ∈ Kc ⟨i, Nat.lt_succ_of_lt hi⟩ →
      (decK ((w, i), permToNatList σ) = true ↔ σ ∈ Kc ⟨i + 1, Nat.succ_lt_succ hi⟩))
    {i : ℕ} (hi : i < l + N) {τ : Equiv.Perm (Fin N)}
    (hτ : τ ∈ fullChain Kc G ⟨i, Nat.lt_succ_of_lt hi⟩) :
    chainMem decK w l i (permToNatList τ) = true ↔
      τ ∈ fullChain Kc G ⟨i + 1, Nat.succ_lt_succ hi⟩ := by
  unfold chainMem
  by_cases hilt : i < l
  · simp only [hilt, ↓reduceIte, fullChain, Nat.le_of_lt hilt, Nat.succ_le_of_lt hilt, ↓reduceDIte]
      at hτ ⊢
    exact hdec i hilt τ hτ
  · simp only [hilt, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    have hnot : ¬(i + 1 ≤ l) := by omega
    simp only [fullChain, hnot, ↓reduceDIte, hKl, Subgroup.mem_inf, pointStabChain, Subgroup.mem_mk]
    have hτGK : τ ∈ G ∧ τ ∈ K := by
      simp only [fullChain] at hτ; split_ifs at hτ with hle
      · have heq : i = l := by omega
        subst heq; rw [hKl] at hτ
        exact ⟨(hK0 ▸ hKanti (Fin.zero_le ⟨i, Nat.lt_succ_self i⟩)) (hKl.symm ▸ hτ), hτ⟩
      · exact ⟨hτ.1.1, hKl ▸ hτ.2⟩
    refine ⟨fun hall ↦ ⟨⟨hτGK.1, fun x hx ↦ Fin.ext (by
        have h1 := hall x.val hx; rwa [permToNatList_getD τ x] at h1)⟩, hτGK.2⟩,
      fun h x hx ↦ ?_⟩
    have hxN : x < N := by omega
    rw [permToNatList_getD τ ⟨x, hxN⟩]; exact congrArg Fin.val (h.1.2 ⟨x, hxN⟩ hx)

private lemma natListSlice_cons2 {N : ℕ} (a b : ℕ) (r : Equiv.Perm (Fin N)) :
    natListSlice (a :: b :: permToNatList r) 2 N = permToNatList r :=
  List.ext_getElem (by rw [natListSlice_length, permToNatList_length]) fun x hx _ ↦ by
    have hxN : x < N := by simpa [natListSlice_length] using hx
    rw [natListSlice_getElem, permToNatList_getElem, show 2 + x = x + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    exact permToNatList_getD r ⟨x, hxN⟩

private lemma tableSift_spec {permSize chainLen indexBound : List Bool → ℕ}
    {decK : (List Bool × ℕ) × List ℕ → Bool} {w : List Bool}
    {G K : Subgroup (Equiv.Perm (Fin (permSize w)))}
    {Kc : Fin (chainLen w + 1) → Subgroup (Equiv.Perm (Fin (permSize w)))}
    (hK0 : Kc 0 = G) (hKl : Kc ⟨chainLen w, Nat.lt_succ_self _⟩ = K) (hKanti : Antitone Kc)
    (hdec : ∀ i (hi : i < chainLen w) (σ : Equiv.Perm (Fin (permSize w))),
      σ ∈ Kc ⟨i, Nat.lt_succ_of_lt hi⟩ →
        (decK ((w, i), permToNatList σ) = true ↔ σ ∈ Kc ⟨i + 1, Nat.succ_lt_succ hi⟩))
    {tbl : List ℕ}
    (hinv : TableInv (indexBound w + permSize w + 1) (fullChain Kc G) tbl)
    (hbot : fullChain Kc G ⟨chainLen w + permSize w, Nat.lt_succ_self _⟩ = ⊥)
    {τ : Equiv.Perm (Fin (permSize w))} (hτ : τ ∈ fullChain Kc G 0) :
    let N := permSize w; let L := chainLen w + N; let B := indexBound w + N + 1
    let res := tableSift permSize chainLen indexBound decK w tbl (permToNatList τ)
    (res.getD 0 0 = 0 ∧ τ ∈ SuffixProdSet (tableLevelSet tbl L B N) 0) ∨
      (res.getD 0 0 = 1 ∧ ∃ (lvl : ℕ) (hlvl : lvl < L) (r : Equiv.Perm (Fin N)),
        res.getD 1 0 = lvl ∧ natListSlice res 2 N = permToNatList r ∧
        r ∈ fullChain Kc G ⟨lvl, Nat.lt_succ_of_lt hlvl⟩ ∧
        (∀ σ ∈ tableLevelSet tbl L B N ⟨lvl, hlvl⟩,
          σ⁻¹ * r ∉ fullChain Kc G ⟨lvl + 1, Nat.succ_lt_succ hlvl⟩) ∧
        (∀ T' : Fin L → Finset (Equiv.Perm (Fin N)),
          (∀ j, tableLevelSet tbl L B N j ⊆ T' j) →
          r ∈ T' ⟨lvl, hlvl⟩ → τ ∈ SuffixProdSet T' 0)) := by
  intro N L B res
  have hBpos : 0 < B := Nat.succ_pos _
  have hstep : ∀ k (hk : k ≤ L),
      let st := iterList (tableSiftStep permSize chainLen indexBound decK)
        (fun x ↦ siftInit (permSize x.1.1) x.2) ((w, tbl), permToNatList τ) k
      (∃ r : Equiv.Perm (Fin N), st = 0 :: 0 :: permToNatList r ∧
          r ∈ fullChain Kc G ⟨k, Nat.lt_succ_of_le hk⟩ ∧
          ∀ T' : Fin L → Finset (Equiv.Perm (Fin N)),
            (∀ j, tableLevelSet tbl L B N j ⊆ T' j) →
            r ∈ SuffixProdSet T' k → τ ∈ SuffixProdSet T' 0) ∨
        (∃ (lvl : ℕ) (hlvl : lvl < L) (r : Equiv.Perm (Fin N)),
          st = 1 :: lvl :: permToNatList r ∧
          r ∈ fullChain Kc G ⟨lvl, Nat.lt_succ_of_lt hlvl⟩ ∧
          (∀ σ ∈ tableLevelSet tbl L B N ⟨lvl, hlvl⟩,
            σ⁻¹ * r ∉ fullChain Kc G ⟨lvl + 1, Nat.succ_lt_succ hlvl⟩) ∧
          ∀ T' : Fin L → Finset (Equiv.Perm (Fin N)),
            (∀ j, tableLevelSet tbl L B N j ⊆ T' j) →
            r ∈ T' ⟨lvl, hlvl⟩ → τ ∈ SuffixProdSet T' 0) := by
    intro k; induction k with
    | zero =>
      intro _
      have hs0 : siftInit N (permToNatList τ) = 0 :: 0 :: permToNatList τ :=
        List.ext_getElem (by simp [siftInit, permToNatList_length, N]) fun idx hidx _ ↦ by
          have hlt : idx < N + 2 := by simpa [siftInit] using hidx
          match idx with
          | 0 => simp [siftInit]
          | 1 => simp [siftInit]
          | j + 2 =>
            have hjN : j < N := by omega
            have h1 := map_range_getD (N + 2)
              (fun i ↦ if i < 2 then 0 else min ((permToNatList τ).getD (i - 2) 0) N) 0 hlt
            simp only [show ¬(j + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel,
              permToNatList_getD τ ⟨j, hjN⟩] at h1
            rw [Nat.min_eq_left (Nat.le_of_lt (τ ⟨j, hjN⟩).isLt)] at h1
            have h2 : (siftInit N (permToNatList τ))[j + 2]'hidx = (τ ⟨j, hjN⟩).val := by
              rw [← h1]; simp [siftInit, List.getD_eq_getElem?_getD, hlt]
            rw [h2]; simp only [List.getElem_cons_succ]; exact (permToNatList_getElem τ j _).symm
      exact Or.inl ⟨τ, by rw [iterList_zero]; exact hs0, hτ, fun _ _ h ↦ h⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨r, hst, hrC, hlift⟩ | hfail
      · rw [iterList_succ]; dsimp only [tableSiftStep, siftStepList]
        rw [hst]; simp only [List.getD_cons_zero, ↓reduceIte]
        rw [natListSlice_cons2]
        set c := firstIdx B fun c ↦
          decide (slotFlag tbl B N k c = 1) &&
            chainMem decK w (chainLen w) k
              (permInvMulTable N (slotPerm tbl B N k c) (permToNatList r))
        by_cases hc : c < B
        · obtain ⟨hPc, _⟩ := firstIdx_spec hc
          rw [Bool.and_eq_true, decide_eq_true_eq] at hPc
          obtain ⟨σ, hσp, hσC⟩ := hinv.valid k hk c hc hPc.1
          have hσr : σ⁻¹ * r ∈ fullChain Kc G ⟨k, Nat.lt_succ_of_lt hk⟩ :=
            (fullChain Kc G _).mul_mem ((fullChain Kc G _).inv_mem hσC) hrC
          have hmem : σ⁻¹ * r ∈ fullChain Kc G ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
            rw [hσp, permInvMulTable_eq] at hPc
            exact (chainMem_fullChain_iff hK0 hKl hKanti hdec hk hσr).mp hPc.2
          refine Or.inl ⟨σ⁻¹ * r, by
            change (if c < B then
              0 :: 0 :: permInvMulTable N (slotPerm tbl B N k c) (permToNatList r) else _) = _
            simp only [hc, ↓reduceIte]; dsimp only [N, B]; rw [hσp, permInvMulTable_eq], hmem,
            fun T' hsub hu ↦ hlift T' hsub ((mem_suffixProdSet_of_lt hk).mpr
              ⟨σ, hsub ⟨k, hk⟩ (mem_tableLevelSet_iff.mpr ⟨c, hc, hPc.1, hσp⟩),
                σ⁻¹ * r, hu, (mul_inv_cancel_left σ r).symm⟩)⟩
        · refine Or.inr ⟨k, hk, r, by
            change (if c < B then _ else 1 :: k :: permToNatList r) = _
            simp only [hc, ↓reduceIte], hrC, fun σ hσ hmem ↦ ?_,
            fun T' hsub hrT' ↦ hlift T' hsub ((mem_suffixProdSet_of_lt hk).mpr
              ⟨r, hrT', 1, one_mem_suffixProdSet (fun j ↦ hsub j
                (mem_tableLevelSet_iff.mpr ⟨0, hBpos, hinv.col0 j.val j.isLt⟩)) (k + 1),
                (mul_one r).symm⟩)⟩
          obtain ⟨c', hc', hf', hp'⟩ := mem_tableLevelSet_iff.mp hσ
          have hσC : σ ∈ fullChain Kc G ⟨k, Nat.lt_succ_of_lt hk⟩ := by
            obtain ⟨τ', hτ'p, hτ'C⟩ := hinv.valid k hk c' hc' hf'
            exact (permToNatList_injective (hp'.symm.trans hτ'p)) ▸ hτ'C
          have htrue : (decide (slotFlag tbl B N k c' = 1) &&
              chainMem decK w (chainLen w) k (permInvMulTable N (slotPerm tbl B N k c')
                (permToNatList r))) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, hp', permInvMulTable_eq]
            exact ⟨hf', (chainMem_fullChain_iff hK0 hKl hKanti hdec hk
              ((fullChain Kc G _).mul_mem ((fullChain Kc G _).inv_mem hσC) hrC)).mpr hmem⟩
          exact hc (firstIdx_lt_of_exists hc' htrue)
      · rcases hfail with ⟨lvl, hlvl, r, hst, hrC, hrNew, hlift⟩
        rw [iterList_succ]; dsimp only [tableSiftStep, siftStepList]; rw [hst]
        simp only [List.getD_cons_zero, Nat.one_ne_zero, ↓reduceIte]
        exact Or.inr ⟨lvl, hlvl, r, rfl, hrC, hrNew, hlift⟩
  rcases hstep L (le_refl L) with ⟨r, hres, hrC, hlift⟩ | ⟨lvl, hlvl, r, hres, hrC, hrNew, hlift⟩
  · have hr1 : r = 1 := by rw [hbot, Subgroup.mem_bot] at hrC; exact hrC
    have hres' : res = 0 :: 0 :: permToNatList r := hres
    exact Or.inl ⟨by rw [hres']; rfl,
      hlift _ (fun _ ↦ Finset.Subset.rfl) ((mem_suffixProdSet_of_ge (le_refl L)).mpr hr1)⟩
  · have hres' : res = 1 :: lvl :: permToNatList r := hres
    exact Or.inr ⟨by rw [hres']; rfl, lvl, hlvl, r, by rw [hres']; rfl,
      by rw [hres']; exact natListSlice_cons2 1 lvl r, hrC, hrNew, hlift⟩

private lemma siftTryInsert_spec {permSize chainLen indexBound : List Bool → ℕ}
    {decK : (List Bool × ℕ) × List ℕ → Bool} {w : List Bool}
    {G K : Subgroup (Equiv.Perm (Fin (permSize w)))}
    {Kc : Fin (chainLen w + 1) → Subgroup (Equiv.Perm (Fin (permSize w)))}
    (hK0 : Kc 0 = G) (hKl : Kc ⟨chainLen w, Nat.lt_succ_self _⟩ = K) (hKanti : Antitone Kc)
    (hdec : ∀ i (hi : i < chainLen w) (σ : Equiv.Perm (Fin (permSize w))),
      σ ∈ Kc ⟨i, Nat.lt_succ_of_lt hi⟩ →
        (decK ((w, i), permToNatList σ) = true ↔ σ ∈ Kc ⟨i + 1, Nat.succ_lt_succ hi⟩))
    {tbl : List ℕ}
    (hinv : TableInv (indexBound w + permSize w + 1) (fullChain Kc G) tbl)
    (hbot : fullChain Kc G ⟨chainLen w + permSize w, Nat.lt_succ_self _⟩ = ⊥)
    (hidx : ∀ i : Fin (chainLen w + permSize w),
      (fullChain Kc G i.succ).relIndex (fullChain Kc G i.castSucc) < indexBound w + permSize w + 1)
    {τ : Equiv.Perm (Fin (permSize w))} (hτ : τ ∈ fullChain Kc G 0) :
    let N := permSize w; let L := chainLen w + N; let B := indexBound w + N + 1
    let tbl' := siftTryInsert permSize chainLen indexBound decK w tbl (permToNatList τ)
    TableInv B (fullChain Kc G) tbl' ∧
      (∀ j : Fin L, tableLevelSet tbl L B N j ⊆ tableLevelSet tbl' L B N j) ∧
      τ ∈ SuffixProdSet (tableLevelSet tbl' L B N) 0 ∧
      ((tableSift permSize chainLen indexBound decK w tbl (permToNatList τ)).getD 0 0 = 1 →
        occCount tbl' L B N = occCount tbl L B N + 1) := by
  intro N L B tbl'
  rcases tableSift_spec hK0 hKl hKanti hdec hinv hbot hτ with
      ⟨h0, hmem⟩ | ⟨h1, lvl, hlvl, r, hget1, hslice, hrC, hrNew, hlift⟩
  · have hEq : tbl' = tbl := by
      dsimp only [tbl', siftTryInsert]; simp only [show ¬((tableSift permSize chainLen indexBound
        decK w tbl (permToNatList τ)).getD 0 0 = 1) by omega, ↓reduceIte]
    rw [hEq]; exact ⟨hinv, fun _ ↦ Finset.Subset.rfl, hmem, fun h ↦ by omega⟩
  · have hmin : min ((tableSift permSize chainLen indexBound decK w tbl
        (permToNatList τ)).getD 1 0) L = lvl := by rw [hget1]; omega
    obtain ⟨c₀, hc₀, hflag0⟩ := hinv.exists_empty_col (i := ⟨lvl, hlvl⟩) (hidx ⟨lvl, hlvl⟩)
    set c := firstIdx B fun c ↦ decide (slotFlag tbl B N lvl c = 0)
    have hc : c < B := firstIdx_lt_of_exists hc₀ (decide_eq_true hflag0)
    have hfc0 : slotFlag tbl B N lvl c = 0 := of_decide_eq_true (firstIdx_spec hc).1
    have hEq : tbl' = tableInsert tbl L B N lvl c (permToNatList r) := by
      dsimp only [tbl', siftTryInsert, N, L, B] at hc ⊢
      simp only [h1, ↓reduceIte]
      have hmin' : min ((tableSift permSize chainLen indexBound decK w tbl
          (permToNatList τ)).getD 1 0) (chainLen w + permSize w) = lvl := hmin
      rw [hmin', hslice]; simp only [c, N, B] at hc ⊢; simp only [hc, ↓reduceIte]
    obtain ⟨hinv', hsub, hr_mem, hocc⟩ := tableInsert_preserves hinv hlvl hc hfc0 hrC hrNew
    rw [hEq]; exact ⟨hinv', hsub, hlift _ hsub hr_mem, fun _ ↦ hocc⟩

private lemma fullChain_props {N l B : ℕ} (hN : 0 < N)
    {G K : Subgroup (Equiv.Perm (Fin N))}
    {Kc : Fin (l + 1) → Subgroup (Equiv.Perm (Fin N))}
    (hK0 : Kc 0 = G) (hKl : Kc ⟨l, Nat.lt_succ_self _⟩ = K) (hKanti : Antitone Kc)
    (hKidx : ∀ i : Fin l, (Kc i.succ).relIndex (Kc i.castSucc) ≤ B) :
    let C := fullChain Kc G
    C 0 = G ∧ C ⟨l, by omega⟩ = K ∧ C ⟨l + N, Nat.lt_succ_self _⟩ = ⊥ ∧ Antitone C ∧
      ∀ i : Fin (l + N), (C i.succ).relIndex (C i.castSucc) < B + N + 1 := by
  intro C
  refine ⟨by simp [C, fullChain, hK0], by simp [C, fullChain, hKl], ?_, ?_, ?_⟩
  · have hnot : ¬(l + N ≤ l) := by omega
    simp [C, fullChain, hnot, pointStabChain_last]
  · intro i j hij; dsimp only [C, fullChain]; split_ifs with hj hi hi
    · exact hKanti hij
    · omega
    · exact inf_le_right.trans (hKanti (show (⟨i.val, _⟩ : Fin (l + 1)) ≤ ⟨l, _⟩ from hi))
    · exact inf_le_inf_right _ (pointStabChain_antitone G (by change i.val - l ≤ j.val - l; omega))
  · intro i; by_cases hilt : i.val < l
    · have h1 : C i.castSucc = Kc ⟨i.val, by omega⟩ := by
        dsimp only [C, fullChain]; simp only [Fin.val_castSucc, Nat.le_of_lt hilt, ↓reduceDIte]
      have h2 : C i.succ = Kc ⟨i.val + 1, by omega⟩ := by
        dsimp only [C, fullChain]; simp only [Fin.val_succ, Nat.succ_le_of_lt hilt, ↓reduceDIte]
      rw [h1, h2]; exact Nat.lt_of_le_of_lt (hKidx ⟨i.val, hilt⟩) (by omega)
    · let j : Fin N := ⟨i.val - l, by omega⟩
      have hnot : ¬(i.val + 1 ≤ l) := by omega
      have h2 : C i.succ = pointStabChain G j.succ ⊓ K := by
        dsimp only [C, fullChain]; simp only [Fin.val_succ, hnot, ↓reduceDIte, hKl]
        congr 2; exact Fin.ext (by change i.val + 1 - l = (i.val - l) + 1; omega)
      have h1 : C i.castSucc = pointStabChain G j.castSucc ⊓ K := by
        by_cases heq : i.val = l
        · have hj0 : j.castSucc = 0 := Fin.ext (by simp [j, heq])
          rw [hj0, pointStabChain_zero, inf_eq_right.mpr (hK0 ▸ hKl ▸ hKanti (Fin.zero_le _))]
          dsimp only [C, fullChain]; simp [heq, hKl]
        · have hnot' : ¬(i.val ≤ l) := by omega
          dsimp only [C, fullChain]; simp only [Fin.val_castSucc, hnot', ↓reduceDIte, hKl]; rfl
      rw [h1, h2]; exact Nat.lt_of_le_of_lt (pointStabChain_relIndex_le G K j) (by omega)

private def sgsPairPred (permSize chainLen indexBound : List Bool → ℕ)
    (decK : (List Bool × ℕ) × List ℕ → Bool) (w : List Bool) (t : List ℕ) (p : ℕ) : Bool :=
  let N := permSize w; let S := (chainLen w + N) * (indexBound w + N + 1)
  let s₁ := p / S; let s₂ := p % S
  decide (t.getD (s₁ * (N + 1)) 0 = 1) && decide (t.getD (s₂ * (N + 1)) 0 = 1) &&
    decide ((tableSift permSize chainLen indexBound decK w t
      (permMulTable N (natListSlice t (s₁ * (N + 1) + 1) N)
        (natListSlice t (s₂ * (N + 1) + 1) N))).getD 0 0 = 1)

private lemma sgsStepList_phase2_eq (permSize chainLen indexBound : List Bool → ℕ)
    (genG : List Bool → List ℕ) (decK : (List Bool × ℕ) × List ℕ → Bool)
    (w : List Bool) {k : ℕ} (hk : ¬(k < (genG w).length / permSize w)) (t : List ℕ) :
    let N := permSize w; let S := (chainLen w + N) * (indexBound w + N + 1)
    let p := firstIdx (S * S) (sgsPairPred permSize chainLen indexBound decK w t)
    sgsStepList permSize chainLen indexBound genG decK w k t =
      if p < S * S then
        siftTryInsert permSize chainLen indexBound decK w t
          (permMulTable N (natListSlice t ((p / S) * (N + 1) + 1) N)
            (natListSlice t ((p % S) * (N + 1) + 1) N))
      else t := by
  dsimp only [sgsStepList]; simp only [hk, ↓reduceIte]; rfl

private lemma sgsIter_phase1 {permSize chainLen indexBound : List Bool → ℕ}
    {genG : List Bool → List ℕ} {decK : (List Bool × ℕ) × List ℕ → Bool} {w : List Bool}
    {G K : Subgroup (Equiv.Perm (Fin (permSize w)))}
    {Kc : Fin (chainLen w + 1) → Subgroup (Equiv.Perm (Fin (permSize w)))}
    (hK0 : Kc 0 = G) (hKl : Kc ⟨chainLen w, Nat.lt_succ_self _⟩ = K) (hKanti : Antitone Kc)
    (hgen : Subgroup.closure (decodePermFinset (permSize w) (genG w) : Set _) = G)
    (hdec : ∀ i (hi : i < chainLen w) (σ : Equiv.Perm (Fin (permSize w))),
      σ ∈ Kc ⟨i, Nat.lt_succ_of_lt hi⟩ →
        (decK ((w, i), permToNatList σ) = true ↔ σ ∈ Kc ⟨i + 1, Nat.succ_lt_succ hi⟩))
    (hC0 : fullChain Kc G 0 = G)
    (hCbot : fullChain Kc G ⟨chainLen w + permSize w, Nat.lt_succ_self _⟩ = ⊥)
    (hCidx : ∀ i : Fin (chainLen w + permSize w),
      (fullChain Kc G i.succ).relIndex (fullChain Kc G i.castSucc) < indexBound w + permSize w + 1)
    (k : ℕ) (hk : k ≤ (genG w).length / permSize w) :
    let tbl := sgsIterTable permSize chainLen indexBound genG decK w k
    TableInv (indexBound w + permSize w + 1) (fullChain Kc G) tbl ∧
      ∀ t < k, ∀ σ : Equiv.Perm (Fin (permSize w)),
        natListToPerm (permSize w) (natListSlice (genG w) (t * permSize w) (permSize w)) = some σ →
        σ ∈ SuffixProdSet
          (tableLevelSet tbl (chainLen w + permSize w) (indexBound w + permSize w + 1) (permSize w))
          0 := by
  induction k with
  | zero =>
    dsimp only [sgsIterTable]; rw [iterList_zero]
    exact ⟨tableInv_initTable (Nat.succ_pos _) _, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
  | succ k ih =>
    obtain ⟨hinvk, hcov⟩ := ih (Nat.le_of_succ_le hk)
    have hstep : sgsIterTable permSize chainLen indexBound genG decK w (k + 1) =
        sgsStepList permSize chainLen indexBound genG decK w k
          (sgsIterTable permSize chainLen indexBound genG decK w k) := by
      dsimp only [sgsIterTable]; rw [iterList_succ]
    rw [hstep]; dsimp only [sgsStepList]
    simp only [show k < (genG w).length / permSize w from hk, ↓reduceIte]
    set g := natListSlice (genG w) (k * permSize w) (permSize w)
    by_cases hval : isValidPermTable (permSize w) g = true
    · simp only [hval, ↓reduceIte]
      obtain ⟨σ, hσ⟩ := (isValidPermTable_iff (natListSlice_length _ _ _)).mp hval
      have hσeq : g = permToNatList σ := (natListToPerm_eq_some_iff.mp hσ).symm
      have hσG : σ ∈ fullChain Kc G 0 := by
        rw [hC0, ← hgen]; exact Subgroup.subset_closure
          (Finset.mem_coe.mpr (mem_decodePermFinset_iff_natListToPerm.mpr ⟨k, hk, hσ⟩))
      rw [hσeq]
      obtain ⟨hinv', hsub, hσmem, _⟩ :=
        siftTryInsert_spec hK0 hKl hKanti hdec hinvk hCbot hCidx hσG
      refine ⟨hinv', fun t ht τ hτ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact suffixProdSet_mono hsub 0 (hcov t hlt τ hτ)
      · rw [hσ] at hτ; injection hτ with hEq; exact hEq ▸ hσmem
    · simp only [hval]
      refine ⟨hinvk, fun t ht τ hτ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact hcov t hlt τ hτ
      · exact False.elim (hval ((isValidPermTable_iff (natListSlice_length _ _ _)).mpr ⟨τ, hτ⟩))

private lemma sgsIter_phase2 {permSize chainLen indexBound : List Bool → ℕ}
    {genG : List Bool → List ℕ} {decK : (List Bool × ℕ) × List ℕ → Bool} {w : List Bool}
    {G K : Subgroup (Equiv.Perm (Fin (permSize w)))}
    {Kc : Fin (chainLen w + 1) → Subgroup (Equiv.Perm (Fin (permSize w)))}
    (hNpos : 0 < permSize w)
    (hK0 : Kc 0 = G) (hKl : Kc ⟨chainLen w, Nat.lt_succ_self _⟩ = K) (hKanti : Antitone Kc)
    (hdec : ∀ i (hi : i < chainLen w) (σ : Equiv.Perm (Fin (permSize w))),
      σ ∈ Kc ⟨i, Nat.lt_succ_of_lt hi⟩ →
        (decK ((w, i), permToNatList σ) = true ↔ σ ∈ Kc ⟨i + 1, Nat.succ_lt_succ hi⟩))
    (hCanti : Antitone (fullChain Kc G))
    (hCbot : fullChain Kc G ⟨chainLen w + permSize w, Nat.lt_succ_self _⟩ = ⊥)
    (hCidx : ∀ i : Fin (chainLen w + permSize w),
      (fullChain Kc G i.succ).relIndex (fullChain Kc G i.castSucc) < indexBound w + permSize w + 1)
    (hinvM₀ : TableInv (indexBound w + permSize w + 1) (fullChain Kc G)
      (sgsIterTable permSize chainLen indexBound genG decK w ((genG w).length / permSize w)))
    (k : ℕ) :
    let N := permSize w; let L := chainLen w + N; let B := indexBound w + N + 1; let S := L * B
    let M₀ := (genG w).length / N
    let t0 := sgsIterTable permSize chainLen indexBound genG decK w M₀
    let tk := sgsIterTable permSize chainLen indexBound genG decK w (M₀ + k)
    TableInv B (fullChain Kc G) tk ∧
      (∀ j, tableLevelSet t0 L B N j ⊆ tableLevelSet tk L B N j) ∧
      (¬(firstIdx (S * S) (sgsPairPred permSize chainLen indexBound decK w tk) < S * S) ∨
        occCount t0 L B N + k ≤ occCount tk L B N) := by
  intro N L B S M₀ t0
  have hLpos : 0 < L := Nat.lt_of_lt_of_le hNpos (Nat.le_add_left _ _)
  have hBpos : 0 < B := Nat.succ_pos _
  have hSpos : 0 < S := Nat.mul_pos hLpos hBpos
  induction k with
  | zero => exact ⟨hinvM₀, fun _ ↦ Finset.Subset.rfl, Or.inr (le_refl _)⟩
  | succ k ih =>
    obtain ⟨hinvk, hsub0, hsat_or⟩ := ih
    set t := sgsIterTable permSize chainLen indexBound genG decK w (M₀ + k)
    set p := firstIdx (S * S) (sgsPairPred permSize chainLen indexBound decK w t)
    have hstep : sgsIterTable permSize chainLen indexBound genG decK w (M₀ + (k + 1)) =
        if p < S * S then
          siftTryInsert permSize chainLen indexBound decK w t
            (permMulTable N (natListSlice t ((p / S) * (N + 1) + 1) N)
              (natListSlice t ((p % S) * (N + 1) + 1) N))
        else t := by
      rw [← Nat.add_assoc]; dsimp only [sgsIterTable]; rw [iterList_succ]
      exact sgsStepList_phase2_eq permSize chainLen indexBound genG decK w
        (Nat.not_lt.mpr (Nat.le_add_right M₀ k)) t
    rw [hstep]
    by_cases hp : p < S * S
    · simp only [hp, ↓reduceIte]
      obtain ⟨hPp, _⟩ := firstIdx_spec hp
      simp only [sgsPairPred, Bool.and_eq_true, decide_eq_true_eq] at hPp
      have hs₁lt : p / S < S := (Nat.div_lt_iff_lt_mul hSpos).mpr hp
      have hs₂lt : p % S < S := Nat.mod_lt p hSpos
      have hi₁ : (p / S) / B < L := (Nat.div_lt_iff_lt_mul hBpos).mpr hs₁lt
      have hc₁ : (p / S) % B < B := Nat.mod_lt _ hBpos
      have hs₁eq : (p / S) / B * B + (p / S) % B = p / S := by rw [mul_comm, Nat.div_add_mod]
      have hi₂ : (p % S) / B < L := (Nat.div_lt_iff_lt_mul hBpos).mpr hs₂lt
      have hc₂ : (p % S) % B < B := Nat.mod_lt _ hBpos
      have hs₂eq : (p % S) / B * B + (p % S) % B = p % S := by rw [mul_comm, Nat.div_add_mod]
      obtain ⟨σ₁, hσ₁p, hσ₁C⟩ :=
        hinvk.valid _ hi₁ _ hc₁ (by simpa [slotFlag, hs₁eq] using hPp.1.1)
      obtain ⟨σ₂, hσ₂p, hσ₂C⟩ :=
        hinvk.valid _ hi₂ _ hc₂ (by simpa [slotFlag, hs₂eq] using hPp.1.2)
      have hmul_eq : permMulTable N (natListSlice t ((p / S) * (N + 1) + 1) N)
          (natListSlice t ((p % S) * (N + 1) + 1) N) = permToNatList (σ₁ * σ₂) := by
        rw [← hs₁eq, ← hs₂eq]; change permMulTable N (slotPerm t B N _ _) (slotPerm t B N _ _) = _
        rw [hσ₁p, hσ₂p, permMulTable_eq]
      have hprodC : σ₁ * σ₂ ∈ fullChain Kc G 0 :=
        (fullChain Kc G 0).mul_mem (hCanti (Fin.zero_le _) hσ₁C) (hCanti (Fin.zero_le _) hσ₂C)
      rw [hmul_eq] at hPp ⊢
      obtain ⟨hinv', hsub', _, hocc'⟩ :=
        siftTryInsert_spec hK0 hKl hKanti hdec hinvk hCbot hCidx hprodC
      have hle := hsat_or.resolve_left (not_not.mpr hp)
      exact ⟨hinv', fun j ↦ (hsub0 j).trans (hsub' j),
        Or.inr (by have hinc := hocc' hPp.2; exact (Nat.add_le_add_right hle 1).trans_eq hinc.symm)⟩
    · simp only [hp, ↓reduceIte]; exact ⟨hinvk, hsub0, Or.inl hp⟩

private lemma decodePermFinset_tail_eq {N l B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {C : Fin (l + N + 1) → Subgroup (Equiv.Perm (Fin N))} {tbl : List ℕ} (hinv : TableInv B C tbl) :
    (decodePermFinset N ((List.range (N * B * N)).map fun idx ↦
      let slot := idx / N; let x := idx % N; let i := l + slot / B; let c := slot % B
      if slotFlag tbl B N i c = 1 then tbl.getD ((i * B + c) * (N + 1) + 1 + x) 0 else x) :
      Set (Equiv.Perm (Fin N))) =
      ⋃ i : {i : Fin (l + N) // l ≤ i.val}, (tableLevelSet tbl (l + N) B N i.1 : Set _) := by
  let out := (List.range (N * B * N)).map fun idx ↦
    let slot := idx / N; let x := idx % N; let i := l + slot / B; let c := slot % B
    if slotFlag tbl B N i c = 1 then tbl.getD ((i * B + c) * (N + 1) + 1 + x) 0 else x
  have hlen : out.length / N = N * B := by
    rw [show out.length = N * B * N by simp [out], Nat.mul_div_cancel _ hN]
  have hget : ∀ slot < N * B, ∀ x < N,
      out.getD (slot * N + x) 0 =
        if slotFlag tbl B N (l + slot / B) (slot % B) = 1 then
          tbl.getD (((l + slot / B) * B + slot % B) * (N + 1) + 1 + x) 0
        else x := fun slot hslot x hx ↦ by
    obtain ⟨hidx, hdiv, hmod⟩ := block_idx_spec hslot hx
    rw [show out.getD (slot * N + x) 0 = _ from map_range_getD _ _ _ hidx]; simp only [hdiv, hmod]
  ext σ; simp only [Finset.mem_coe, mem_decodePermFinset_iff, Set.mem_iUnion, Subtype.exists]
  change (∃ slot < out.length / N, ∀ x : Fin N, out.getD (slot * N + x.val) 0 = (σ x).val) ↔ _
  rw [hlen]
  constructor
  · rintro ⟨slot, hslot, hσ⟩
    have hiN : slot / B < N := (Nat.div_lt_iff_lt_mul hB).mpr hslot
    have hcB : slot % B < B := Nat.mod_lt slot hB
    let i : Fin (l + N) := ⟨l + slot / B, by omega⟩
    refine ⟨i, Nat.le_add_right l _, ?_⟩
    by_cases hf : slotFlag tbl B N i.val (slot % B) = 1
    · refine mem_tableLevelSet_iff.mpr ⟨slot % B, hcB, hf,
        List.ext_getElem (by rw [slotPerm, natListSlice_length, permToNatList_length])
          fun x hx _ ↦ ?_⟩
      have hxN : x < N := by simpa [slotPerm, natListSlice_length] using hx
      have h1 := hσ ⟨x, hxN⟩; rw [hget slot hslot x hxN] at h1
      simp only [show l + slot / B = i.val from rfl, hf, ↓reduceIte] at h1
      rw [slotPerm_getElem, permToNatList_getElem]; exact h1
    · have hσ1 : σ = 1 := Equiv.ext fun x ↦ Fin.ext (by
        have h1 := hσ x; rw [hget slot hslot x.val x.isLt] at h1
        simp only [show l + slot / B = i.val from rfl, hf, ↓reduceIte] at h1; exact h1.symm)
      exact hσ1 ▸ mem_tableLevelSet_iff.mpr ⟨0, hB, hinv.col0 i.val i.isLt⟩
  · rintro ⟨i, hi, hσ⟩
    obtain ⟨c, hc, hf, hp⟩ := mem_tableLevelSet_iff.mp hσ
    obtain ⟨hslot, hdivB, hmodB⟩ := block_idx_spec (show i.val - l < N by omega) hc
    refine ⟨(i.val - l) * B + c, hslot, fun x ↦ ?_⟩
    rw [hget _ hslot x.val x.isLt, hdivB, hmodB, show l + (i.val - l) = i.val by omega]
    simp only [hf, ↓reduceIte]
    have hx := congrArg (fun xs : List ℕ ↦ xs.getD x.val 0) hp
    rwa [slotPerm, natListSlice_getD _ _ _ _ x.isLt, permToNatList_getD] at hx

/-- Correctness of `accessibleSgsConsAlg` (`prelim.tex:203-215`): when `genG w` generates `G`,
`Kc` is a descending chain from `G` to `K` with step indices `≤ indexBound w`, and `decK` decides
each step `Kc (i + 1)` on `Kc i`, decoding `accessibleSgsConsAlg ... w` yields a generating set
for `K`. -/
theorem accessibleSgsConsAlg_correct
    {permSize chainLen indexBound : List Bool → ℕ}
    {genG : List Bool → List ℕ} {decK : (List Bool × ℕ) × List ℕ → Bool}
    (w : List Bool) (G K : Subgroup (Equiv.Perm (Fin (permSize w))))
    (Kc : Fin (chainLen w + 1) → Subgroup (Equiv.Perm (Fin (permSize w))))
    (hK0 : Kc 0 = G) (hKl : Kc ⟨chainLen w, Nat.lt_succ_self _⟩ = K) (hKanti : Antitone Kc)
    (hKidx : ∀ i : Fin (chainLen w), (Kc i.succ).relIndex (Kc i.castSucc) ≤ indexBound w)
    (hgen : Subgroup.closure (decodePermFinset (permSize w) (genG w) : Set _) = G)
    (hdec : ∀ i (hi : i < chainLen w) (σ : Equiv.Perm (Fin (permSize w))),
      σ ∈ Kc ⟨i, Nat.lt_succ_of_lt hi⟩ →
        (decK ((w, i), permToNatList σ) = true ↔ σ ∈ Kc ⟨i + 1, Nat.succ_lt_succ hi⟩)) :
    Subgroup.closure (decodePermFinset (permSize w)
      (accessibleSgsConsAlg permSize chainLen indexBound genG decK w) : Set _) = K := by
  by_cases hN0 : permSize w = 0
  · have : Subsingleton (Equiv.Perm (Fin (permSize w))) := hN0 ▸ inferInstance
    ext σ; simp [Subsingleton.elim σ 1]
  have hNpos : 0 < permSize w := Nat.pos_of_ne_zero hN0
  have hLpos : 0 < chainLen w + permSize w := Nat.lt_of_lt_of_le hNpos (Nat.le_add_left _ _)
  have hBpos : 0 < indexBound w + permSize w + 1 := Nat.succ_pos _
  obtain ⟨hC0, hCl, hCbot, hCanti, hCidx⟩ := fullChain_props hNpos hK0 hKl hKanti hKidx
  let L := chainLen w + permSize w; let B := indexBound w + permSize w + 1; let S := L * B
  let M₀ := (genG w).length / permSize w
  obtain ⟨hinvM₀, hcovM₀⟩ :=
    sgsIter_phase1 hK0 hKl hKanti hgen hdec hC0 hCbot hCidx M₀ (le_refl M₀)
  obtain ⟨hinvF, hsubF, hsat_or⟩ :=
    sgsIter_phase2 hNpos hK0 hKl hKanti hdec hCanti hCbot hCidx hinvM₀ S
  set tblF := sgsIterTable permSize chainLen indexBound genG decK w (M₀ + S)
  have hnoPair :
      ¬(firstIdx (S * S) (sgsPairPred permSize chainLen indexBound decK w tblF) < S * S) :=
    hsat_or.resolve_right fun hle ↦ by
      have h1 : 1 ≤ occCount (sgsIterTable permSize chainLen indexBound genG decK w M₀) L B
          (permSize w) := hinvM₀.one_le_occCount hLpos hBpos
      have h2 : occCount tblF L B (permSize w) ≤ S := occCount_le _ L B _
      dsimp only [L, B, S, M₀] at h1 h2 hle ⊢; omega
  have hpartF := (isPartialSGS_def (fullChain Kc G) _).mp (hinvF.isPartialSGS hCanti hBpos)
  have hsatF : ∀ a b : Fin L, ∀ x ∈ tableLevelSet tblF L B (permSize w) a,
      ∀ y ∈ tableLevelSet tblF L B (permSize w) b,
        x * y ∈ SuffixProdSet (tableLevelSet tblF L B (permSize w)) 0 := fun a b x hx y hy ↦ by
    obtain ⟨c₁, hc₁, hf₁, hp₁⟩ := mem_tableLevelSet_iff.mp hx
    obtain ⟨c₂, hc₂, hf₂, hp₂⟩ := mem_tableLevelSet_iff.mp hy
    have hs₁ := block_idx_spec a.isLt hc₁; have hs₂ := block_idx_spec b.isLt hc₂
    have hp₀ := block_idx_spec (M := S) hs₁.1 hs₂.1
    have hprodC : x * y ∈ fullChain Kc G 0 :=
      (fullChain Kc G 0).mul_mem (hCanti (Fin.zero_le _) (hpartF.2.1 a hx))
        (hCanti (Fin.zero_le _) (hpartF.2.1 b hy))
    rcases tableSift_spec hK0 hKl hKanti hdec hinvF hCbot hprodC with ⟨_, hmem⟩ | ⟨h1, _⟩
    · exact hmem
    · exfalso; refine hnoPair (firstIdx_lt_of_exists hp₀.1 ?_)
      simp only [sgsPairPred, Bool.and_eq_true, decide_eq_true_eq]
      let pIdx := (a.val * B + c₁) * S + (b.val * B + c₂)
      have hdiv1 : pIdx / S = a.val * B + c₁ := hp₀.2.1
      have hmod1 : pIdx % S = b.val * B + c₂ := hp₀.2.2
      change (tblF.getD (pIdx / S * (permSize w + 1)) 0 = 1 ∧
        tblF.getD (pIdx % S * (permSize w + 1)) 0 = 1) ∧
        (tableSift permSize chainLen indexBound decK w tblF
          (permMulTable (permSize w)
            (natListSlice tblF (pIdx / S * (permSize w + 1) + 1) (permSize w))
            (natListSlice tblF (pIdx % S * (permSize w + 1) + 1) (permSize w)))).getD 0 0 = 1
      rw [hdiv1, hmod1]; refine ⟨⟨hf₁, hf₂⟩, ?_⟩
      change (tableSift permSize chainLen indexBound decK w tblF
        (permMulTable (permSize w) (slotPerm tblF B (permSize w) a.val c₁)
          (slotPerm tblF B (permSize w) b.val c₂))).getD 0 0 = 1
      rw [hp₁, hp₂, permMulTable_eq]; exact h1
  have hSsub : (decodePermFinset (permSize w) (genG w) : Set _) ⊆
      SuffixProdSet (tableLevelSet tblF L B (permSize w)) 0 := fun σ hσ ↦ by
    rw [Finset.mem_coe, mem_decodePermFinset_iff_natListToPerm] at hσ
    rcases hσ with ⟨t, ht, hsome⟩
    exact suffixProdSet_mono hsubF 0 (hcovM₀ t ht σ hsome)
  have hSGS : IsSGS (fullChain Kc G)
      (fun i ↦ (tableLevelSet tblF L B (permSize w) i : Set _)) :=
    isSGS_of_partial_saturated (hinvF.isPartialSGS hCanti hBpos) hCbot (hC0.symm ▸ hgen) hSsub hsatF
  rw [← hCl, ← isSGS_closure_tail_eq (l := chainLen w) (m := permSize w) hSGS]
  congr 1; exact decodePermFinset_tail_eq hNpos hBpos hinvF

/-- **Lemma (`lem:accessible_schreier_sims`, `prelim.tex:206-215`)**: if `genG` computes a
generating set for `G(w) ≤ Sym(Fin (domSize w ^ d))` in deterministic polynomial time and `K(w)`
is `k`-accessible from `G(w)` via a chain of length `chainLen w` with polynomial-time step
membership decider `decK`, then a deterministic polynomial-time algorithm computes a generating
set for `K(w)`. -/
theorem lem_accessible_schreier_sims (d k : ℕ)
    (domSize chainLen : List Bool → ℕ)
    (genG : List Bool → List ℕ) (decK : (List Bool × ℕ) × List ℕ → Bool)
    (hdom : ComputableInPolyTime domSize encBits encUnary)
    (hl : ComputableInPolyTime chainLen encBits encUnary)
    (hgenG : ComputableInPolyTime genG encBits encNatList)
    (hdecK : ComputableInPolyTime decK (encPair (encPair encBits encUnary) encNatList) encBool) :
    ∃ alg : List Bool → List ℕ,
      ComputableInPolyTime alg encBits encNatList ∧
      ∀ (w : List Bool) (G K : Subgroup (Equiv.Perm (Fin ((domSize w) ^ d))))
        (Kc : Fin (chainLen w + 1) → Subgroup (Equiv.Perm (Fin ((domSize w) ^ d)))),
        Kc 0 = G → Kc ⟨chainLen w, Nat.lt_succ_self _⟩ = K →
        IsKAdequateChain (domSize w) k Kc →
        Subgroup.closure (decodePermFinset ((domSize w) ^ d) (genG w) : Set _) = G →
        (∀ i (hi : i < chainLen w) (σ : Equiv.Perm (Fin ((domSize w) ^ d))),
          σ ∈ Kc ⟨i, Nat.lt_succ_of_lt hi⟩ →
            (decK ((w, i), permToNatList σ) = true ↔ σ ∈ Kc ⟨i + 1, Nat.succ_lt_succ hi⟩)) →
        Subgroup.closure (decodePermFinset ((domSize w) ^ d) (alg w) : Set _) = K := by
  have hdom' : FP eId eU domSize := hdom
  have hperm : ComputableInPolyTime (fun w ↦ (domSize w) ^ d) encBits encUnary :=
    (hdom'.comp (computableInPolyTime_pow_unary d)).of_eq fun _ ↦ rfl
  have hidx : ComputableInPolyTime (fun w ↦ (domSize w) ^ k) encBits encUnary :=
    (hdom'.comp (computableInPolyTime_pow_unary k)).of_eq fun _ ↦ rfl
  refine ⟨accessibleSgsConsAlg (fun w ↦ (domSize w) ^ d) chainLen (fun w ↦ (domSize w) ^ k)
      genG decK,
    accessibleSgsConsAlg_computableInPolyTime hperm hl hidx hgenG hdecK,
    fun w G K Kc hK0 hKl hKadeq hgen hdec ↦ ?_⟩
  rw [isKAdequateChain_def] at hKadeq
  exact accessibleSgsConsAlg_correct (permSize := fun w ↦ (domSize w) ^ d)
    (indexBound := fun w ↦ (domSize w) ^ k) w G K Kc hK0 hKl hKadeq.1 hKadeq.2.2 hgen hdec

end Papers.arxiv_2609_00499
