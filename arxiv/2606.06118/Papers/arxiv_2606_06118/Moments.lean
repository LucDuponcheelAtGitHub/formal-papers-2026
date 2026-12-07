module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06118.Defs

import Papers.arxiv_2606_06118.NonIntMomentSum
import Papers.arxiv_2606_06118.PowerCongruence
import Papers.arxiv_2606_06118.SieveBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Primorial

/-!
# Higher Moments of Romanoff-Type Representation Functions

Formalization of Theorem 2.2 from Yuchen Ding and Liangxun Li, *On a
conjecture on Romanoff type sumsets* (`arXiv:2606.06118v2`), establishing the $k$-th moment bound
$$\sum_{n \le x} f_{\mathcal{A}}(n)^k \ll_{\mathcal{A}, k}
  x (\log x)^{k (r_1^{-1} + \cdots + r_t^{-1} - 1)}$$
for every integer $k \ge 1$ under $r_i \ge 1$ ($1 \le i \le t$) and
$r_1^{-1} + \cdots + r_t^{-1} \ge 1$.

## Main declarations

- `Papers.arxiv_2606_06118.sum_romanoffRepCount_pow_le`: Ding–Li Theorem 2.2.

## Source correspondence

- `Ding-Li.tex`:
  - Theorem 2.2 (`Ding-Li.tex:231-237` and proof in Section 3, `Ding-Li.tex:554-680`):
    `sum_romanoffRepCount_pow_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset
open scoped ArithmeticFunction

/-! ### 1. First-Moment Base Case ($k = 1$) -/

section FirstMoment

private lemma sum_romanoffRepCount_one_le {t : ℕ} (ht : 1 ≤ t) {r : Fin t → ℝ}
    (hr : ∀ i, 1 ≤ r i) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 4 ≤ x →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ)) ≤
        C * x * (Real.log x) ^ ((∑ i, (r i)⁻¹) - 1) := by
  classical
  have hr_pos : ∀ i, 0 < r i := fun i ↦ lt_of_lt_of_le zero_lt_one (hr i)
  set S_r : ℝ := ∑ i, (r i)⁻¹
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = 8 * (2 / Real.log 2) ^ S_r := ⟨_, rfl⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C, by rw [hC_def]; positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let A_x : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r
  let sig := (Finset.Icc 1 ⌊x⌋₊).sigma fun n ↦
    (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r
  have hcard_sig : sig.card = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, romanoffRepCount r n := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [romanoffRepCount_def]
  have hsig_le : sig.card ≤ (Nat.primesLE ⌊x⌋₊).card * A_x.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun np ↦ (np.2, np.1 - np.2)) (fun np hnp ↦ ?_)
      (fun np₁ hnp₁ np₂ hnp₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        Nat.mem_primesLE] at hnp
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
      have ha1 : 1 ≤ np.1 - np.2 := pos_of_mem_romanoffExpSet ht hr hnp.2.2
      exact ⟨⟨hnp.2.1.1.trans hnp.1.2, hnp.2.1.2⟩,
        ⟨ha1, (Nat.sub_le np.1 np.2).trans hnp.1.2⟩, hnp.2.2⟩
    · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_primesLE] at hnp₁ hnp₂
      simp only [Prod.mk.injEq] at heq
      have hn_eq : np₁.1 = np₂.1 := by
        have h1 := hnp₁.2.1.1; have h2 := hnp₂.2.1.1; omega
      exact Sigma.ext hn_eq (heq_of_eq heq.1)
  have hpnt : ((Nat.primesLE ⌊x⌋₊).card : ℝ) ≤ 8 * x / Real.log x := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact Nat.primeCounting_floor_le_mul_div_log hx
  have hAx : (A_x.card : ℝ) ≤ (2 / Real.log 2) ^ S_r * (Real.log x) ^ S_r :=
    romanoffExpCount_le_rpow_log hr_pos (by linarith)
  have hsum_nat : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ)) = (sig.card : ℝ) := by
    exact_mod_cast hcard_sig.symm
  calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ))
      = (sig.card : ℝ) := hsum_nat
    _ ≤ ((Nat.primesLE ⌊x⌋₊).card : ℝ) * (A_x.card : ℝ) := by exact_mod_cast hsig_le
    _ ≤ (8 * x / Real.log x) * ((2 / Real.log 2) ^ S_r * (Real.log x) ^ S_r) :=
        mul_le_mul hpnt hAx (Nat.cast_nonneg _) (by positivity)
    _ = C * x * ((Real.log x) ^ S_r * (Real.log x)⁻¹) := by
        rw [hC_def, div_eq_mul_inv]; ring
    _ = C * x * (Real.log x) ^ (S_r - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hlogx_pos, sub_eq_add_neg]

end FirstMoment

/-! ### 2. Tuple Decomposition into Diagonal and Strictly Ordered Off-Diagonal Terms -/

section TupleDecomposition

private lemma pow_le_noninj_add_inj (P : Finset ℕ) {k : ℕ} (hk : 2 ≤ k) :
    P.card ^ k ≤
      (∑ ℓ ∈ Finset.Icc 1 (k - 1), k ^ k * P.card ^ ℓ) +
        ((Fintype.piFinset fun _ : Fin k ↦ P).filter Function.Injective).card := by
  classical
  let all := Fintype.piFinset fun _ : Fin k ↦ P
  have hall_card : all.card = P.card ^ k := by
    simp [all, Fintype.card_piFinset]
  have hsplit : (all.filter Function.Injective).card +
      (all.filter fun f ↦ ¬ Function.Injective f).card = all.card :=
    Finset.card_filter_add_card_filter_not (fun f ↦ Function.Injective f)
  let noninj_cov := (Finset.Icc 1 (k - 1)).biUnion fun ℓ ↦
    ((Fintype.piFinset fun _ : Fin ℓ ↦ P) ×ˢ (Finset.univ : Finset (Fin k → Fin ℓ))).image
      fun eπ : (Fin ℓ → ℕ) × (Fin k → Fin ℓ) ↦ fun i : Fin k ↦ eπ.1 (eπ.2 i)
  have hsub : (all.filter fun f ↦ ¬ Function.Injective f) ⊆ noninj_cov := by
    intro f hf
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
    let Q := Finset.univ.image f
    have hQ_pos : 1 ≤ Q.card := Finset.card_pos.mpr
      ⟨f ⟨0, by omega⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
    have hQ_le_k : Q.card ≤ k :=
      (Finset.card_image_le).trans (by simp)
    have hQ_ne_k : Q.card ≠ k := by
      intro hcard_eq
      apply hf.2
      have hcard_univ : Q.card = (Finset.univ : Finset (Fin k)).card := by simpa using hcard_eq
      have hinj_on := (Finset.card_image_iff (s := Finset.univ) (f := f)).mp hcard_univ
      exact fun i j hij ↦ hinj_on (Finset.mem_univ i) (Finset.mem_univ j) hij
    set ℓ : ℕ := Q.card
    let e : Fin ℓ ↪o ℕ := Q.orderEmbOfFin rfl
    have he_mem : ∀ j : Fin ℓ, e j ∈ P := fun j ↦ by
      have hjQ : e j ∈ Q := Finset.orderEmbOfFin_mem Q rfl j
      rcases Finset.mem_image.mp hjQ with ⟨i, _, hi⟩
      exact hi ▸ hf.1 i
    have hf_mem_range : ∀ i : Fin k, ∃ j : Fin ℓ, e j = f i := fun i ↦ by
      have hiQ : f i ∈ (Q : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
      rw [← Finset.range_orderEmbOfFin Q rfl] at hiQ
      rcases Set.mem_range.mp hiQ with ⟨j, hj⟩
      exact ⟨j, hj⟩
    let π : Fin k → Fin ℓ := fun i ↦ (hf_mem_range i).choose
    rw [Finset.mem_biUnion]
    refine ⟨ℓ, Finset.mem_Icc.mpr ⟨hQ_pos, by omega⟩, Finset.mem_image.mpr
      ⟨(fun j ↦ e j, π), Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr he_mem, Finset.mem_univ π⟩, ?_⟩⟩
    funext i
    exact (hf_mem_range i).choose_spec
  have hcov_card : noninj_cov.card ≤ ∑ ℓ ∈ Finset.Icc 1 (k - 1), k ^ k * P.card ^ ℓ := by
    calc noninj_cov.card
        ≤ ∑ ℓ ∈ Finset.Icc 1 (k - 1),
            (((Fintype.piFinset fun _ : Fin ℓ ↦ P) ×ˢ
              (Finset.univ : Finset (Fin k → Fin ℓ))).image
              fun eπ : (Fin ℓ → ℕ) × (Fin k → Fin ℓ) ↦ fun i : Fin k ↦ eπ.1 (eπ.2 i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 (k - 1),
            ((Fintype.piFinset fun _ : Fin ℓ ↦ P) ×ˢ
              (Finset.univ : Finset (Fin k → Fin ℓ))).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 (k - 1), k ^ k * P.card ^ ℓ := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]
          have hℓ_le : ℓ ≤ k := by have := (Finset.mem_Icc.mp hℓ).2; omega
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ_le k)
  have h1 : (all.filter fun f ↦ ¬ Function.Injective f).card ≤
      ∑ ℓ ∈ Finset.Icc 1 (k - 1), k ^ k * P.card ^ ℓ :=
    (Finset.card_le_card hsub).trans hcov_card
  dsimp only [all] at hall_card hsplit h1
  omega

private lemma sum_inj_tuples_le_ordered_primeShifts {t : ℕ} (ht : 1 ≤ t) {r : Fin t → ℝ}
    (hr : ∀ i, 1 ≤ r i) {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (_hx : 2 ≤ x)
    [DecidablePred (· ∈ romanoffExpSet r)] :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (((Fintype.piFinset fun _ : Fin k ↦
        (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter
        Function.Injective).card : ℝ)) ≤
      (k.factorial : ℝ) *
        ∑ a ∈ ((Fintype.piFinset fun _ : Fin k ↦
          (Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r).filter StrictMono),
          (Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
            (fun j : Fin (k - 1) ↦
              (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) x : ℝ) := by
  classical
  let A_x : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r
  let sig_lhs := (Finset.Icc 1 ⌊x⌋₊).sigma fun n ↦
    (Fintype.piFinset fun _ : Fin k ↦
      (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter Function.Injective
  let ordA := (Fintype.piFinset fun _ : Fin k ↦ A_x).filter StrictMono
  let sig_rhs := (Finset.univ ×ˢ ordA).sigma fun σa : Equiv.Perm (Fin k) × (Fin k → ℕ) ↦
    (Nat.primesLE ⌊x⌋₊).filter fun p₀ ↦
      ∀ j : Fin (k - 1), (p₀ + (σa.2 ⟨k - 1, by omega⟩ - σa.2 ⟨j.1, by omega⟩)).Prime
  let map_nf : (_ : ℕ) × (Fin k → ℕ) → (_ : Equiv.Perm (Fin k) × (Fin k → ℕ)) × ℕ := fun nf ↦
    let A_im := Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i
    if hA : A_im.card = k then
      let a_ord : Fin k ↪o ℕ := A_im.orderEmbOfFin hA
      have hex_σ : ∀ i : Fin k, ∃ j : Fin k, a_ord j = nf.1 - nf.2 i := fun i ↦ by
        have hi : nf.1 - nf.2 i ∈ (A_im : Set ℕ) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        rw [← Finset.range_orderEmbOfFin A_im hA] at hi
        rcases Set.mem_range.mp hi with ⟨j, hj⟩
        exact ⟨j, hj⟩
      let σ_fn : Fin k → Fin k := fun i ↦ (hex_σ i).choose
      have hσ_inj : Function.Injective σ_fn := fun i₁ i₂ h ↦ by
        have hcard_univ : A_im.card = (Finset.univ : Finset (Fin k)).card := by simpa using hA
        have hinj_on := (Finset.card_image_iff (s := Finset.univ)
          (f := fun i : Fin k ↦ nf.1 - nf.2 i)).mp hcard_univ
        have h1 := (hex_σ i₁).choose_spec
        have h2 := (hex_σ i₂).choose_spec
        have h3 : (hex_σ i₁).choose = (hex_σ i₂).choose := h
        exact hinj_on (Finset.mem_univ i₁) (Finset.mem_univ i₂)
          (h1.symm.trans ((congrArg a_ord h3).trans h2))
      let σ : Equiv.Perm (Fin k) :=
        Equiv.ofBijective σ_fn ((Fintype.bijective_iff_injective_and_card σ_fn).mpr ⟨hσ_inj, rfl⟩)
      ⟨(σ, fun j ↦ a_ord j), nf.2 (σ.symm ⟨k - 1, by omega⟩)⟩
    else ⟨(1, fun _ ↦ 0), 0⟩
  have hmap_spec : ∀ nf ∈ sig_lhs,
      ∃ (hA : (Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i).card = k)
        (σ : Equiv.Perm (Fin k)),
        let a_ord := (Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i).orderEmbOfFin hA
        map_nf nf = ⟨(σ, fun j ↦ a_ord j), nf.2 (σ.symm ⟨k - 1, by omega⟩)⟩ ∧
        ∀ j : Fin k, a_ord j = nf.1 - nf.2 (σ.symm j) := by
    intro nf hnf
    rcases Finset.mem_sigma.mp hnf with ⟨_, hf_filt⟩
    rcases Finset.mem_filter.mp hf_filt with ⟨hf_pi, hf_inj⟩
    have hfp : ∀ i : Fin k, nf.2 i ≤ nf.1 := fun i ↦
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf_pi i)).1).1
    have ha_inj : Function.Injective (fun i : Fin k ↦ nf.1 - nf.2 i) := fun i j hij ↦ by
      have h1 := hfp i; have h2 := hfp j
      dsimp only at hij
      exact hf_inj (by omega)
    have hA : (Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i).card = k := by
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
    have hdef : map_nf nf =
        let a_ord := (Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i).orderEmbOfFin hA
        have hex_σ : ∀ i : Fin k, ∃ j : Fin k, a_ord j = nf.1 - nf.2 i := fun i ↦ by
          have hi : nf.1 - nf.2 i ∈
              ((Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i) : Set ℕ) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          rw [← Finset.range_orderEmbOfFin _ hA] at hi
          rcases Set.mem_range.mp hi with ⟨j, hj⟩
          exact ⟨j, hj⟩
        let σ_fn : Fin k → Fin k := fun i ↦ (hex_σ i).choose
        have hσ_inj : Function.Injective σ_fn := fun i₁ i₂ h ↦ by
          have hcard_univ : (Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i).card =
              (Finset.univ : Finset (Fin k)).card := by simpa using hA
          have hinj_on := (Finset.card_image_iff (s := Finset.univ)
            (f := fun i : Fin k ↦ nf.1 - nf.2 i)).mp hcard_univ
          have h1 := (hex_σ i₁).choose_spec
          have h2 := (hex_σ i₂).choose_spec
          have h3 : (hex_σ i₁).choose = (hex_σ i₂).choose := h
          exact hinj_on (Finset.mem_univ i₁) (Finset.mem_univ i₂)
            (h1.symm.trans ((congrArg a_ord h3).trans h2))
        let σ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective σ_fn ((Fintype.bijective_iff_injective_and_card σ_fn).mpr ⟨hσ_inj, rfl⟩)
        ⟨(σ, fun j ↦ a_ord j), nf.2 (σ.symm ⟨k - 1, by omega⟩)⟩ := by
      dsimp only [map_nf]
      split_ifs
      rfl
    refine ⟨hA, _, hdef, fun j ↦ ?_⟩
    set a_ord := (Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i).orderEmbOfFin hA
    have hex_σ : ∀ i : Fin k, ∃ j : Fin k, a_ord j = nf.1 - nf.2 i := fun i ↦ by
      have hi : nf.1 - nf.2 i ∈
          ((Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i) : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [← Finset.range_orderEmbOfFin _ hA] at hi
      rcases Set.mem_range.mp hi with ⟨j, hj⟩
      exact ⟨j, hj⟩
    let σ_fn : Fin k → Fin k := fun i ↦ (hex_σ i).choose
    have hσ_inj : Function.Injective σ_fn := fun i₁ i₂ h ↦ by
      have h1 := (hex_σ i₁).choose_spec
      have h2 := (hex_σ i₂).choose_spec
      have h3 : (hex_σ i₁).choose = (hex_σ i₂).choose := h
      exact ha_inj (h1.symm.trans ((congrArg a_ord h3).trans h2))
    let σ : Equiv.Perm (Fin k) :=
      Equiv.ofBijective σ_fn ((Fintype.bijective_iff_injective_and_card σ_fn).mpr ⟨hσ_inj, rfl⟩)
    have h1 : σ (σ.symm j) = j := σ.apply_symm_apply j
    have h2 : a_ord (σ (σ.symm j)) = nf.1 - nf.2 (σ.symm j) := (hex_σ (σ.symm j)).choose_spec
    rwa [h1] at h2
  have hnat_le : sig_lhs.card ≤ sig_rhs.card := by
    refine Finset.card_le_card_of_injOn map_nf (fun nf hnf ↦ ?_) (fun nf₁ hnf₁ nf₂ hnf₂ heq ↦ ?_)
    · have hnf' := Finset.mem_coe.mp hnf
      obtain ⟨hA, σ, hmap, ha_spec⟩ := hmap_spec nf hnf'
      rw [Finset.mem_coe, hmap]
      rcases Finset.mem_sigma.mp hnf' with ⟨hn_Icc, hf_filt⟩
      rcases Finset.mem_filter.mp hf_filt with ⟨hf_pi, _⟩
      have hfp : ∀ i : Fin k, nf.2 i ≤ nf.1 ∧ (nf.2 i).Prime ∧ nf.1 - nf.2 i ∈ romanoffExpSet r :=
        fun i ↦ by
          have hi := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf_pi i)
          have hle := Nat.mem_primesLE.mp hi.1
          exact ⟨hle.1, hle.2, hi.2⟩
      set a_ord := (Finset.univ.image fun i : Fin k ↦ nf.1 - nf.2 i).orderEmbOfFin hA
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_filter, Nat.mem_primesLE]
      dsimp only
      refine ⟨⟨Finset.mem_univ _, fun j ↦ ?_, a_ord.strictMono⟩,
        ⟨(hfp _).1.trans (Finset.mem_Icc.mp hn_Icc).2, (hfp _).2.1⟩, fun j ↦ ?_⟩
      · rw [ha_spec j, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨pos_of_mem_romanoffExpSet ht hr (hfp _).2.2,
          (Nat.sub_le _ _).trans (Finset.mem_Icc.mp hn_Icc).2⟩, (hfp _).2.2⟩
      · rw [ha_spec ⟨k - 1, by omega⟩, ha_spec ⟨j.1, by omega⟩]
        have h1 := (hfp (σ.symm ⟨k - 1, by omega⟩)).1
        have h2 := (hfp (σ.symm ⟨j.1, by omega⟩)).1
        have ha_ord_le :
            nf.1 - nf.2 (σ.symm ⟨j.1, by omega⟩) ≤ nf.1 - nf.2 (σ.symm ⟨k - 1, by omega⟩) := by
          rw [← ha_spec ⟨j.1, by omega⟩, ← ha_spec ⟨k - 1, by omega⟩]
          exact a_ord.monotone (Fin.mk_le_mk.mpr (by omega))
        have heq_p : nf.2 (σ.symm ⟨k - 1, by omega⟩) +
            ((nf.1 - nf.2 (σ.symm ⟨k - 1, by omega⟩)) - (nf.1 - nf.2 (σ.symm ⟨j.1, by omega⟩))) =
            nf.2 (σ.symm ⟨j.1, by omega⟩) := by omega
        rw [heq_p]
        exact (hfp _).2.1
    · have hnf₁' := Finset.mem_coe.mp hnf₁
      have hnf₂' := Finset.mem_coe.mp hnf₂
      obtain ⟨hA₁, σ₁, hmap₁, ha_spec₁⟩ := hmap_spec nf₁ hnf₁'
      obtain ⟨hA₂, σ₂, hmap₂, ha_spec₂⟩ := hmap_spec nf₂ hnf₂'
      rw [hmap₁, hmap₂] at heq
      rcases Finset.mem_sigma.mp hnf₁' with ⟨_, hf₁_filt⟩
      rcases Finset.mem_sigma.mp hnf₂' with ⟨_, hf₂_filt⟩
      rcases Finset.mem_filter.mp hf₁_filt with ⟨hf₁_pi, _⟩
      rcases Finset.mem_filter.mp hf₂_filt with ⟨hf₂_pi, _⟩
      have hfp₁ : ∀ i : Fin k, nf₁.2 i ≤ nf₁.1 := fun i ↦
        (Nat.mem_primesLE.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₁_pi i)).1).1
      have hfp₂ : ∀ i : Fin k, nf₂.2 i ≤ nf₂.1 := fun i ↦
        (Nat.mem_primesLE.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₂_pi i)).1).1
      injection heq with hpair hp_eq
      injection hpair with hσ_eq ha_eq
      have h_last_a : nf₁.1 - nf₁.2 (σ₁.symm ⟨k - 1, by omega⟩) =
          nf₂.1 - nf₂.2 (σ₂.symm ⟨k - 1, by omega⟩) := by
        rw [← ha_spec₁ ⟨k - 1, by omega⟩, ← ha_spec₂ ⟨k - 1, by omega⟩]
        exact congrFun ha_eq ⟨k - 1, by omega⟩
      have hn_eq : nf₁.1 = nf₂.1 := by
        have h1 := hfp₁ (σ₁.symm ⟨k - 1, by omega⟩)
        have h2 := hfp₂ (σ₂.symm ⟨k - 1, by omega⟩)
        omega
      have hf_eq : nf₁.2 = nf₂.2 := by
        funext i
        have hi_eq : nf₁.1 - nf₁.2 (σ₁.symm (σ₁ i)) = nf₂.1 - nf₂.2 (σ₂.symm (σ₁ i)) := by
          rw [← ha_spec₁ (σ₁ i), ← ha_spec₂ (σ₁ i)]
          exact congrFun ha_eq (σ₁ i)
        rw [σ₁.symm_apply_apply, hσ_eq, σ₂.symm_apply_apply] at hi_eq
        have hp1 := hfp₁ i; have hp2 := hfp₂ i
        omega
      exact Sigma.ext hn_eq (heq_of_eq hf_eq)
  have hrhs_eq : sig_rhs.card =
      k.factorial * ∑ a ∈ ordA,
        Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
          (fun j : Fin (k - 1) ↦ (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) x := by
    rw [Finset.card_sigma, Finset.sum_product]
    have hinner : ∀ a ∈ ordA,
        ((Nat.primesLE ⌊x⌋₊).filter fun p₀ ↦
          ∀ j : Fin (k - 1), (p₀ + (a ⟨k - 1, by omega⟩ - a ⟨j.1, by omega⟩)).Prime).card =
        Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
          (fun j : Fin (k - 1) ↦ (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) x := by
      intro a ha
      have ha_mono : StrictMono a := (Finset.mem_filter.mp ha).2
      rw [Int.primeLinearFormsCount_def, Int.primeLinearFormsFinset_def]
      congr 1; ext p₀
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc, one_mul]
      constructor
      · rintro ⟨⟨hp_le, hp_pr⟩, hforms⟩
        refine ⟨⟨hp_pr.one_le, hp_le⟩, hp_pr, fun j ↦ ?_⟩
        have hlt : a ⟨j.1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ :=
          (ha_mono (Fin.mk_lt_mk.mpr (by omega))).le
        refine ⟨p₀ + (a ⟨k - 1, by omega⟩ - a ⟨j.1, by omega⟩), hforms j, ?_⟩
        omega
      · rintro ⟨⟨_, hp_le⟩, hp_pr, hforms⟩
        refine ⟨⟨hp_le, hp_pr⟩, fun j ↦ ?_⟩
        have hlt : a ⟨j.1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ :=
          (ha_mono (Fin.mk_lt_mk.mpr (by omega))).le
        rcases hforms j with ⟨q, hq_pr, hq_eq⟩
        have hq_nat : q = p₀ + (a ⟨k - 1, by omega⟩ - a ⟨j.1, by omega⟩) := by omega
        exact hq_nat ▸ hq_pr
    calc ∑ _σ : Equiv.Perm (Fin k), ∑ a ∈ ordA,
          ((Nat.primesLE ⌊x⌋₊).filter fun p₀ ↦
            ∀ j : Fin (k - 1), (p₀ + (a ⟨k - 1, by omega⟩ - a ⟨j.1, by omega⟩)).Prime).card
        = ∑ _σ : Equiv.Perm (Fin k), ∑ a ∈ ordA,
            Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
              (fun j : Fin (k - 1) ↦ (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) x :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl hinner
      _ = k.factorial * ∑ a ∈ ordA,
            Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
              (fun j : Fin (k - 1) ↦ (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) x := by
          simp [Fintype.card_perm]
  have hlhs_eq : (sig_lhs.card : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (((Fintype.piFinset fun _ : Fin k ↦
          (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter
          Function.Injective).card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
  rw [← hlhs_eq]
  exact_mod_cast hnat_le.trans_eq hrhs_eq

end TupleDecomposition

/-! ### 3. Elsholtz–Luca–Planitzer Pairwise Euler Product Bound
(Eq. (3.34)–(3.41)) -/

section PairwiseEulerSum

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ S, q) : ∃ q ∈ S, p ∣ q := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Nat.dvd_one] at hdvd; exact absurd hdvd hp.ne_one
  | @insert a s hnot ih =>
    rw [Finset.prod_insert hnot] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hq, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

private lemma prod_primes_inj_on {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) P.powerset := by
  intro S₁ hS₁ S₂ hS₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  ext p
  constructor
  · intro hp
    have hp_pr := hP p (hS₁ hp)
    have hdvd : p ∣ ∏ q ∈ S₂, q := by
      rw [← heq]; exact Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp_pr (hP q (hS₂ hq))).mp hpq ▸ hq
  · intro hp
    have hp_pr := hP p (hS₂ hp)
    have hdvd : p ∣ ∏ q ∈ S₁, q := by
      rw [heq]; exact Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp_pr (hP q (hS₁ hq))).mp hpq ▸ hq

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr := hS a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hs_pr p hp).ne_zero
    rw [Nat.primeFactors_mul ha_pr.ne_zero hprod_ne, ha_pr.primeFactors, ih hs_pr]
    ext p; simp

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hp_dvd : p ∣ ∏ q ∈ S, q := (dvd_mul_right p p).trans hsq
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hp_dvd
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq
  subst hpeq
  rw [← Finset.mul_prod_erase S _ hq] at hsq
  have hp_dvd2 : p ∣ ∏ r ∈ S.erase p, r := (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hp hp_dvd2
  have hreq := (Nat.prime_dvd_prime_iff_eq hp (hS r (Finset.mem_of_mem_erase hr))).mp hpr
  exact (Finset.ne_of_mem_erase hr) hreq.symm

private lemma prod_large_primeFactors_le {m : ℕ} (hm : 1 ≤ m) {x B : ℝ}
    (hx : Real.exp 1 ≤ x) (hB : 0 < B) (hm_le : (m : ℝ) ≤ x) :
    (∏ p ∈ m.primeFactors.filter (fun p ↦ ⌊Real.log x⌋₊ < p), (1 + B / (p : ℝ))) ≤
      Real.exp (B / Real.log 2) := by
  have hlogx_ge1 : 1 ≤ Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let P_hi := m.primeFactors.filter fun p ↦ ⌊Real.log x⌋₊ < p
  have hcard_le : (P_hi.card : ℝ) ≤ Real.log x / Real.log 2 := by
    have h2pow : 2 ^ P_hi.card ≤ m := by
      calc 2 ^ P_hi.card = ∏ _p ∈ P_hi, 2 := by simp
        _ ≤ ∏ p ∈ P_hi, p :=
            Finset.prod_le_prod fun p hp ↦
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        _ ≤ ∏ p ∈ m.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
              fun p hp _ ↦ (Nat.prime_of_mem_primeFactors hp).one_le
        _ ≤ m := Nat.prod_primeFactors_dvd m |> Nat.le_of_dvd hm
    have hlog_pow : (P_hi.card : ℝ) * Real.log 2 ≤ Real.log x := by
      have h1 : ((2 ^ P_hi.card : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr h2pow).trans hm_le
      push_cast at h1
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h2
    exact (le_div_iff₀ hlog2_pos).mpr hlog_pow
  calc (∏ p ∈ P_hi, (1 + B / (p : ℝ)))
      ≤ ∏ _p ∈ P_hi, Real.exp (B / Real.log x) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
        have hp_gt : Real.log x < (p : ℝ) :=
          Nat.lt_of_floor_lt (Finset.mem_filter.mp hp).2
        have hdiv_le : B / (p : ℝ) ≤ B / Real.log x :=
          div_le_div_of_nonneg_left hB.le hlogx_pos hp_gt.le
        have h1 : 1 + B / (p : ℝ) ≤ Real.exp (B / (p : ℝ)) := by
          linarith [Real.add_one_le_exp (B / (p : ℝ))]
        exact h1.trans (Real.exp_le_exp.mpr hdiv_le)
    _ = Real.exp ((P_hi.card : ℝ) * (B / Real.log x)) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((Real.log x / Real.log 2) * (B / Real.log x)) := by
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = Real.exp (B / Real.log 2) := by
        congr 1; field_simp [hlogx_pos.ne']

private lemma prod_small_primeFactors_le_sum_oddSmoothSquarefree {m : ℕ} (_hm : 1 ≤ m)
    {y : ℕ} {B : ℝ} (hB : 0 < B) :
    (∏ p ∈ m.primeFactors.filter (fun p ↦ p ≤ y), (1 + B / (p : ℝ))) ≤
      (1 + B / 2) *
        ∑ d ∈ oddSmoothSquarefree y,
          if d ∣ m then
            ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
          else 0 := by
  let P_lo := m.primeFactors.filter fun p ↦ p ≤ y
  let P_odd := P_lo.erase 2
  have hprod_split : (∏ p ∈ P_lo, (1 + B / (p : ℝ))) ≤
      (1 + B / 2) * ∏ p ∈ P_odd, (1 + B / (p : ℝ)) := by
    by_cases h2 : 2 ∈ P_lo
    · rw [← Finset.mul_prod_erase P_lo _ h2, Nat.cast_ofNat]
    · have herase : P_odd = P_lo := Finset.erase_eq_of_notMem h2
      rw [herase]
      have hpos : 0 ≤ ∏ p ∈ P_lo, (1 + B / (p : ℝ)) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      linarith [show 0 ≤ (B / 2) * ∏ p ∈ P_lo, (1 + B / (p : ℝ)) by positivity]
  have hP_odd_sub : P_odd ⊆ (Nat.primesLE y).erase 2 := by
    intro p hp
    rw [Finset.mem_erase, Finset.mem_filter] at hp
    rw [Finset.mem_erase, Nat.mem_primesLE]
    exact ⟨hp.1, hp.2.2, Nat.prime_of_mem_primeFactors hp.2.1⟩
  have hP_odd_pr : ∀ p ∈ P_odd, p.Prime := fun p hp ↦
    (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase (hP_odd_sub hp))).2
  have hprod_odd_eq : (∏ p ∈ P_odd, (1 + B / (p : ℝ))) =
      ∑ S ∈ P_odd.powerset,
        ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors (∏ p ∈ S, p)) /
          ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ hP_odd_pr p (hS hp)
    have hsq := squarefree_prod_primes hS_pr
    have hμ : ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) ^ 2) = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hω : ArithmeticFunction.cardDistinctFactors (∏ p ∈ S, p) = S.card := by
      change (∏ p ∈ S, p).primeFactorsList.dedup.length = S.card
      rw [← List.card_toFinset]
      exact congrArg Finset.card (primeFactors_prod_primes hS_pr)
    rw [hμ, one_mul, hω, Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]
  have hsum_sub :
      (∑ S ∈ P_odd.powerset,
        ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors (∏ p ∈ S, p)) /
          ((∏ p ∈ S, p : ℕ) : ℝ)) ≤
      ∑ d ∈ oddSmoothSquarefree y,
        if d ∣ m then
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
        else 0 := by
    have hsum_im :
        (∑ d ∈ P_odd.powerset.image (fun S : Finset ℕ ↦ ∏ p ∈ S, p),
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) =
        ∑ S ∈ P_odd.powerset,
          ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors (∏ p ∈ S, p)) /
            ((∏ p ∈ S, p : ℕ) : ℝ) :=
      Finset.sum_image (prod_primes_inj_on hP_odd_pr)
    rw [← hsum_im]
    have him_sub : P_odd.powerset.image (fun S ↦ ∏ p ∈ S, p) ⊆
        (oddSmoothSquarefree y).filter (fun d ↦ d ∣ m) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨S, hS, rfl⟩
      rw [Finset.mem_powerset] at hS
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [oddSmoothSquarefree_def, Finset.mem_image]
        exact ⟨S, Finset.mem_powerset.mpr (hS.trans hP_odd_sub), rfl⟩
      · have hS_dvd : ∀ T : Finset ℕ, T ⊆ P_odd → ∏ p ∈ T, p ∣ m := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert p T hpT ih =>
              intro hsub
              rw [Finset.prod_insert hpT]
              have hp_mem : p ∈ P_odd := hsub (Finset.mem_insert_self p T)
              have hp_pr : p.Prime := hP_odd_pr p hp_mem
              have hp_dvd : p ∣ m :=
                Nat.dvd_of_mem_primeFactors
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp_mem)).1
              have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
                Nat.Coprime.prod_right fun q hqT ↦
                  (Nat.coprime_primes hp_pr
                    (hP_odd_pr q (hsub (Finset.mem_insert_of_mem hqT)))).mpr
                    fun heq ↦ hpT (heq ▸ hqT)
              exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd
                (ih fun q hq ↦ hsub (Finset.mem_insert_of_mem hq))
        exact hS_dvd S hS
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg him_sub fun _ _ _ ↦ by positivity
  calc (∏ p ∈ P_lo, (1 + B / (p : ℝ)))
      ≤ (1 + B / 2) * ∏ p ∈ P_odd, (1 + B / (p : ℝ)) := hprod_split
    _ ≤ (1 + B / 2) *
          ∑ d ∈ oddSmoothSquarefree y,
            if d ∣ m then
              ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
            else 0 :=
        mul_le_mul_of_nonneg_left (hprod_odd_eq ▸ hsum_sub) (by positivity)

private lemma card_pair_dvd_sub_le {t : ℕ} (_ht : 1 ≤ t) {r : Fin t → ℝ}
    (hr : ∀ i, 1 ≤ r i) (i₀ : Fin t) {d : ℕ} (hd1 : 1 ≤ d) {x : ℝ} (hx : 2 ≤ x)
    [DecidablePred (· ∈ romanoffExpSet r)] :
    let A_x := (Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r
    (((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2 ∧ d ∣ uv.2 - uv.1).card : ℝ) ≤
      ((2 / Real.log 2) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹)) *
        (Real.log x) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹) *
        (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ) := by
  classical
  intro A_x
  have hr_pos : ∀ i, 0 < r i := fun i ↦ lt_of_lt_of_le zero_lt_one (hr i)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let B_i : Fin t → ℕ := fun i ↦ ⌊(2 * Real.log x / Real.log 2) ^ (r i)⁻¹⌋₊
  let remIdx := (Finset.univ : Finset (Fin t)).erase i₀
  let remBox := Fintype.piFinset fun j : remIdx ↦ Finset.Icc 1 (B_i j.1)
  have hnat_le :
      ((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2 ∧ d ∣ uv.2 - uv.1).card ≤
        A_x.card * remBox.card * twoPowRpowCongruenceMax d (r i₀) (x ^ 2) := by
    have hchoose_m : ∀ u ∈ A_x, ∃ m : Fin t → ℕ,
        (∀ i, 1 ≤ m i ∧ m i ≤ B_i i) ∧ u = ∑ i, 2 ^ ⌊(m i : ℝ) ^ r i⌋₊ := by
      intro u hu
      dsimp only [A_x] at hu
      rw [Finset.mem_filter, Finset.mem_Icc] at hu
      rcases hu.2 with ⟨m, hm1, rfl⟩
      refine ⟨m, fun i ↦ ⟨hm1 i, Nat.le_floor (nat_le_rpow_two_mul_log_div_log_two (hm1 i)
        (hr_pos i) hx ?_)⟩, rfl⟩
      have hterm : 2 ^ ⌊(m i : ℝ) ^ r i⌋₊ ≤ ∑ j, 2 ^ ⌊(m j : ℝ) ^ r j⌋₊ :=
        Finset.single_le_sum (f := fun j ↦ 2 ^ ⌊(m j : ℝ) ^ r j⌋₊) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have hfl : ((2 ^ ⌊(m i : ℝ) ^ r i⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) :=
        Nat.cast_le.mpr (hterm.trans hu.1.2)
      push_cast at hfl
      exact hfl.trans (Nat.floor_le (by linarith))
    let m_of : ℕ → Fin t → ℕ := fun u ↦
      if hu : u ∈ A_x then (hchoose_m u hu).choose else fun _ ↦ 1
    let fib := (A_x ×ˢ remBox).sigma fun vm : ℕ × (remIdx → ℕ) ↦
      (Finset.Icc 1 ⌊(Real.log (2 * x ^ 2) / Real.log 2) ^ (1 / r i₀)⌋₊).filter fun m₀ : ℕ ↦
        ((2 : ℤ) ^ ⌊(m₀ : ℝ) ^ r i₀⌋₊ -
          ((vm.1 : ℤ) - ∑ j : remIdx, (2 : ℤ) ^ ⌊(vm.2 j : ℝ) ^ r j.1⌋₊)) % (d : ℤ) = 0
    have hinj : ((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2 ∧ d ∣ uv.2 - uv.1).card ≤
        fib.card := by
      refine Finset.card_le_card_of_injOn
        (fun uv ↦ ⟨(uv.2, fun j : remIdx ↦ m_of uv.1 j.1), m_of uv.1 i₀⟩)
        (fun uv huv ↦ ?_) (fun uv₁ huv₁ uv₂ huv₂ heq ↦ ?_)
      · rcases Finset.mem_filter.mp (Finset.mem_coe.mp huv) with ⟨hprod, hlt, hdvd⟩
        rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
        have hm_spec := (hchoose_m uv.1 hu).choose_spec
        have hm_eq : m_of uv.1 = (hchoose_m uv.1 hu).choose := by
          dsimp only [m_of]
          split_ifs
          rfl
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Fintype.mem_piFinset]
        dsimp only
        refine ⟨⟨hv, fun j ↦ Finset.mem_Icc.mpr ?_⟩, ?_⟩
        · rw [hm_eq]; exact hm_spec.1 j.1
        · rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [hm_eq]; exact (hm_spec.1 i₀).1
          · refine Nat.le_floor ?_
            rw [hm_eq]
            refine (Nat.cast_le.mpr (hm_spec.1 i₀).2).trans ?_
            have hfl_le : (B_i i₀ : ℝ) ≤ (2 * Real.log x / Real.log 2) ^ (r i₀)⁻¹ :=
              Nat.floor_le (by positivity)
            rw [one_div]
            refine hfl_le.trans
              (Real.rpow_le_rpow (by positivity) ?_ (inv_nonneg.mpr (hr_pos i₀).le))
            refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
            have h2log : 2 * Real.log x ≤ Real.log (2 * x ^ 2) := by
              have h1 : 2 * Real.log x = Real.log (x ^ 2) := by
                rw [Real.log_pow]; push_cast; ring
              rw [h1]
              exact Real.log_le_log (by positivity) (by nlinarith)
            exact h2log
          · rw [← Int.dvd_iff_emod_eq_zero]
            have hsum_split : (uv.1 : ℤ) = (2 : ℤ) ^ ⌊(m_of uv.1 i₀ : ℝ) ^ r i₀⌋₊ +
                ∑ j : remIdx, (2 : ℤ) ^ ⌊(m_of uv.1 j.1 : ℝ) ^ r j.1⌋₊ := by
              have hnat_u : uv.1 = 2 ^ ⌊(m_of uv.1 i₀ : ℝ) ^ r i₀⌋₊ +
                  ∑ j ∈ remIdx, 2 ^ ⌊(m_of uv.1 j : ℝ) ^ r j⌋₊ := by
                rw [hm_eq]
                exact hm_spec.2.trans
                  (Finset.add_sum_erase Finset.univ
                    (fun i ↦ 2 ^ ⌊((hchoose_m uv.1 hu).choose i : ℝ) ^ r i⌋₊)
                    (Finset.mem_univ i₀)).symm
              have hcast : (uv.1 : ℤ) = (2 : ℤ) ^ ⌊(m_of uv.1 i₀ : ℝ) ^ r i₀⌋₊ +
                  ∑ j ∈ remIdx, (2 : ℤ) ^ ⌊(m_of uv.1 j : ℝ) ^ r j⌋₊ := by
                exact_mod_cast hnat_u
              rw [hcast]
              congr 1
              exact (Finset.sum_coe_sort remIdx
                fun j ↦ (2 : ℤ) ^ ⌊(m_of uv.1 j : ℝ) ^ r j⌋₊).symm
            have hdvdZ : (d : ℤ) ∣ (uv.2 : ℤ) - (uv.1 : ℤ) := by
              rw [← Int.ofNat_sub hlt.le]; exact Int.natCast_dvd.mpr hdvd
            have hid : (2 : ℤ) ^ ⌊(m_of uv.1 i₀ : ℝ) ^ r i₀⌋₊ -
                ((uv.2 : ℤ) - ∑ j : remIdx, (2 : ℤ) ^ ⌊(m_of uv.1 j.1 : ℝ) ^ r j.1⌋₊) =
                -((uv.2 : ℤ) - (uv.1 : ℤ)) := by linarith
            rw [hid]; exact dvd_neg.mpr hdvdZ
      · rcases Finset.mem_filter.mp (Finset.mem_coe.mp huv₁) with ⟨hprod₁, _, _⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp huv₂) with ⟨hprod₂, _, _⟩
        have hu₁ := (Finset.mem_product.mp hprod₁).1
        have hu₂ := (Finset.mem_product.mp hprod₂).1
        injection heq with hpair hm₀_eq
        injection hpair with hv_eq hrem_eq
        have hm_all : m_of uv₁.1 = m_of uv₂.1 := by
          funext i
          by_cases hi : i = i₀
          · subst hi; exact hm₀_eq
          · exact congrFun hrem_eq ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
        have hu_eq : uv₁.1 = uv₂.1 := by
          have h1 := (hchoose_m uv₁.1 hu₁).choose_spec.2
          have h2 := (hchoose_m uv₂.1 hu₂).choose_spec.2
          have hm₁_eq : m_of uv₁.1 = (hchoose_m uv₁.1 hu₁).choose := by
            dsimp only [m_of]; split_ifs; rfl
          have hm₂_eq : m_of uv₂.1 = (hchoose_m uv₂.1 hu₂).choose := by
            dsimp only [m_of]; split_ifs; rfl
          rw [← hm₁_eq, hm_all, hm₂_eq] at h1
          exact h1.trans h2.symm
        exact Prod.ext hu_eq hv_eq
    have hfib_le : fib.card ≤
        A_x.card * remBox.card * twoPowRpowCongruenceMax d (r i₀) (x ^ 2) := by
      rw [Finset.card_sigma, ← Finset.card_product]
      calc ∑ vm ∈ A_x ×ˢ remBox,
            ((Finset.Icc 1 ⌊(Real.log (2 * x ^ 2) / Real.log 2) ^ (1 / r i₀)⌋₊).filter fun m₀ : ℕ ↦
              ((2 : ℤ) ^ ⌊(m₀ : ℝ) ^ r i₀⌋₊ -
                ((vm.1 : ℤ) - ∑ j : remIdx, (2 : ℤ) ^ ⌊(vm.2 j : ℝ) ^ r j.1⌋₊)) % (d : ℤ) = 0).card
          ≤ ∑ _vm ∈ A_x ×ˢ remBox, twoPowRpowCongruenceMax d (r i₀) (x ^ 2) :=
            Finset.sum_le_sum fun vm _ ↦
              twoPowRpowCongruenceCount_le_max hd1 (r i₀) _ (x ^ 2)
        _ = (A_x ×ˢ remBox).card * twoPowRpowCongruenceMax d (r i₀) (x ^ 2) := by simp
    exact hinj.trans hfib_le
  have hAx_le :
      (A_x.card : ℝ) ≤ (2 / Real.log 2) ^ (∑ i, (r i)⁻¹) * (Real.log x) ^ (∑ i, (r i)⁻¹) := by
    dsimp only [A_x]
    convert romanoffExpCount_le_rpow_log hr_pos hx
    rw [romanoffExpCount_def]
    congr
  have hrem_le : (remBox.card : ℝ) ≤
      (2 / Real.log 2) ^ ((∑ i, (r i)⁻¹) - (r i₀)⁻¹) *
        (Real.log x) ^ ((∑ i, (r i)⁻¹) - (r i₀)⁻¹) := by
    have hsum_rem : (∑ j : remIdx, (r j.1)⁻¹) = (∑ i, (r i)⁻¹) - (r i₀)⁻¹ := by
      rw [Finset.sum_coe_sort remIdx (fun i ↦ (r i)⁻¹)]
      exact Finset.sum_erase_eq_sub (Finset.mem_univ i₀)
    calc (remBox.card : ℝ)
        = ∏ j : remIdx, ((Finset.Icc 1 (B_i j.1)).card : ℝ) := by
          simp [remBox, Fintype.card_piFinset]
      _ = ∏ j : remIdx, (B_i j.1 : ℝ) := by simp [Nat.card_Icc]
      _ ≤ ∏ j : remIdx, (2 * Real.log x / Real.log 2) ^ (r j.1)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
            (fun j _ ↦ Nat.floor_le (by positivity))
      _ = (2 * Real.log x / Real.log 2) ^ (∑ j : remIdx, (r j.1)⁻¹) := by
          rw [Real.rpow_sum_of_pos (by positivity)]
      _ = (2 / Real.log 2) ^ ((∑ i, (r i)⁻¹) - (r i₀)⁻¹) *
            (Real.log x) ^ ((∑ i, (r i)⁻¹) - (r i₀)⁻¹) := by
          rw [hsum_rem, show 2 * Real.log x / Real.log 2 = (2 / Real.log 2) * Real.log x by ring,
            Real.mul_rpow (by positivity) hlogx_pos.le]
  calc (((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2 ∧ d ∣ uv.2 - uv.1).card : ℝ)
      ≤ (A_x.card : ℝ) * (remBox.card : ℝ) * (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ) := by
        exact_mod_cast hnat_le
    _ ≤ ((2 / Real.log 2) ^ (∑ i, (r i)⁻¹) * (Real.log x) ^ (∑ i, (r i)⁻¹)) *
          ((2 / Real.log 2) ^ ((∑ i, (r i)⁻¹) - (r i₀)⁻¹) *
            (Real.log x) ^ ((∑ i, (r i)⁻¹) - (r i₀)⁻¹)) *
          (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ) := by gcongr
    _ = ((2 / Real.log 2) ^ (∑ i, (r i)⁻¹) * (2 / Real.log 2) ^ ((∑ i, (r i)⁻¹) - (r i₀)⁻¹)) *
          ((Real.log x) ^ (∑ i, (r i)⁻¹) * (Real.log x) ^ ((∑ i, (r i)⁻¹) - (r i₀)⁻¹)) *
          (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ) := by ring
    _ = ((2 / Real.log 2) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹)) *
          (Real.log x) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹) *
          (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add hlogx_pos]
        congr 3 <;> ring

private lemma pair_eulerProd_sum_le {t : ℕ} (ht : 1 ≤ t) {r : Fin t → ℝ}
    (hr : ∀ i, 1 ≤ r i) {B_k : ℝ} (hBk : 0 < B_k)
    [DecidablePred (· ∈ romanoffExpSet r)] :
    ∃ C X₀ : ℝ, 0 < C ∧ 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      let A_x := (Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r
      (∑ uv ∈ (A_x ×ˢ A_x).filter (fun uv : ℕ × ℕ ↦ uv.1 < uv.2),
        ∏ p ∈ (uv.2 - uv.1).primeFactors, (1 + B_k / (p : ℝ))) ≤
        C * (Real.log x) ^ (2 * ∑ i, (r i)⁻¹) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set k_lem : ℝ := max (B_k ^ ((1 : ℝ) / 3)) 1
  have hk_lem_pos : 0 < k_lem := by dsimp [k_lem]; positivity
  have hBk_le_k3 : B_k ≤ k_lem ^ 3 := by
    have h1 : B_k ^ ((1 : ℝ) / 3) ≤ k_lem := le_max_left _ _
    calc B_k = (B_k ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul hBk.le]; norm_num
      _ = (B_k ^ ((1 : ℝ) / 3)) ^ 3 := Real.rpow_natCast _ 3
      _ ≤ k_lem ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have hweighted_coord : ∀ i₀ : Fin t,
      ∃ C_w X_w : ℝ, 0 < C_w ∧ 4 ≤ X_w ∧ ∀ x : ℝ, X_w ≤ x →
        (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
          (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
            (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ)) ≤
          C_w * (Real.log x) ^ (r i₀)⁻¹ := by
    intro i₀
    by_cases hnonint : ∀ n : ℕ, r i₀ ≠ (n : ℝ)
    · obtain ⟨C₁, X₁, hC₁_pos, _, h_nonint⟩ :=
        sum_twoPowRpowCongruenceMax_le hk_lem_pos (lt_of_le_of_ne (hr i₀)
          (fun h1 ↦ hnonint 1 (by simpa using h1.symm))) hnonint
      refine ⟨C₁ * 2 ^ (r i₀)⁻¹, max 4 X₁, by positivity, le_max_left _ _, fun x hx ↦ ?_⟩
      have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
      have hx2 : X₁ ≤ x ^ 2 := by
        have : x ≤ x ^ 2 := by nlinarith
        exact ((le_max_right _ _).trans hx).trans this
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hsub_D :
          oddSmoothSquarefree ⌊Real.log x⌋₊ ⊆ oddSmoothSquarefree ⌊Real.log (x ^ 2)⌋₊ := by
        intro d hd
        rcases mem_oddSmoothSquarefree_iff.mp hd with ⟨hd1, hodd, hsq, hpf⟩
        rw [mem_oddSmoothSquarefree_iff]
        refine ⟨hd1, hodd, hsq, fun p hp ↦ (hpf p hp).trans (Nat.floor_mono ?_)⟩
        exact Real.log_le_log (by positivity) (by nlinarith)
      have hstep_B :
          (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
            (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ)) ≤
          ∑ d ∈ oddSmoothSquarefree ⌊Real.log (x ^ 2)⌋₊,
            (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              (k_lem ^ 3) ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ) := by
        calc (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
              (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
                (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ))
            ≤ ∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
                (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                  (k_lem ^ 3) ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
                  (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ) := by
              refine Finset.sum_le_sum fun d _ ↦ ?_; gcongr
          _ ≤ ∑ d ∈ oddSmoothSquarefree ⌊Real.log (x ^ 2)⌋₊,
                (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                  (k_lem ^ 3) ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
                  (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_D fun _ _ _ ↦ by positivity
      calc (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
            (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ))
          ≤ C₁ * (Real.log (x ^ 2)) ^ (1 / r i₀) := hstep_B.trans (h_nonint (x ^ 2) hx2)
        _ = (C₁ * 2 ^ (r i₀)⁻¹) * (Real.log x) ^ (r i₀)⁻¹ := by
            rw [Real.log_pow, Nat.cast_ofNat, Real.mul_rpow zero_le_two hlogx_pos.le, one_div]
            ring
    · push Not at hnonint
      obtain ⟨m₀, hm₀_eq⟩ := hnonint
      have hm₀_ge1 : 1 ≤ m₀ := by
        have h1 : (1 : ℝ) ≤ (m₀ : ℝ) := hm₀_eq ▸ hr i₀
        exact_mod_cast h1
      obtain ⟨C₂, hC₂_pos, X₂, _, h_int⟩ :=
        sum_twoPowPolyCongruenceMax_le hk_lem_pos hm₀_ge1
      let X_w := max (max 4 X₂) (Real.exp 2)
      refine ⟨C₂ * 2 ^ (r i₀)⁻¹, X_w, by positivity,
        (le_max_left 4 X₂).trans (le_max_left _ _), fun x hx ↦ ?_⟩
      have hx4 : 4 ≤ x := ((le_max_left 4 X₂).trans (le_max_left _ _)).trans hx
      have hx2 : X₂ ≤ x ^ 2 := by
        have : x ≤ x ^ 2 := by nlinarith
        exact ((le_max_right 4 X₂).trans (le_max_left _ _)).trans hx |>.trans this
      have hlogx_ge2 : (2 : ℝ) ≤ Real.log x := by
        have : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) this
      have hlogx_pos : 0 < Real.log x := by linarith
      have hsub_D :
          oddSmoothSquarefree ⌊Real.log x⌋₊ ⊆ oddSmoothSquarefree ⌊Real.log (x ^ 2)⌋₊ := by
        intro d hd
        rcases mem_oddSmoothSquarefree_iff.mp hd with ⟨hd1, hodd, hsq, hpf⟩
        rw [mem_oddSmoothSquarefree_iff]
        refine ⟨hd1, hodd, hsq, fun p hp ↦ (hpf p hp).trans (Nat.floor_mono ?_)⟩
        exact Real.log_le_log (by positivity) (by nlinarith)
      have hmax_eq : ∀ d : ℕ,
          twoPowRpowCongruenceMax d (r i₀) (x ^ 2) = twoPowPolyCongruenceMax d m₀ (x ^ 2) := by
        intro d
        rw [twoPowRpowCongruenceMax_def, twoPowPolyCongruenceMax_def]
        congr 1 with f
        rw [twoPowRpowCongruenceCount_def]
        congr 1; ext m
        simp [hm₀_eq, Real.rpow_natCast, ← Nat.cast_pow]
      calc (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
            (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ))
          ≤ ∑ d ∈ oddSmoothSquarefree ⌊Real.log (x ^ 2)⌋₊,
              ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                k_lem ^ (3 * ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
                (twoPowPolyCongruenceMax d m₀ (x ^ 2) : ℝ) := by
            calc (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
                  (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                    B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
                    (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ))
                ≤ ∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
                    ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                      k_lem ^ (3 * ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
                      (twoPowPolyCongruenceMax d m₀ (x ^ 2) : ℝ) := by
                  refine Finset.sum_le_sum fun d _ ↦ ?_
                  rw [hmax_eq d, pow_mul]
                  gcongr
              _ ≤ ∑ d ∈ oddSmoothSquarefree ⌊Real.log (x ^ 2)⌋₊,
                    ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                      k_lem ^ (3 * ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
                      (twoPowPolyCongruenceMax d m₀ (x ^ 2) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_D fun _ _ _ ↦ by positivity
        _ ≤ C₂ * (Real.log (x ^ 2)) ^ (1 / (m₀ : ℝ)) := h_int (x ^ 2) hx2
        _ = (C₂ * 2 ^ (r i₀)⁻¹) * (Real.log x) ^ (r i₀)⁻¹ := by
            rw [hm₀_eq, Real.log_pow, Nat.cast_ofNat,
              Real.mul_rpow zero_le_two hlogx_pos.le, one_div]
            ring
  let i₀ : Fin t := ⟨0, ht⟩
  obtain ⟨C_w, X_w, hCw_pos, hXw_ge4, h_w⟩ := hweighted_coord i₀
  obtain ⟨C_tot, hCtot_def⟩ : ∃ C_tot : ℝ,
      C_tot = Real.exp (B_k / Real.log 2) * (1 + B_k / 2) *
        ((2 / Real.log 2) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹)) * C_w := ⟨_, rfl⟩
  refine ⟨C_tot, X_w, by rw [hCtot_def]; positivity, hXw_ge4, fun x hx ↦ ?_⟩
  dsimp only
  let A_x := (Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r
  have hx4 : 4 ≤ x := hXw_ge4.trans hx
  have h_e1 : Real.exp 1 ≤ x := by
    have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpair_prod : ∀ uv ∈ (A_x ×ˢ A_x).filter (fun uv : ℕ × ℕ ↦ uv.1 < uv.2),
      (∏ p ∈ (uv.2 - uv.1).primeFactors, (1 + B_k / (p : ℝ))) ≤
        Real.exp (B_k / Real.log 2) * (1 + B_k / 2) *
          ∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
            if d ∣ uv.2 - uv.1 then
              ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
            else 0 := by
    intro uv huv
    rcases Finset.mem_filter.mp huv with ⟨hprod, hlt⟩
    have hv_Icc := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).1
    have hv_le_x : (uv.2 : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hv_Icc).2).trans (Nat.floor_le (by linarith))
    have hm1 : 1 ≤ uv.2 - uv.1 := by omega
    have hm_le : ((uv.2 - uv.1 : ℕ) : ℝ) ≤ x := by
      have : ((uv.2 - uv.1 : ℕ) : ℝ) ≤ (uv.2 : ℝ) := by exact_mod_cast Nat.sub_le uv.2 uv.1
      linarith
    rw [← Finset.prod_filter_mul_prod_filter_not (uv.2 - uv.1).primeFactors
      (fun p ↦ p ≤ ⌊Real.log x⌋₊)]
    simp_rw [not_le]
    calc (∏ p ∈ (uv.2 - uv.1).primeFactors.filter (fun p ↦ p ≤ ⌊Real.log x⌋₊),
            (1 + B_k / (p : ℝ))) *
          (∏ p ∈ (uv.2 - uv.1).primeFactors.filter (fun p ↦ ⌊Real.log x⌋₊ < p),
            (1 + B_k / (p : ℝ)))
        ≤ ((1 + B_k / 2) *
            ∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
              if d ∣ uv.2 - uv.1 then
                ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                  B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
              else 0) * Real.exp (B_k / Real.log 2) :=
          mul_le_mul (prod_small_primeFactors_le_sum_oddSmoothSquarefree hm1 hBk)
            (prod_large_primeFactors_le hm1 h_e1 hBk hm_le)
            (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = Real.exp (B_k / Real.log 2) * (1 + B_k / 2) *
            ∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
              if d ∣ uv.2 - uv.1 then
                ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                  B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
              else 0 := by ring
  calc (∑ uv ∈ (A_x ×ˢ A_x).filter (fun uv : ℕ × ℕ ↦ uv.1 < uv.2),
        ∏ p ∈ (uv.2 - uv.1).primeFactors, (1 + B_k / (p : ℝ)))
      ≤ ∑ uv ∈ (A_x ×ˢ A_x).filter (fun uv : ℕ × ℕ ↦ uv.1 < uv.2),
          Real.exp (B_k / Real.log 2) * (1 + B_k / 2) *
            ∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
              if d ∣ uv.2 - uv.1 then
                ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                  B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
              else 0 :=
        Finset.sum_le_sum hpair_prod
    _ = Real.exp (B_k / Real.log 2) * (1 + B_k / 2) *
          ∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
            (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              (((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2 ∧ d ∣ uv.2 - uv.1).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hfilt : ((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2 ∧ d ∣ uv.2 - uv.1) =
            ((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2).filter fun uv ↦ d ∣ uv.2 - uv.1 := by
          ext uv; simp [and_assoc]
        rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun uv _ ↦ ?_
        split_ifs <;> simp [mul_comm]
    _ ≤ Real.exp (B_k / Real.log 2) * (1 + B_k / 2) *
          ∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
            (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              (((2 / Real.log 2) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹)) *
                (Real.log x) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹) *
                (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦ ?_) (by positivity)
        rcases mem_oddSmoothSquarefree_iff.mp hd with ⟨hd1, _, _, _⟩
        exact mul_le_mul_of_nonneg_left
          (card_pair_dvd_sub_le ht hr i₀ hd1 (by linarith)) (by positivity)
    _ = Real.exp (B_k / Real.log 2) * (1 + B_k / 2) *
          ((2 / Real.log 2) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹)) *
          (Real.log x) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹) *
          (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
            (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B_k ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              (twoPowRpowCongruenceMax d (r i₀) (x ^ 2) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp (B_k / Real.log 2) * (1 + B_k / 2) *
          ((2 / Real.log 2) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹)) *
          (Real.log x) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹) *
          (C_w * (Real.log x) ^ (r i₀)⁻¹) := by gcongr; exact h_w x hx
    _ = C_tot * ((Real.log x) ^ (2 * (∑ i, (r i)⁻¹) - (r i₀)⁻¹) * (Real.log x) ^ (r i₀)⁻¹) := by
        rw [hCtot_def]; ring
    _ = C_tot * (Real.log x) ^ (2 * ∑ i, (r i)⁻¹) := by
        rw [← Real.rpow_add hlogx_pos, sub_add_cancel]

end PairwiseEulerSum

/-! ### 4. Main Moment Theorem (Theorem 2.2) -/

section MainMomentTheorem

/-- **$k$-th moment bound for Romanoff-type representation functions**
(Ding–Li, Theorem 2.2): for every $t \ge 1$, every tuple
$r : \text{Fin } t \to \mathbb{R}$ with $r_i \ge 1$ ($1 \le i \le t$) and
$\sum_{i=1}^t r_i^{-1} \ge 1$, and every integer $k \ge 1$, there exist $C > 0$ and $X_0 \ge 2$
such that for all $x \ge X_0$,
$$\sum_{1 \le n \le \lfloor x \rfloor_+} f_{\mathcal{A}}(n)^k \le
  C \cdot x \cdot (\log x)^{k (\sum_{i=1}^t r_i^{-1} - 1)}.$$ -/
theorem sum_romanoffRepCount_pow_le {t : ℕ} (ht : 1 ≤ t) {r : Fin t → ℝ}
    (hr : ∀ i, 1 ≤ r i) (hsum_ge1 : 1 ≤ ∑ i, (r i)⁻¹) :
    ∀ (k : ℕ), 1 ≤ k →
      ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ k) ≤
          C * x * (Real.log x) ^ ((k : ℝ) * ((∑ i, (r i)⁻¹) - 1)) := by
  classical
  have hr_pos : ∀ i, 0 < r i := fun i ↦ lt_of_lt_of_le zero_lt_one (hr i)
  set S_r : ℝ := ∑ i, (r i)⁻¹
  have hSr_sub1_nn : 0 ≤ S_r - 1 := sub_nonneg.mpr hsum_ge1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · obtain ⟨C₁, hC₁_pos, h1⟩ := sum_romanoffRepCount_one_le ht hr
      refine ⟨C₁, 4, hC₁_pos, by norm_num, fun x hx ↦ ?_⟩
      simpa using h1 x hx
    · have hk_ge2 : 2 ≤ k := hk2
      have h_ih_all : ∀ ℓ ∈ Finset.Icc 1 (k - 1),
          ∃ C_ℓ X_ℓ : ℝ, 0 < C_ℓ ∧ 2 ≤ X_ℓ ∧ ∀ x : ℝ, X_ℓ ≤ x →
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ ℓ) ≤
              C_ℓ * x * (Real.log x) ^ ((ℓ : ℝ) * (S_r - 1)) := fun ℓ hℓ ↦ by
        rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓk⟩
        exact ih ℓ (by omega) hℓ1
      let C_ih_of : ℕ → ℝ := fun ℓ ↦
        if hℓ : ℓ ∈ Finset.Icc 1 (k - 1) then (h_ih_all ℓ hℓ).choose else 1
      let X_ih_of : ℕ → ℝ := fun ℓ ↦
        if hℓ : ℓ ∈ Finset.Icc 1 (k - 1) then (h_ih_all ℓ hℓ).choose_spec.choose else 4
      have hCih_pos : ∀ ℓ ∈ Finset.Icc 1 (k - 1), 0 < C_ih_of ℓ := fun ℓ hℓ ↦ by
        dsimp only [C_ih_of]; split_ifs
        exact (h_ih_all ℓ hℓ).choose_spec.choose_spec.1
      have hXih_ge2 : ∀ ℓ ∈ Finset.Icc 1 (k - 1), 2 ≤ X_ih_of ℓ := fun ℓ hℓ ↦ by
        dsimp only [X_ih_of]; split_ifs
        exact (h_ih_all ℓ hℓ).choose_spec.choose_spec.2.1
      have hih_bound : ∀ ℓ ∈ Finset.Icc 1 (k - 1), ∀ x : ℝ, X_ih_of ℓ ≤ x →
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ ℓ) ≤
            C_ih_of ℓ * x * (Real.log x) ^ ((ℓ : ℝ) * (S_r - 1)) := fun ℓ hℓ x hx ↦ by
        dsimp only [C_ih_of, X_ih_of] at hx ⊢
        split_ifs at hx ⊢
        exact (h_ih_all ℓ hℓ).choose_spec.choose_spec.2.2 x hx
      obtain ⟨C_sv, B_sv, hCsv_pos, hBsv_pos, h_sv⟩ :=
        orderedTuplePrimeShiftCount_le_sum_eulerProd k hk_ge2
      obtain ⟨C_pr, X_pr, hCpr_pos, hXpr_ge4, h_pr⟩ := pair_eulerProd_sum_le ht hr hBsv_pos
      let pairs := (Finset.univ ×ˢ Finset.univ).filter fun hs : Fin k × Fin k ↦ hs.1 < hs.2
      have hpairs_pos : 0 < pairs.card := Finset.card_pos.mpr
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
      set X_noninj : ℝ := (Finset.Icc 1 (k - 1)).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ X_ih_of
      set X₀ : ℝ := max (max X_noninj X_pr) (Real.exp 1)
      have hX₀_ge4 : 4 ≤ X₀ := by
        have : 4 ≤ X_pr := hXpr_ge4
        exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
      set C_noninj : ℝ := ∑ ℓ ∈ Finset.Icc 1 (k - 1), (k : ℝ) ^ k * C_ih_of ℓ
      obtain ⟨C_tot, hCtot_def⟩ : ∃ C_tot : ℝ,
          C_tot = C_noninj + (k.factorial : ℝ) * C_sv * (pairs.card : ℝ) *
            ((2 / Real.log 2) ^ S_r) ^ (k - 2) * C_pr := ⟨_, rfl⟩
      have hCnoninj_nn : 0 ≤ C_noninj :=
        Finset.sum_nonneg fun ℓ hℓ ↦ mul_nonneg (by positivity) (hCih_pos ℓ hℓ).le
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      refine ⟨C_tot, X₀, by rw [hCtot_def]; positivity, by linarith, fun x hx ↦ ?_⟩
      have hx4 : 4 ≤ x := hX₀_ge4.trans hx
      have hlogx_ge1 : 1 ≤ Real.log x := by
        have he1 : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he1
      have hlogx_pos : 0 < Real.log x := by linarith
      let A_x := (Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r
      let ordA := (Fintype.piFinset fun _ : Fin k ↦ A_x).filter StrictMono
      have hsplit_sum :
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ k) ≤
            (∑ ℓ ∈ Finset.Icc 1 (k - 1),
              (k : ℝ) ^ k * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ ℓ) +
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (((Fintype.piFinset fun _ : Fin k ↦
                (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter
                Function.Injective).card : ℝ)) := by
        calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ k)
            ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                ((∑ ℓ ∈ Finset.Icc 1 (k - 1), (k : ℝ) ^ k * (romanoffRepCount r n : ℝ) ^ ℓ) +
                  (((Fintype.piFinset fun _ : Fin k ↦
                    (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter
                    Function.Injective).card : ℝ)) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              have hnat := pow_le_noninj_add_inj
                ((Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r) hk_ge2
              have hreal :
                  (((Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).card : ℝ) ^ k ≤
                  (∑ ℓ ∈ Finset.Icc 1 (k - 1), (k : ℝ) ^ k *
                    (((Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).card : ℝ) ^ ℓ) +
                  (((Fintype.piFinset fun _ : Fin k ↦
                    (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter
                    Function.Injective).card : ℝ) := by
                exact_mod_cast hnat
              simpa only [romanoffRepCount_def] using hreal
          _ = (∑ ℓ ∈ Finset.Icc 1 (k - 1),
                (k : ℝ) ^ k * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ ℓ) +
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                (((Fintype.piFinset fun _ : Fin k ↦
                  (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter
                  Function.Injective).card : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have hnoninj_part :
          (∑ ℓ ∈ Finset.Icc 1 (k - 1),
            (k : ℝ) ^ k * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ ℓ) ≤
            C_noninj * x * (Real.log x) ^ ((k : ℝ) * (S_r - 1)) := by
        calc (∑ ℓ ∈ Finset.Icc 1 (k - 1),
              (k : ℝ) ^ k * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ ℓ)
            ≤ ∑ ℓ ∈ Finset.Icc 1 (k - 1),
                (k : ℝ) ^ k * (C_ih_of ℓ * x * (Real.log x) ^ ((ℓ : ℝ) * (S_r - 1))) := by
              refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
              have hx_ℓ : X_ih_of ℓ ≤ x :=
                (Finset.le_sup' X_ih_of hℓ).trans
                  ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
              exact mul_le_mul_of_nonneg_left (hih_bound ℓ hℓ x hx_ℓ) (by positivity)
          _ ≤ ∑ ℓ ∈ Finset.Icc 1 (k - 1),
                (k : ℝ) ^ k * (C_ih_of ℓ * x * (Real.log x) ^ ((k : ℝ) * (S_r - 1))) := by
              refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
              have hℓ_le : (ℓ : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (show ℓ ≤ k by have := (Finset.mem_Icc.mp hℓ).2; omega)
              have hpow : (Real.log x) ^ ((ℓ : ℝ) * (S_r - 1)) ≤
                  (Real.log x) ^ ((k : ℝ) * (S_r - 1)) :=
                Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by nlinarith)
              have hC_nn : 0 ≤ C_ih_of ℓ := (hCih_pos ℓ hℓ).le
              gcongr
          _ = C_noninj * x * (Real.log x) ^ ((k : ℝ) * (S_r - 1)) := by
              dsimp [C_noninj]; rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hordA_sieve :
          (∑ a ∈ ordA,
            (Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
              (fun j : Fin (k - 1) ↦
                (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) x : ℝ)) ≤
            C_sv * (x / (Real.log x) ^ k) *
              ∑ hs ∈ pairs, ∑ a ∈ ordA,
                ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors,
                  (1 + B_sv / (p : ℝ)) := by
        calc (∑ a ∈ ordA,
              (Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
                (fun j : Fin (k - 1) ↦
                  (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) x : ℝ))
            ≤ ∑ a ∈ ordA,
                C_sv * (x / (Real.log x) ^ k) *
                  ∑ hs ∈ pairs,
                    ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors,
                      (1 + B_sv / (p : ℝ)) := by
              refine Finset.sum_le_sum fun a ha ↦ ?_
              rcases Finset.mem_filter.mp ha with ⟨_, ha_mono⟩
              let a' : Fin k → ℕ := fun idx ↦
                if h0 : idx.1 = 0 then 2
                else 2 + (a ⟨k - 1, by omega⟩ - a ⟨idx.1 - 1, by omega⟩)
              have ha'_inj : Function.Injective a' := by
                intro i₁ i₂ heq
                by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0
                · exact Fin.ext (by omega)
                · simp only [a', h1, h2, ↓reduceDIte] at heq
                  have hlt : a ⟨i₂.1 - 1, by omega⟩ < a ⟨k - 1, by omega⟩ :=
                    ha_mono (Fin.mk_lt_mk.mpr (by omega))
                  omega
                · simp only [a', h1, h2, ↓reduceDIte] at heq
                  have hlt : a ⟨i₁.1 - 1, by omega⟩ < a ⟨k - 1, by omega⟩ :=
                    ha_mono (Fin.mk_lt_mk.mpr (by omega))
                  omega
                · simp only [a', h1, h2, ↓reduceDIte] at heq
                  have hle1 : a ⟨i₁.1 - 1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ :=
                    (ha_mono (Fin.mk_lt_mk.mpr (by omega))).le
                  have hle2 : a ⟨i₂.1 - 1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ :=
                    (ha_mono (Fin.mk_lt_mk.mpr (by omega))).le
                  have ha_eq : a ⟨i₁.1 - 1, by omega⟩ = a ⟨i₂.1 - 1, by omega⟩ := by omega
                  have hidx := congrArg Fin.val (ha_mono.injective ha_eq)
                  dsimp at hidx; exact Fin.ext (by omega)
              have ha'_ge2 : ∀ idx : Fin k, 2 ≤ a' idx := fun idx ↦ by
                dsimp [a']; split_ifs <;> omega
              have hb_eq : (fun j : Fin (k - 1) ↦
                  (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) =
                  (fun i : Fin (k - 1) ↦
                    (a' ⟨i.1 + 1, by omega⟩ : ℤ) - (a' ⟨0, by omega⟩ : ℤ)) := by
                funext j
                have hj_ne0 : ¬ (j.1 + 1 = 0) := by omega
                simp only [a', hj_ne0, ↓reduceDIte, Nat.add_sub_cancel]
                have hle : a ⟨j.1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ :=
                  (ha_mono (Fin.mk_lt_mk.mpr (by omega))).le
                omega
              have hsum_pair_le :
                  (∑ hs ∈ pairs,
                    ∏ p ∈ ((a' hs.2 : ℤ) - (a' hs.1 : ℤ)).natAbs.primeFactors,
                      (1 + B_sv / (p : ℝ))) ≤
                  ∑ hs ∈ pairs,
                    ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors,
                      (1 + B_sv / (p : ℝ)) := by
                let φ : Fin k × Fin k → Fin k × Fin k := fun hs ↦
                  if hs.1.1 = 0 then (⟨hs.2.1 - 1, by omega⟩, ⟨k - 1, by omega⟩)
                  else (⟨hs.1.1 - 1, by omega⟩, ⟨hs.2.1 - 1, by omega⟩)
                have hφ_maps : ∀ hs ∈ pairs, φ hs ∈ pairs := by
                  intro hs hhs
                  have hlt : hs.1.1 < hs.2.1 := (Finset.mem_filter.mp hhs).2
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
                  dsimp [φ]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
                have hφ_inj : Set.InjOn φ (pairs : Set (Fin k × Fin k)) := by
                  intro hs₁ hhs₁ hs₂ hhs₂ heq
                  have hlt₁ : hs₁.1.1 < hs₁.2.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hhs₁)).2
                  have hlt₂ : hs₂.1.1 < hs₂.2.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hhs₂)).2
                  dsimp [φ] at heq
                  by_cases h1 : hs₁.1.1 = 0 <;> by_cases h2 : hs₂.1.1 = 0
                  · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff] at heq
                    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                  · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff] at heq
                    omega
                  · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff] at heq
                    omega
                  · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff] at heq
                    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                have hφ_term : ∀ hs ∈ pairs,
                    (∏ p ∈ ((a' hs.2 : ℤ) - (a' hs.1 : ℤ)).natAbs.primeFactors,
                      (1 + B_sv / (p : ℝ))) =
                    ∏ p ∈ ((a (φ hs).2 : ℤ) - (a (φ hs).1 : ℤ)).natAbs.primeFactors,
                      (1 + B_sv / (p : ℝ)) := by
                  intro hs hhs
                  have hlt : hs.1.1 < hs.2.1 := (Finset.mem_filter.mp hhs).2
                  have h2_ne0 : ¬ (hs.2.1 = 0) := by omega
                  dsimp [a', φ]
                  by_cases h1 : hs.1.1 = 0
                  · simp only [h1, h2_ne0, ↓reduceIte]
                    have hle : a ⟨hs.2.1 - 1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ :=
                      (ha_mono (Fin.mk_lt_mk.mpr (by omega))).le
                    have habs : ((2 + (a ⟨k - 1, by omega⟩ - a ⟨hs.2.1 - 1, by omega⟩) : ℕ) -
                        ((2 : ℕ) : ℤ)).natAbs =
                        ((a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨hs.2.1 - 1, by omega⟩ : ℤ)).natAbs := by
                      omega
                    rw [habs]
                  · simp only [h1, h2_ne0, ↓reduceIte]
                    have hle1 : a ⟨hs.1.1 - 1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ :=
                      (ha_mono (Fin.mk_lt_mk.mpr (by omega))).le
                    have hle2 : a ⟨hs.2.1 - 1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ :=
                      (ha_mono (Fin.mk_lt_mk.mpr (by omega))).le
                    have habs :
                        ((2 + (a ⟨k - 1, by omega⟩ - a ⟨hs.2.1 - 1, by omega⟩) : ℕ) -
                          (2 + (a ⟨k - 1, by omega⟩ -
                            a ⟨hs.1.1 - 1, by omega⟩) : ℕ) : ℤ).natAbs =
                        ((a ⟨hs.2.1 - 1, by omega⟩ : ℤ) -
                          (a ⟨hs.1.1 - 1, by omega⟩ : ℤ)).natAbs := by
                      omega
                    rw [habs]
                have hsum_im :
                    (∑ uv ∈ pairs.image φ,
                      ∏ p ∈ ((a uv.2 : ℤ) - (a uv.1 : ℤ)).natAbs.primeFactors,
                        (1 + B_sv / (p : ℝ))) =
                    ∑ hs ∈ pairs,
                      ∏ p ∈ ((a (φ hs).2 : ℤ) - (a (φ hs).1 : ℤ)).natAbs.primeFactors,
                        (1 + B_sv / (p : ℝ)) :=
                  Finset.sum_image hφ_inj
                rw [Finset.sum_congr rfl hφ_term, ← hsum_im]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_maps)
                  fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
              rw [hb_eq]
              exact (h_sv a' ha'_inj ha'_ge2 x (by linarith)).trans
                (mul_le_mul_of_nonneg_left hsum_pair_le (by positivity))
          _ = C_sv * (x / (Real.log x) ^ k) *
                ∑ hs ∈ pairs, ∑ a ∈ ordA,
                  ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors,
                    (1 + B_sv / (p : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
      have hpair_fiber : ∀ hs ∈ pairs,
          (∑ a ∈ ordA,
            ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors,
              (1 + B_sv / (p : ℝ))) ≤
            (A_x.card : ℝ) ^ (k - 2) *
              ∑ uv ∈ (A_x ×ˢ A_x).filter (fun uv : ℕ × ℕ ↦ uv.1 < uv.2),
                ∏ p ∈ (uv.2 - uv.1).primeFactors, (1 + B_sv / (p : ℝ)) := by
        intro hs hhs
        have hlt_hs : hs.1 < hs.2 := (Finset.mem_filter.mp hhs).2
        let rem2 := ((Finset.univ : Finset (Fin k)).erase hs.1).erase hs.2
        have hrem2_card : rem2.card = k - 2 := by
          have h1 : hs.2 ∈ (Finset.univ : Finset (Fin k)).erase hs.1 :=
            Finset.mem_erase.mpr ⟨hlt_hs.ne', Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_fin]
          omega
        let box2 := Fintype.piFinset fun j : rem2 ↦ A_x
        have hbox2_card : box2.card = A_x.card ^ (k - 2) := by
          simp [box2, Fintype.card_piFinset, hrem2_card]
        let f_pair : (Fin k → ℕ) → (ℕ × ℕ) × (rem2 → ℕ) := fun a ↦
          ((a hs.1, a hs.2), fun j : rem2 ↦ a j.1)
        have hf_maps : ∀ a ∈ ordA,
            f_pair a ∈ ((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2) ×ˢ box2 := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨ha_pi, ha_mono⟩
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨⟨⟨Fintype.mem_piFinset.mp ha_pi _, Fintype.mem_piFinset.mp ha_pi _⟩,
            ha_mono hlt_hs⟩, fun j ↦ Fintype.mem_piFinset.mp ha_pi j.1⟩
        have hf_inj : Set.InjOn f_pair (ordA : Set (Fin k → ℕ)) := by
          intro a₁ _ a₂ _ heq
          dsimp [f_pair] at heq
          injection heq with huv hrem
          funext i
          by_cases hi1 : i = hs.1
          · subst hi1; exact congrArg Prod.fst huv
          · by_cases hi2 : i = hs.2
            · subst hi2; exact congrArg Prod.snd huv
            · have hi_mem : i ∈ rem2 :=
                Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩⟩
              exact congrFun hrem ⟨i, hi_mem⟩
        have hterm_eq : ∀ a ∈ ordA,
            (∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors, (1 + B_sv / (p : ℝ))) =
              ∏ p ∈ ((f_pair a).1.2 - (f_pair a).1.1).primeFactors, (1 + B_sv / (p : ℝ)) := by
          intro a ha
          have hlt_a : a hs.1 ≤ a hs.2 := ((Finset.mem_filter.mp ha).2 hlt_hs).le
          have hnatAbs : ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs = a hs.2 - a hs.1 := by omega
          rw [hnatAbs]
        have hsum_im :
            (∑ y ∈ ordA.image f_pair,
              ∏ p ∈ (y.1.2 - y.1.1).primeFactors, (1 + B_sv / (p : ℝ))) =
            ∑ a ∈ ordA,
              ∏ p ∈ ((f_pair a).1.2 - (f_pair a).1.1).primeFactors, (1 + B_sv / (p : ℝ)) :=
          Finset.sum_image hf_inj
        rw [Finset.sum_congr rfl hterm_eq, ← hsum_im]
        calc ∑ y ∈ ordA.image f_pair, ∏ p ∈ (y.1.2 - y.1.1).primeFactors, (1 + B_sv / (p : ℝ))
            ≤ ∑ y ∈ ((A_x ×ˢ A_x).filter fun uv : ℕ × ℕ ↦ uv.1 < uv.2) ×ˢ box2,
                ∏ p ∈ (y.1.2 - y.1.1).primeFactors, (1 + B_sv / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_maps)
                fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
          _ = (box2.card : ℝ) *
                ∑ uv ∈ (A_x ×ˢ A_x).filter (fun uv : ℕ × ℕ ↦ uv.1 < uv.2),
                  ∏ p ∈ (uv.2 - uv.1).primeFactors, (1 + B_sv / (p : ℝ)) := by
              rw [Finset.sum_product_right]
              dsimp only
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (A_x.card : ℝ) ^ (k - 2) *
                ∑ uv ∈ (A_x ×ˢ A_x).filter (fun uv : ℕ × ℕ ↦ uv.1 < uv.2),
                  ∏ p ∈ (uv.2 - uv.1).primeFactors, (1 + B_sv / (p : ℝ)) := by
              rw [hbox2_card, Nat.cast_pow]
      have hAx_pow_le : (A_x.card : ℝ) ^ (k - 2) ≤
          ((2 / Real.log 2) ^ S_r) ^ (k - 2) * (Real.log x) ^ (((k - 2 : ℕ) : ℝ) * S_r) := by
        have h1 : (A_x.card : ℝ) ≤ (2 / Real.log 2) ^ S_r * (Real.log x) ^ S_r :=
          romanoffExpCount_le_rpow_log hr_pos (by linarith)
        calc (A_x.card : ℝ) ^ (k - 2)
            ≤ ((2 / Real.log 2) ^ S_r * (Real.log x) ^ S_r) ^ (k - 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (k - 2)
          _ = ((2 / Real.log 2) ^ S_r) ^ (k - 2) * ((Real.log x) ^ S_r) ^ (k - 2) :=
              mul_pow _ _ _
          _ = ((2 / Real.log 2) ^ S_r) ^ (k - 2) * (Real.log x) ^ (((k - 2 : ℕ) : ℝ) * S_r) := by
              rw [← Real.rpow_natCast ((Real.log x) ^ S_r) (k - 2), ← Real.rpow_mul hlogx_pos.le,
                mul_comm S_r]
      have hx_pr : X_pr ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
      have hinj_part :
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (((Fintype.piFinset fun _ : Fin k ↦
              (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter
              Function.Injective).card : ℝ)) ≤
            ((k.factorial : ℝ) * C_sv * (pairs.card : ℝ) *
              ((2 / Real.log 2) ^ S_r) ^ (k - 2) * C_pr) *
              x * (Real.log x) ^ ((k : ℝ) * (S_r - 1)) := by
        calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (((Fintype.piFinset fun _ : Fin k ↦
                (Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).filter
                Function.Injective).card : ℝ))
            ≤ (k.factorial : ℝ) *
                ∑ a ∈ ordA,
                  (Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
                    (fun j : Fin (k - 1) ↦
                      (a ⟨k - 1, by omega⟩ : ℤ) - (a ⟨j.1, by omega⟩ : ℤ)) x : ℝ) :=
              sum_inj_tuples_le_ordered_primeShifts ht hr hk_ge2 (by linarith)
          _ ≤ (k.factorial : ℝ) * (C_sv * (x / (Real.log x) ^ k) *
                ∑ hs ∈ pairs, ∑ a ∈ ordA,
                  ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors,
                    (1 + B_sv / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hordA_sieve (by positivity)
          _ ≤ (k.factorial : ℝ) * (C_sv * (x / (Real.log x) ^ k) *
                ∑ _hs ∈ pairs,
                  (((2 / Real.log 2) ^ S_r) ^ (k - 2) * (Real.log x) ^ (((k - 2 : ℕ) : ℝ) * S_r)) *
                    (C_pr * (Real.log x) ^ (2 * S_r))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun hs hhs ↦ ?_) (by positivity)) (by positivity)
              exact (hpair_fiber hs hhs).trans (mul_le_mul hAx_pow_le (h_pr x hx_pr)
                (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
                (by positivity))
          _ = ((k.factorial : ℝ) * C_sv * (pairs.card : ℝ) *
                ((2 / Real.log 2) ^ S_r) ^ (k - 2) * C_pr) *
                x * ((Real.log x) ^ (((k - 2 : ℕ) : ℝ) * S_r) *
                  (Real.log x) ^ (2 * S_r) * ((Real.log x) ^ k)⁻¹) := by
              simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
          _ = ((k.factorial : ℝ) * C_sv * (pairs.card : ℝ) *
                ((2 / Real.log 2) ^ S_r) ^ (k - 2) * C_pr) *
                x * (Real.log x) ^ ((k : ℝ) * (S_r - 1)) := by
              congr 1
              rw [← Real.rpow_natCast (Real.log x) k, ← Real.rpow_neg hlogx_pos.le,
                ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
              congr 2
              have hk_sub2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub hk_ge2
              rw [hk_sub2]; ring
      calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (romanoffRepCount r n : ℝ) ^ k)
          ≤ C_noninj * x * (Real.log x) ^ ((k : ℝ) * (S_r - 1)) +
              ((k.factorial : ℝ) * C_sv * (pairs.card : ℝ) *
                ((2 / Real.log 2) ^ S_r) ^ (k - 2) * C_pr) *
                x * (Real.log x) ^ ((k : ℝ) * (S_r - 1)) :=
            hsplit_sum.trans (add_le_add hnoninj_part hinj_part)
        _ = C_tot * x * (Real.log x) ^ ((k : ℝ) * (S_r - 1)) := by
            rw [hCtot_def]; ring

end MainMomentTheorem

end Papers.arxiv_2606_06118
