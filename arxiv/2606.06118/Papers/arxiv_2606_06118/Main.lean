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

public import Papers.arxiv_2606_06118.Moments

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positive Lower Asymptotic Density of Twin Romanoff-Type Sumsets

Main results of Yuchen Ding and Liangxun Li, *On a conjecture on Romanoff type sumsets*
(`arXiv:2606.06118v2`):

- `Papers.arxiv_2606_06118.lowerAsymptoticDensity_romanoffTwinSet_pos_of_weakUniformHL`:
  **Theorem 1.1**, proving that under the weak uniform Hardy--Littlewood
  conjecture (`WeakUniformHardyLittlewoodConjecture`), for any real exponents
  $r_1, \dots, r_t \ge 1$ ($t \ge 1$) with $r_1^{-1} + \cdots + r_t^{-1} \ge 1$, the twin sumset
  $\mathcal{R}_{\mathcal{A}} \cap (\mathcal{R}_{\mathcal{A}} + 2)$ has positive lower asymptotic
  density.
- `Papers.arxiv_2606_06118.chenRomanoffConjecture_of_weakUniformHL`: **Corollary**, deducing
  Chen's conjecture (`ChenRomanoffConjecture`, Conjecture 1.1) from
  `WeakUniformHardyLittlewoodConjecture`.

## Source correspondence

- `Ding-Li.tex`:
  - Theorem 1.1 (`Ding-Li.tex:199-206`, proof `Ding-Li.tex:279-325`):
    `lowerAsymptoticDensity_romanoffTwinSet_pos_of_weakUniformHL`.
  - Corollary (`Ding-Li.tex:166-206`): `chenRomanoffConjecture_of_weakUniformHL`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset

section MainTheorems

private lemma card_lt_pairs_eq (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.2 < ab.1).card = S.card * (S.card - 1) := by
  have hdisj :
      Disjoint
        ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.2 < ab.1)
        ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.1 < ab.2) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    omega
  have hunion :
      ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.2 < ab.1) ∪
        ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.1 < ab.2) =
      (S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.1 ≠ ab.2 := by
    ext ab
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨hmem, hlt⟩ | ⟨hmem, hgt⟩) <;> exact ⟨hmem, by omega⟩
    · rintro ⟨hmem, hne⟩
      rcases lt_trichotomy ab.2 ab.1 with hlt | heq | hgt
      · exact Or.inl ⟨hmem, hlt⟩
      · exact absurd heq.symm hne
      · exact Or.inr ⟨hmem, hgt⟩
  have hswap :
      ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.1 < ab.2).card =
        ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.2 < ab.1).card := by
    refine Finset.card_bij (fun ab _ ↦ (ab.2, ab.1)) (fun ab hab ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) (fun ab hab ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product] at hab ⊢
      exact ⟨⟨hab.1.2, hab.1.1⟩, hab.2⟩
    · simp only [Finset.mem_filter, Finset.mem_product] at hab
      exact ⟨(ab.2, ab.1), by simp [hab.1.2, hab.1.1, hab.2], rfl⟩
  have hdiag_card : ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.1 = ab.2).card = S.card := by
    refine Finset.card_bij (fun ab _ ↦ ab.1) (fun ab hab ↦ ?_)
      (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun a ha ↦ ⟨(a, a), by simp [ha], rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_product] at hab
      exact hab.1.1
    · simp only [Finset.mem_filter] at ha₁ ha₂
      exact Prod.ext h (ha₁.2.symm.trans (h.trans ha₂.2))
  have hpart :
      ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.1 ≠ ab.2).card +
        ((S ×ˢ S).filter fun ab : ℕ × ℕ ↦ ab.1 = ab.2).card = (S ×ˢ S).card := by
    simpa [not_ne_iff] using
      Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun ab : ℕ × ℕ ↦ ab.1 ≠ ab.2)
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hswap, ← two_mul] at hpart
  rw [hdiag_card, Finset.card_product] at hpart
  have hmul : S.card * S.card = S.card * (S.card - 1) + S.card := by
    cases S.card with
    | zero => simp
    | succ n => simp [Nat.succ_mul]; ring
  omega

private lemma sum_mul_romanoffRepCount_ge_pairs {t : ℕ} (ht : 1 ≤ t) {r : Fin t → ℝ}
    (hr : ∀ i, 1 ≤ r i) {x δ : ℝ} (hx4 : 4 ≤ x) (_hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {c_hl : ℝ} (_hc_hl_pos : 0 < c_hl)
    (h_hl_x : ∀ h : ℕ, 2 ≤ h → Even h → (h : ℝ) ≤ (x / 2) ^ δ →
      c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2) ≤
        (((Nat.primesLE ⌊x / 2⌋₊).filter fun p ↦ (p + h).Prime).card : ℝ)) :
    (c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2)) *
        ((romanoffExpCount r ((x / 2) ^ δ) : ℝ) *
          ((romanoffExpCount r ((x / 2) ^ δ) : ℝ) - 1) / 2) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (romanoffRepCount r n : ℝ) * (romanoffRepCount r (n + 2) : ℝ) := by
  classical
  have hx2_ge2 : 2 ≤ x / 2 := by linarith
  have hx2_pos : 0 < x / 2 := by linarith
  have hx2_pow_le : (x / 2) ^ δ ≤ x / 2 := by
    calc (x / 2) ^ δ ≤ (x / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hδ_le1
      _ = x / 2 := Real.rpow_one _
  let A_sub : Finset ℕ := (Finset.Icc 1 ⌊(x / 2) ^ δ⌋₊).filter fun a ↦ a ∈ romanoffExpSet r
  have hA_card : A_sub.card = romanoffExpCount r ((x / 2) ^ δ) := by
    rw [romanoffExpCount_def]
  let pairs : Finset (ℕ × ℕ) := (A_sub ×ˢ A_sub).filter fun ab : ℕ × ℕ ↦ ab.2 < ab.1
  let fiber : ℕ × ℕ → Finset ℕ := fun ab ↦
    (Nat.primesLE ⌊x / 2⌋₊).filter fun p ↦ (p + (ab.1 - ab.2 + 2)).Prime
  let target : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 ⌊x⌋₊).biUnion fun n ↦
      (((Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r) ×ˢ
        ((Nat.primesLE (n + 2)).filter fun p ↦ (n + 2) - p ∈ romanoffExpSet r)).image
        fun pq ↦ (n, pq.1, pq.2)
  have htarget_card :
      target.card = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, romanoffRepCount r n * romanoffRepCount r (n + 2) := by
    dsimp [target]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with _ h2),
        Finset.card_product, romanoffRepCount_def, romanoffRepCount_def]
    · intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rw [Finset.mem_image] at hz₁ hz₂
      rcases hz₁ with ⟨_, _, rfl⟩
      rcases hz₂ with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hinj_sigma :
      (pairs.sigma fiber).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn
      (fun w ↦ (w.2 + w.1.1, w.2, w.2 + (w.1.1 - w.1.2 + 2))) ?_ ?_
    · rintro ⟨⟨a₁, a₂⟩, p₁⟩ hw
      rw [Finset.mem_coe, Finset.mem_sigma] at hw
      dsimp only at hw
      rcases hw with ⟨hpairs, hp₁⟩
      rw [Finset.mem_filter, Finset.mem_product] at hpairs
      rcases hpairs with ⟨⟨ha₁, ha₂⟩, ha_lt⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      dsimp only at ha₁ ha₂
      rw [Finset.mem_filter, Nat.mem_primesLE] at hp₁
      set h : ℕ := a₁ - a₂ + 2
      have hh_ge2 : 2 ≤ h := by dsimp [h]; omega
      have hp₁_le : (p₁ : ℝ) ≤ x / 2 :=
        (Nat.cast_le.mpr hp₁.1.1).trans (Nat.floor_le hx2_pos.le)
      have ha₁_le : (a₁ : ℝ) ≤ (x / 2) ^ δ :=
        (Nat.cast_le.mpr ha₁.1.2).trans (Nat.floor_le (by positivity))
      have hn_mem : p₁ + a₁ ∈ Finset.Icc 1 ⌊x⌋₊ := by
        rw [Finset.mem_Icc]
        refine ⟨by omega, Nat.le_floor ?_⟩
        push_cast; linarith
      have hp₂_le : p₁ + h ≤ p₁ + a₁ + 2 := by dsimp [h]; omega
      have hsub₁ : p₁ + a₁ - p₁ = a₁ := Nat.add_sub_cancel_left p₁ a₁
      have hsub₂ : p₁ + a₁ + 2 - (p₁ + h) = a₂ := by dsimp [h]; omega
      dsimp [target]
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨p₁ + a₁, hn_mem, Finset.mem_image.mpr ⟨(p₁, p₁ + h), ?_, rfl⟩⟩
      rw [Finset.mem_product, Finset.mem_filter, Nat.mem_primesLE,
        Finset.mem_filter, Nat.mem_primesLE]
      dsimp only
      exact ⟨⟨⟨by omega, hp₁.1.2⟩, by rw [hsub₁]; exact ha₁.2⟩,
        ⟨⟨hp₂_le, hp₁.2⟩, by rw [hsub₂]; exact ha₂.2⟩⟩
    · rintro ⟨⟨a₁, a₂⟩, p₁⟩ hw₁ ⟨⟨b₁, b₂⟩, q₁⟩ hw₂ heq
      have hlt1 : a₂ < a₁ :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hw₁)).1).2
      have hlt2 : b₂ < b₁ :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hw₂)).1).2
      dsimp only at heq
      injection heq with h1 h2
      injection h2 with hp_eq h3
      have ha₁_eq : a₁ = b₁ := by omega
      have ha₂_eq : a₂ = b₂ := by omega
      subst hp_eq; subst ha₁_eq; subst ha₂_eq; rfl
  have hfiber_lb : ∀ ab ∈ pairs,
      c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2) ≤ ((fiber ab).card : ℝ) := by
    intro ab hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha₁, ha₂⟩, ha_lt⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    set h : ℕ := ab.1 - ab.2 + 2
    have hh_ge2 : 2 ≤ h := by dsimp [h]; omega
    have hh_even : Even h := by
      have he1 : Even ab.1 := even_of_mem_romanoffExpSet hr ha₁.2
      have he2 : Even ab.2 := even_of_mem_romanoffExpSet hr ha₂.2
      have hsub_even : Even (ab.1 - ab.2) := by
        rcases he1 with ⟨k₁, hk₁⟩; rcases he2 with ⟨k₂, hk₂⟩
        exact ⟨k₁ - k₂, by omega⟩
      exact hsub_even.add even_two
    have hh_le : (h : ℝ) ≤ (x / 2) ^ δ := by
      have h2t : 2 * t ≤ ab.2 := two_mul_le_of_mem_romanoffExpSet hr ha₂.2
      have hh_nat : h ≤ ab.1 := by dsimp [h]; omega
      exact (Nat.cast_le.mpr hh_nat).trans
        ((Nat.cast_le.mpr ha₁.1.2).trans (Nat.floor_le (by positivity)))
    exact h_hl_x h hh_ge2 hh_even hh_le
  have hsum_fibers :
      (pairs.card : ℝ) * (c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2)) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (romanoffRepCount r n : ℝ) * (romanoffRepCount r (n + 2) : ℝ) := by
    calc (pairs.card : ℝ) * (c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2))
        = ∑ _ab ∈ pairs, (c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ab ∈ pairs, ((fiber ab).card : ℝ) := Finset.sum_le_sum hfiber_lb
      _ = ((pairs.sigma fiber).card : ℝ) := by
            rw [Finset.card_sigma, Nat.cast_sum]
      _ ≤ (target.card : ℝ) := Nat.cast_le.mpr hinj_sigma
      _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (romanoffRepCount r n : ℝ) * (romanoffRepCount r (n + 2) : ℝ) := by
            rw [htarget_card, Nat.cast_sum]; simp [Nat.cast_mul]
  have hpairs_real :
      (pairs.card : ℝ) =
        (romanoffExpCount r ((x / 2) ^ δ) : ℝ) *
          ((romanoffExpCount r ((x / 2) ^ δ) : ℝ) - 1) / 2 := by
    have hnat : 2 * pairs.card = A_sub.card * (A_sub.card - 1) := card_lt_pairs_eq A_sub
    rw [hA_card] at hnat
    by_cases h0 : romanoffExpCount r ((x / 2) ^ δ) = 0
    · simp [h0] at hnat ⊢; omega
    · have h1 : 1 ≤ romanoffExpCount r ((x / 2) ^ δ) := Nat.one_le_iff_ne_zero.mpr h0
      have hreal : (2 : ℝ) * (pairs.card : ℝ) =
          (romanoffExpCount r ((x / 2) ^ δ) : ℝ) *
            ((romanoffExpCount r ((x / 2) ^ δ) : ℝ) - 1) := by
        have hcast : ((2 * pairs.card : ℕ) : ℝ) =
            ((romanoffExpCount r ((x / 2) ^ δ) *
              (romanoffExpCount r ((x / 2) ^ δ) - 1) : ℕ) : ℝ) :=
          congrArg Nat.cast hnat
        push_cast [Nat.cast_sub h1] at hcast
        exact hcast
      linarith
  rw [← hpairs_real, mul_comm]
  exact hsum_fibers

/-- **Main Theorem** (Ding–Li, Theorem 1.1): assuming the weak uniform
Hardy--Littlewood conjecture (`WeakUniformHardyLittlewoodConjecture`), for any integer $t \ge 1$
and real numbers $r_1, \dots, r_t \ge 1$ satisfying $\frac{1}{r_1} + \cdots + \frac{1}{r_t} \ge 1$,
the twin Romanoff-type sumset $\mathcal{R}_{\mathcal{A}} \cap (\mathcal{R}_{\mathcal{A}} + 2)$ has
positive lower asymptotic density. -/
theorem lowerAsymptoticDensity_romanoffTwinSet_pos_of_weakUniformHL
    (hHL : WeakUniformHardyLittlewoodConjecture)
    {t : ℕ} (ht : 1 ≤ t) {r : Fin t → ℝ} (hr : ∀ i, 1 ≤ r i)
    (hsum_ge1 : (1 : ℝ) ≤ ∑ i, (r i)⁻¹) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (romanoffTwinSet r) := by
  classical
  rcases hHL with ⟨δ, hδ_pos, c_hl, hc_hl_pos, X_hl, hX_hl_ge2, h_hl⟩
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  obtain ⟨C_4, X_4, hC_4_pos, hX_4_ge2, h_4⟩ :=
    sum_romanoffRepCount_pow_le ht hr hsum_ge1 4 (by decide)
  obtain ⟨c_A, hc_A_pos, X_A, hX_A_ge4, h_A⟩ := romanoffExpCount_ge_rpow_log ht hr
  let S_r : ℝ := ∑ i, (r i)⁻¹
  have hSr_pos : 0 < S_r := lt_of_lt_of_le zero_lt_one hsum_ge1
  let B_A : ℝ := max 4 (max X_A ((2 / c_A) ^ (1 / S_r)))
  let X₀ : ℝ := max 4 (max (2 * X_hl) (max X_4 (2 * Real.exp (B_A / δ'))))
  have hX₀_ge4 : 4 ≤ X₀ := le_max_left _ _
  let C_up : ℝ := C_4 * (1 + 2 * (2 : ℝ) ^ (4 * (S_r - 1)))
  have hCup_pos : 0 < C_up := by positivity
  let c_low : ℝ := (c_hl / 4) * (c_A ^ 2 / 4) * ((δ' / 2) ^ (2 * S_r))
  have hclow_pos : 0 < c_low := by positivity
  let c_dens : ℝ := c_low ^ 2 / C_up
  have hcdens_pos : 0 < c_dens := by positivity
  refine lowerAsymptoticDensity_romanoffTwinSet_pos_of_eventually (X₀ := X₀) hcdens_pos
    (by linarith) ?_
  intro x hx
  have hx4 : 4 ≤ x := hX₀_ge4.trans hx
  have hx_pos : 0 < x := by linarith
  have hx2_ge2 : 2 ≤ x / 2 := by linarith
  have hx2_pos : 0 < x / 2 := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx2_pos : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    have h2x_le_x2 : 2 * x ≤ x ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by positivity) h2x_le_x2
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogx2_ge : (1 / 2) * Real.log x ≤ Real.log (x / 2) := by
    have hx_le : x ≤ (x / 2) ^ 2 := by nlinarith
    have h1 := Real.log_le_log hx_pos hx_le
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  have hlogx2_le : Real.log (x / 2) ≤ Real.log x :=
    Real.log_le_log hx2_pos (by linarith)
  -- Step 1: Lower bound on ∑_{n ≤ x} f_A(n) f_A(n + 2)
  have hhl_x2 : X_hl ≤ x / 2 := by
    have : 2 * X_hl ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    linarith
  have h_hl_x' : ∀ h : ℕ, 2 ≤ h → Even h → (h : ℝ) ≤ (x / 2) ^ δ' →
      c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2) ≤
        (((Nat.primesLE ⌊x / 2⌋₊).filter fun p ↦ (p + h).Prime).card : ℝ) := by
    intro h hh2 hheven hhle
    have hhle' : (h : ℝ) ≤ (x / 2) ^ δ :=
      hhle.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hδ'_le_δ)
    exact h_hl (x / 2) hhl_x2 h hh2 hheven hhle'
  have hBA_le_pow : B_A ≤ (x / 2) ^ δ' := by
    have h1 : 2 * Real.exp (B_A / δ') ≤ x :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
    have h2 : Real.exp (B_A / δ') ≤ x / 2 := by linarith
    have h3 : B_A / δ' ≤ Real.log (x / 2) := by
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have h4 : B_A ≤ Real.log ((x / 2) ^ δ') := by
      rw [Real.log_rpow hx2_pos, ← div_le_iff₀' hδ'_pos]
      exact h3
    calc B_A ≤ Real.log ((x / 2) ^ δ') := h4
      _ ≤ (x / 2) ^ δ' := Real.log_le_self (Real.rpow_nonneg hx2_pos.le _)
  have hA_lb :=
    h_A ((x / 2) ^ δ') ((le_max_left _ _).trans ((le_max_right _ _).trans hBA_le_pow))
  have hlog_pow_eq : Real.log ((x / 2) ^ δ') = δ' * Real.log (x / 2) :=
    Real.log_rpow hx2_pos δ'
  have hlog_pow_pos : 0 < Real.log ((x / 2) ^ δ') := by
    rw [hlog_pow_eq]; positivity
  have hcA_ge2 : 2 ≤ c_A * (Real.log ((x / 2) ^ δ')) ^ S_r := by
    have hBA_ge : (2 / c_A) ^ (1 / S_r) ≤ B_A :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hlog_ge : (2 / c_A) ^ (1 / S_r) ≤ Real.log ((x / 2) ^ δ') := by
      have h1 : 2 * Real.exp (B_A / δ') ≤ x :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
      have h2 : B_A / δ' ≤ Real.log (x / 2) := by
        have := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (B_A / δ') ≤ x / 2)
        rwa [Real.log_exp] at this
      rw [hlog_pow_eq]
      exact hBA_ge.trans ((div_le_iff₀' hδ'_pos).mp h2)
    have hpow : 2 / c_A ≤ (Real.log ((x / 2) ^ δ')) ^ S_r := by
      calc 2 / c_A = ((2 / c_A) ^ (1 / S_r)) ^ S_r := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hSr_pos.ne', Real.rpow_one]
        _ ≤ (Real.log ((x / 2) ^ δ')) ^ S_r :=
            Real.rpow_le_rpow (by positivity) hlog_ge hSr_pos.le
    rw [div_le_iff₀' hc_A_pos] at hpow
    exact hpow
  set A_cnt : ℝ := (romanoffExpCount r ((x / 2) ^ δ') : ℝ)
  have hA_cnt_ge2 : 2 ≤ A_cnt := hcA_ge2.trans hA_lb
  have hA_choose_lb : (c_A ^ 2 / 4) * ((δ' / 2) ^ (2 * S_r)) * (Real.log x) ^ (2 * S_r) ≤
      A_cnt * (A_cnt - 1) / 2 := by
    have h1 : A_cnt ^ 2 / 4 ≤ A_cnt * (A_cnt - 1) / 2 := by nlinarith
    have h2 : (c_A * (Real.log ((x / 2) ^ δ')) ^ S_r) ^ 2 ≤ A_cnt ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA_lb 2
    have h3 : ((δ' / 2) * Real.log x) ^ (2 * S_r) ≤ ((Real.log ((x / 2) ^ δ')) ^ S_r) ^ 2 := by
      have hbase : (δ' / 2) * Real.log x ≤ Real.log ((x / 2) ^ δ') := by
        rw [hlog_pow_eq]
        calc (δ' / 2) * Real.log x = δ' * ((1 / 2) * Real.log x) := by ring
          _ ≤ δ' * Real.log (x / 2) := mul_le_mul_of_nonneg_left hlogx2_ge hδ'_pos.le
      calc ((δ' / 2) * Real.log x) ^ (2 * S_r)
          = (((δ' / 2) * Real.log x) ^ S_r) ^ 2 := by
              rw [← Real.rpow_natCast (_ ^ S_r) 2, ← Real.rpow_mul (by positivity),
                Nat.cast_ofNat, mul_comm S_r]
        _ ≤ ((Real.log ((x / 2) ^ δ')) ^ S_r) ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (Real.rpow_le_rpow (by positivity) hbase hSr_pos.le) 2
    rw [Real.mul_rpow (by positivity) hlogx_pos.le] at h3
    calc (c_A ^ 2 / 4) * ((δ' / 2) ^ (2 * S_r)) * (Real.log x) ^ (2 * S_r)
        = (c_A ^ 2 * (((δ' / 2) ^ (2 * S_r)) * (Real.log x) ^ (2 * S_r))) / 4 := by ring
      _ ≤ (c_A ^ 2 * ((Real.log ((x / 2) ^ δ')) ^ S_r) ^ 2) / 4 := by
            gcongr
      _ = ((c_A * (Real.log ((x / 2) ^ δ')) ^ S_r) ^ 2) / 4 := by ring
      _ ≤ A_cnt ^ 2 / 4 := by gcongr
      _ ≤ A_cnt * (A_cnt - 1) / 2 := h1
  have hhl_term_lb : (c_hl / 4) * (x / (Real.log x) ^ 2) ≤
      c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2) := by
    have hsq : (Real.log (x / 2)) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlogx2_pos.le hlogx2_le 2
    have hdiv : (x / 2) / (Real.log x) ^ 2 ≤ (x / 2) / (Real.log (x / 2)) ^ 2 :=
      div_le_div_of_nonneg_left hx2_pos.le (sq_pos_of_pos hlogx2_pos) hsq
    calc (c_hl / 4) * (x / (Real.log x) ^ 2)
        ≤ c_hl * ((x / 2) / (Real.log x) ^ 2) := by
            have : 0 ≤ c_hl * x * ((Real.log x) ^ 2)⁻¹ := by positivity
            ring_nf at this ⊢
            linarith
      _ ≤ c_hl * ((x / 2) / (Real.log (x / 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv hc_hl_pos.le
  let I := Finset.Icc 1 ⌊x⌋₊
  have hsum_prod_lb :
      c_low * x * (Real.log x) ^ (2 * (S_r - 1)) ≤
        ∑ n ∈ I, (romanoffRepCount r n : ℝ) * (romanoffRepCount r (n + 2) : ℝ) := by
    have hcomb :=
      (mul_le_mul hhl_term_lb hA_choose_lb (by positivity) (by positivity)).trans
        (sum_mul_romanoffRepCount_ge_pairs ht hr hx4 hδ'_pos hδ'_le1 hc_hl_pos h_hl_x')
    have heq_lhs :
        ((c_hl / 4) * (x / (Real.log x) ^ 2)) *
          ((c_A ^ 2 / 4) * ((δ' / 2) ^ (2 * S_r)) * (Real.log x) ^ (2 * S_r)) =
        c_low * x * (Real.log x) ^ (2 * (S_r - 1)) := by
      dsimp [c_low]
      rw [div_eq_mul_inv (a := x), ← Real.rpow_natCast (Real.log x) 2, Nat.cast_ofNat,
        ← Real.rpow_neg hlogx_pos.le]
      calc (c_hl / 4) * (x * (Real.log x) ^ (-(2 : ℝ))) *
            ((c_A ^ 2 / 4) * ((δ' / 2) ^ (2 * S_r)) * (Real.log x) ^ (2 * S_r))
          = ((c_hl / 4) * (c_A ^ 2 / 4) * ((δ' / 2) ^ (2 * S_r))) * x *
              ((Real.log x) ^ (2 * S_r) * (Real.log x) ^ (-(2 : ℝ))) := by ring
        _ = ((c_hl / 4) * (c_A ^ 2 / 4) * ((δ' / 2) ^ (2 * S_r))) * x *
              (Real.log x) ^ (2 * (S_r - 1)) := by
            rw [← Real.rpow_add hlogx_pos]
            congr 2; ring
    rwa [heq_lhs] at hcomb
  -- Step 2: Upper bound on ∑_{n ≤ x} f_A(n) f_A(n + 2) via twice Cauchy–Schwarz & Theorem 2.2
  have hx_X4 : X_4 ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hmom_x :
      (∑ n ∈ I, (romanoffRepCount r n : ℝ) ^ 4) ≤
        C_4 * x * (Real.log x) ^ (4 * (S_r - 1)) := by
    simpa [I] using h_4 x hx_X4
  have hmom_x2 :
      (∑ n ∈ I, (romanoffRepCount r (n + 2) : ℝ) ^ 4) ≤
        (2 * (2 : ℝ) ^ (4 * (S_r - 1)) * C_4) * x * (Real.log x) ^ (4 * (S_r - 1)) := by
    have hshift :
        (∑ n ∈ I, (romanoffRepCount r (n + 2) : ℝ) ^ 4) ≤
          ∑ m ∈ Finset.Icc 1 ⌊2 * x⌋₊, (romanoffRepCount r m : ℝ) ^ 4 := by
      have himg : (∑ n ∈ I, (romanoffRepCount r (n + 2) : ℝ) ^ 4) =
          ∑ m ∈ I.image (fun n ↦ n + 2), (romanoffRepCount r m : ℝ) ^ 4 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      rw [Finset.mem_Icc] at hn ⊢
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hn.2
      exact ⟨by omega, Nat.le_floor (by push_cast; linarith)⟩
    have h2x := h_4 (2 * x) (by linarith)
    have hlog2x_pow : (Real.log (2 * x)) ^ (4 * (S_r - 1)) ≤
        (2 : ℝ) ^ (4 * (S_r - 1)) * (Real.log x) ^ (4 * (S_r - 1)) := by
      calc (Real.log (2 * x)) ^ (4 * (S_r - 1))
          ≤ (2 * Real.log x) ^ (4 * (S_r - 1)) :=
            Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog2x_le (by linarith)
        _ = (2 : ℝ) ^ (4 * (S_r - 1)) * (Real.log x) ^ (4 * (S_r - 1)) :=
            Real.mul_rpow zero_le_two hlogx_pos.le
    calc (∑ n ∈ I, (romanoffRepCount r (n + 2) : ℝ) ^ 4)
        ≤ C_4 * (2 * x) * (Real.log (2 * x)) ^ (4 * (S_r - 1)) := hshift.trans (by simpa using h2x)
      _ ≤ C_4 * (2 * x) * ((2 : ℝ) ^ (4 * (S_r - 1)) * (Real.log x) ^ (4 * (S_r - 1))) := by
            gcongr
      _ = (2 * (2 : ℝ) ^ (4 * (S_r - 1)) * C_4) * x * (Real.log x) ^ (4 * (S_r - 1)) := by ring
  have hcs2 :
      (∑ n ∈ I, (romanoffRepCount r n : ℝ) ^ 2 * (romanoffRepCount r (n + 2) : ℝ) ^ 2) ≤
        C_up * x * (Real.log x) ^ (4 * (S_r - 1)) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun n ↦ (romanoffRepCount r n : ℝ) ^ 2) (fun n ↦ (romanoffRepCount r (n + 2) : ℝ) ^ 2)
    have hpow4_1 : ∀ n ∈ I, ((romanoffRepCount r n : ℝ) ^ 2) ^ 2 = (romanoffRepCount r n : ℝ) ^ 4 :=
      fun _ _ ↦ by ring
    have hpow4_2 : ∀ n ∈ I,
        ((romanoffRepCount r (n + 2) : ℝ) ^ 2) ^ 2 = (romanoffRepCount r (n + 2) : ℝ) ^ 4 :=
      fun _ _ ↦ by ring
    simp only [Finset.sum_congr rfl hpow4_1, Finset.sum_congr rfl hpow4_2] at hsq
    have hprod_bound :
        (∑ n ∈ I, (romanoffRepCount r n : ℝ) ^ 4) *
          (∑ n ∈ I, (romanoffRepCount r (n + 2) : ℝ) ^ 4) ≤
          (C_up * x * (Real.log x) ^ (4 * (S_r - 1))) ^ 2 := by
      calc (∑ n ∈ I, (romanoffRepCount r n : ℝ) ^ 4) *
            (∑ n ∈ I, (romanoffRepCount r (n + 2) : ℝ) ^ 4)
          ≤ (C_4 * x * (Real.log x) ^ (4 * (S_r - 1))) *
              ((2 * (2 : ℝ) ^ (4 * (S_r - 1)) * C_4) * x * (Real.log x) ^ (4 * (S_r - 1))) :=
            mul_le_mul hmom_x hmom_x2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (C_4 * (2 * (2 : ℝ) ^ (4 * (S_r - 1)) * C_4)) *
              (x * (Real.log x) ^ (4 * (S_r - 1))) ^ 2 := by ring
        _ ≤ C_up ^ 2 * (x * (Real.log x) ^ (4 * (S_r - 1))) ^ 2 := by
            have hC_sq : C_4 * (2 * (2 : ℝ) ^ (4 * (S_r - 1)) * C_4) ≤ C_up ^ 2 := by
              dsimp [C_up]
              nlinarith [show 0 ≤ C_4 ^ 2 by positivity,
                show 0 ≤ 4 * ((2 : ℝ) ^ (4 * (S_r - 1))) ^ 2 * C_4 ^ 2 by positivity]
            gcongr
        _ = (C_up * x * (Real.log x) ^ (4 * (S_r - 1))) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' (hsq.trans hprod_bound) (by positivity)).2
  let I_pos := I.filter fun n ↦ 0 < romanoffRepCount r n * romanoffRepCount r (n + 2)
  have hcs1 :
      (∑ n ∈ I, (romanoffRepCount r n : ℝ) * (romanoffRepCount r (n + 2) : ℝ)) ^ 2 ≤
        (I_pos.card : ℝ) * (C_up * x * (Real.log x) ^ (4 * (S_r - 1))) := by
    have hsum_restrict :
        ∑ n ∈ I, (romanoffRepCount r n : ℝ) * (romanoffRepCount r (n + 2) : ℝ) =
          ∑ n ∈ I_pos,
            (1 : ℝ) * ((romanoffRepCount r n : ℝ) * (romanoffRepCount r (n + 2) : ℝ)) := by
      simp only [one_mul, I_pos, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hpos : 0 < romanoffRepCount r n * romanoffRepCount r (n + 2)
      · rw [ite_eq_left hpos]
      · rw [ite_eq_right hpos]
        have h0 : romanoffRepCount r n * romanoffRepCount r (n + 2) = 0 :=
          Nat.eq_zero_of_not_pos hpos
        rcases Nat.mul_eq_zero.mp h0 with h1 | h2
        · simp [h1]
        · simp [h2]
    rw [hsum_restrict]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq I_pos
      (fun _ ↦ (1 : ℝ)) (fun n ↦ (romanoffRepCount r n : ℝ) * (romanoffRepCount r (n + 2) : ℝ))
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at hsq
    have hsub_le :
        (∑ n ∈ I_pos, (romanoffRepCount r n : ℝ) ^ 2 * (romanoffRepCount r (n + 2) : ℝ) ^ 2) ≤
          ∑ n ∈ I, (romanoffRepCount r n : ℝ) ^ 2 * (romanoffRepCount r (n + 2) : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
    exact hsq.trans (mul_le_mul_of_nonneg_left (hsub_le.trans hcs2) (Nat.cast_nonneg _))
  -- Step 3: Deduce c_dens * x ≤ I_pos.card
  have hsq_lower :
      (c_low * x * (Real.log x) ^ (2 * (S_r - 1))) ^ 2 ≤
        (I_pos.card : ℝ) * (C_up * x * (Real.log x) ^ (4 * (S_r - 1))) :=
    (pow_le_pow_left₀ (by positivity) hsum_prod_lb 2).trans hcs1
  have hpow_four_eq :
      ((Real.log x) ^ (2 * (S_r - 1))) ^ 2 = (Real.log x) ^ (4 * (S_r - 1)) := by
    rw [← Real.rpow_natCast (_ ^ (2 * (S_r - 1))) 2, ← Real.rpow_mul hlogx_pos.le, Nat.cast_ofNat]
    congr 1; ring
  have hfactor_pos : 0 < x * (Real.log x) ^ (4 * (S_r - 1)) := by positivity
  have hsq_rw :
      (c_low ^ 2 * x) * (x * (Real.log x) ^ (4 * (S_r - 1))) ≤
        ((I_pos.card : ℝ) * C_up) * (x * (Real.log x) ^ (4 * (S_r - 1))) := by
    calc (c_low ^ 2 * x) * (x * (Real.log x) ^ (4 * (S_r - 1)))
        = (c_low * x * (Real.log x) ^ (2 * (S_r - 1))) ^ 2 := by
            rw [← hpow_four_eq]; ring
      _ ≤ (I_pos.card : ℝ) * (C_up * x * (Real.log x) ^ (4 * (S_r - 1))) := hsq_lower
      _ = ((I_pos.card : ℝ) * C_up) * (x * (Real.log x) ^ (4 * (S_r - 1))) := by ring
  have hcancel := le_of_mul_le_mul_right hsq_rw hfactor_pos
  dsimp [c_dens]
  rw [div_mul_eq_mul_div, div_le_iff₀ hCup_pos]
  exact hcancel

/-- **Corollary** (Ding–Li, Corollary to Theorem 1.1, lines 199–202): assuming the weak uniform
Hardy--Littlewood conjecture (`WeakUniformHardyLittlewoodConjecture`), Chen's conjecture
(`ChenRomanoffConjecture`, Conjecture 1.1) holds. -/
theorem chenRomanoffConjecture_of_weakUniformHL
    (hHL : WeakUniformHardyLittlewoodConjecture) :
    ChenRomanoffConjecture := by
  intro t r ht hr hsum_ge1
  refine lowerAsymptoticDensity_romanoffTwinSet_pos_of_weakUniformHL hHL ht
    (fun i ↦ by exact_mod_cast hr i) hsum_ge1

end MainTheorems

end Papers.arxiv_2606_06118
