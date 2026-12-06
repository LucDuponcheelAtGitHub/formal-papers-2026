module

public import Papers.arxiv_2602_11796.DoubleDerangementBonferroni

import Papers.arxiv_2602_11796.DoubleDerangementAnalytic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Double Derangement Lower Bound and Small-`n` Counterexample
Formalizes the small-`n` counterexample (`doubleder_counterexample_fin_five`) showing that the
unguarded double-derangement lower bound fails at `n = 5`, together with the repaired bound
(`doubleder`) for `n ≥ 200` proved via the Bonferroni reduction and alternating-sum analytic
estimates (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset

/-! ### 1. Counterexample to Unguarded Double Derangement at `n = 5` -/

/-- Counterexample at `n = 5` showing that the double-derangement lower bound requires `n`
sufficiently large: there exist partial permutations `σ`, `π` on `Fin 5` and a size-`2` partial
permutation `{p, q}` disjoint from both `σ` and `π` such that `permAvoidTwo 5 σ π p q` is empty,
whereas the claimed lower bound is strictly positive. -/
theorem doubleder_counterexample_fin_five :
    ∃ (σ π : Finset (Fin 5 × Fin 5)) (p q : Fin 5 × Fin 5),
      IsPartialPerm 5 σ ∧ IsPartialPerm 5 π ∧ IsPartialPerm 5 {p, q} ∧ #{p, q} = 2 ∧
      p ∉ σ ∧ q ∉ σ ∧ p ∉ π ∧ q ∉ π ∧
      #(permAvoidTwo 5 σ π p q) = 0 ∧
      (#(permAvoidTwo 5 σ π p q) : ℝ) <
        ((5 - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
          2 * ((5 - 3).factorial : ℝ) / (Real.exp 1) ^ 2 := by
  let s₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  let s₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 3 4
  let σ := BooleanFunction.permGraph 5 s₁; let π := BooleanFunction.permGraph 5 s₂
  let p : Fin 5 × Fin 5 := (0, 0); let q : Fin 5 × Fin 5 := (1, 1)
  have hpq : IsPartialPerm 5 ({p, q} : Finset (Fin 5 × Fin 5)) := by
    rw [isPartialPerm_iff]; simp only [Finset.mem_insert, Finset.mem_singleton, p, q]
    exact ⟨by rintro a (rfl | rfl) b (rfl | rfl) h <;> simp_all,
      by rintro a (rfl | rfl) b (rfl | rfl) h <;> simp_all⟩
  have hpq_card : #({p, q} : Finset (Fin 5 × Fin 5)) = 2 := by rw [Finset.card_pair]; simp [p, q]
  have hpσ : p ∉ σ := by simp [σ, p, s₁, BooleanFunction.mem_permGraph_iff]
  have hqσ : q ∉ σ := by simp [σ, q, s₁, BooleanFunction.mem_permGraph_iff]
  have hpπ : p ∉ π := by simp only [π, p, s₂, BooleanFunction.mem_permGraph_iff]; decide
  have hqπ : q ∉ π := by simp only [π, q, s₂, BooleanFunction.mem_permGraph_iff]; decide
  have hempty : permAvoidTwo 5 σ π p q = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro τ hτ
    obtain ⟨h0, h1, hS, hT⟩ := mem_permAvoidTwo_iff_forall.mp hτ
    simp only [p, q] at h0 h1
    have hinj : ∀ a b : Fin 5, a ≠ b → (τ a).val ≠ (τ b).val := fun _ _ h he ↦
      h (τ.injective (Fin.ext he))
    have hS_ne : ∀ i : Fin 5, s₁ i = i → (τ i).val ≠ i.val := fun i hi he ↦
      hS (i, i) (BooleanFunction.mem_permGraph_iff.mpr hi) (Fin.ext he)
    have hT_ne : ∀ i j : Fin 5, s₂ i = j → (τ i).val ≠ j.val := fun i j hij he ↦
      hT (i, j) (BooleanFunction.mem_permGraph_iff.mpr hij) (Fin.ext he)
    have := congrArg Fin.val h0; have := congrArg Fin.val h1
    have := hinj 3 0 (by decide); have := hinj 3 1 (by decide); have := hinj 3 4 (by decide)
    have := hinj 4 0 (by decide); have := hinj 4 1 (by decide)
    have := hS_ne 3 (by decide); have := hS_ne 4 (by decide)
    have := hT_ne 3 4 (by decide); have := hT_ne 4 3 (by decide)
    omega
  have hcard : #(permAvoidTwo 5 σ π p q) = 0 := by rw [hempty, Finset.card_empty]
  refine ⟨σ, π, p, q, isPartialPerm_permGraph 5 s₁, isPartialPerm_permGraph 5 s₂, hpq,
    hpq_card, hpσ, hqσ, hpπ, hqπ, hcard, ?_⟩
  rw [hcard]; norm_num [Nat.factorial]
  exact div_lt_div_of_pos_right (by norm_num) (Real.exp_pos 2)

/-! ### 2. Normalized Bonferroni Functional and Main Double-Derangement Theorem -/

section NormalizedBonferroni

private noncomputable def S0 (R m E : ℕ) : ℝ := altSum R E m

private noncomputable def S1 (R m E : ℕ) : ℝ :=
  ∑ j ∈ Finset.range R,
    (-1 : ℝ) ^ j * (if 2 ≤ j then ((E - 2).choose (j - 2) : ℝ) else 0) *
      ((m - j).factorial : ℝ) / (m.factorial : ℝ)

private noncomputable def oddTail (a R m E : ℕ) : ℝ :=
  ∑ j ∈ Finset.range R,
    (if j % 2 = 1 ∧ a ≤ j then ((E - a).choose (j - a) : ℝ) else 0) *
      ((m - j).factorial : ℝ) / (m.factorial : ℝ)

private noncomputable def S3 (R m E : ℕ) : ℝ := oddTail 3 R m E

private noncomputable def S5 (R m E : ℕ) : ℝ := oddTail 4 R m E

private noncomputable def valNorm (R m E C : ℕ) : ℝ :=
  S0 R m E - (C : ℝ) * S1 R m E - (E : ℝ) * S3 R m E - (C.choose 2 : ℝ) * S5 R m E

private lemma oddTail_nonneg (a R m E : ℕ) : 0 ≤ oddTail a R m E := by
  rw [oddTail]; exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity

private lemma oddTail_mono_E {a R m E₁ E₂ : ℕ} (hE : E₁ ≤ E₂) :
    oddTail a R m E₁ ≤ oddTail a R m E₂ := by
  rw [oddTail, oddTail]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  split_ifs
  · exact_mod_cast Nat.choose_le_choose (j - a) (Nat.sub_le_sub_right hE a)
  · exact le_rfl

private lemma S1_eq_altSum {R m E : ℕ} (hR : 2 ≤ R) (hRm : R ≤ m) :
    S1 R m E = (((m - 2).factorial : ℝ) / (m.factorial : ℝ)) * altSum (R - 2) (E - 2) (m - 2) := by
  rw [S1, altSum_def, Finset.mul_sum]
  have hrew : ∀ j ∈ Finset.range R,
      (-1 : ℝ) ^ j * (if 2 ≤ j then ((E - 2).choose (j - 2) : ℝ) else 0) *
        ((m - j).factorial : ℝ) / (m.factorial : ℝ) =
      if 2 ≤ j then (((m - 2).factorial : ℝ) / (m.factorial : ℝ)) *
        ((-1 : ℝ) ^ (j - 2) * altTerm (E - 2) (m - 2) (j - 2)) else 0 := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    by_cases h2 : 2 ≤ j
    · simp only [h2, ite_true]
      have hp : (-1 : ℝ) ^ j = (-1 : ℝ) ^ (j - 2) := by
        conv_lhs => rw [show j = 2 + (j - 2) by omega, pow_add]
        norm_num
      rw [hp]
      have hc := choose_mul_fact_div (E' := E - 2) h2 (by omega : j ≤ m)
      calc (-1 : ℝ) ^ (j - 2) * ((E - 2).choose (j - 2) : ℝ) *
            ((m - j).factorial : ℝ) / (m.factorial : ℝ)
          = (-1 : ℝ) ^ (j - 2) *
              (((E - 2).choose (j - 2) : ℝ) * ((m - j).factorial : ℝ) /
                (m.factorial : ℝ)) := by ring
        _ = (-1 : ℝ) ^ (j - 2) *
              ((((m - 2).factorial : ℝ) / (m.factorial : ℝ)) *
                altTerm (E - 2) (m - 2) (j - 2)) := by rw [hc]
        _ = (((m - 2).factorial : ℝ) / (m.factorial : ℝ)) *
              ((-1 : ℝ) ^ (j - 2) * altTerm (E - 2) (m - 2) (j - 2)) := by ring
    · simp [h2]
  rw [Finset.sum_congr rfl hrew]
  exact sum_range_ite_ge 2 R hR (fun k ↦
    (((m - 2).factorial : ℝ) / (m.factorial : ℝ)) * ((-1 : ℝ) ^ k * altTerm (E - 2) (m - 2) k))

private lemma valNorm_le_of_le {m E C : ℕ} (hm : 198 ≤ m) (hCE : C ≤ E) (hE : E ≤ 2 * m) :
    valNorm (2 * (m.log2 + 8)) m E E ≤ valNorm (2 * (m.log2 + 8)) m E C := by
  set R := 2 * (m.log2 + 8)
  have hlog : 7 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have h6R : 6 * R ≤ m := by dsimp [R]; linarith [log2_bound hm]
  have hS1_nn : 0 ≤ S1 R m E := by
    rw [S1_eq_altSum (by omega) (by omega)]
    have hb := altSum_bounds (E' := E - 2) (M' := m - 2) (K := R - 2)
      (by omega) (by omega) (by omega) (by omega)
    exact mul_nonneg (by positivity) (by linarith [hb.1])
  have h1 : (C : ℝ) * S1 R m E ≤ (E : ℝ) * S1 R m E :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hCE) hS1_nn
  have h2 : (C.choose 2 : ℝ) * S5 R m E ≤ (E.choose 2 : ℝ) * S5 R m E :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 hCE)
      (oddTail_nonneg 4 R m E)
  dsimp [valNorm]; linarith

private lemma S0_sub_succ {m E : ℕ} (hm : 198 ≤ m) :
    (m : ℝ) * (S0 (2 * (m.log2 + 8)) m E - S0 (2 * (m.log2 + 8)) m (E + 1)) =
      altSum (2 * (m.log2 + 8) - 1) E (m - 1) := by
  set R := 2 * (m.log2 + 8)
  have hlog : 7 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have h6R : 6 * R ≤ m := by dsimp [R]; linarith [log2_bound hm]
  rw [S0, S0, altSum_sub_succ (by omega) (by omega), ← mul_assoc,
    mul_one_div_cancel (by positivity), one_mul]

private lemma S1_sub_succ_mul_le {m E : ℕ} (hm : 198 ≤ m) (hE : E < 2 * m) :
    (m : ℝ) * ((E : ℝ) * S1 (2 * (m.log2 + 8)) m E -
      ((E + 1 : ℕ) : ℝ) * S1 (2 * (m.log2 + 8)) m (E + 1)) ≤ 0.02 := by
  set R := 2 * (m.log2 + 8)
  have hlog : 7 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have h6R : 6 * R ≤ m := by dsimp [R]; linarith [log2_bound hm]
  have hS1_nn : 0 ≤ S1 R m (E + 1) := by
    rw [S1_eq_altSum (by omega) (by omega)]
    have hb := altSum_bounds (E' := E + 1 - 2) (M' := m - 2) (K := R - 2)
      (by omega) (by omega) (by omega) (by omega)
    exact mul_nonneg (by positivity) (by linarith [hb.1])
  by_cases hE2 : 2 ≤ E
  · have hsub : S1 R m E - S1 R m (E + 1) =
        (((m - 3).factorial : ℝ) / (m.factorial : ℝ)) * altSum (R - 3) (E - 2) (m - 3) := by
      rw [S1_eq_altSum (by omega) (by omega), S1_eq_altSum (by omega) (by omega),
        ← mul_sub, show E + 1 - 2 = (E - 2) + 1 by omega,
        altSum_sub_succ (by omega) (by omega), show R - 2 - 1 = R - 3 by omega,
        show m - 2 - 1 = m - 3 by omega, ← mul_assoc]
      congr 1
      have hm2f : ((m - 2).factorial : ℝ) = ((m : ℝ) - 2) * ((m - 3).factorial : ℝ) := by
        have h := Nat.mul_factorial_pred (by omega : m - 2 ≠ 0)
        rw [show m - 2 - 1 = m - 3 by omega] at h
        have hc : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
        rw [← hc]; exact_mod_cast h.symm
      have hm20 : (m : ℝ) - 2 ≠ 0 := by
        have : (198 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [hm2f, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
      field_simp
    have hb := altSum_bounds (E' := E - 2) (M' := m - 3) (K := R - 3)
      (by omega) (by omega) (by omega) (by omega)
    have hdiff_le : S1 R m E - S1 R m (E + 1) ≤
        (((m - 3).factorial : ℝ) / (m.factorial : ℝ)) * 1.1 := by
      rw [hsub]; exact mul_le_mul_of_nonneg_left hb.2 (by positivity)
    have hsplit : (E : ℝ) * S1 R m E - ((E + 1 : ℕ) : ℝ) * S1 R m (E + 1) ≤
        (E : ℝ) * (S1 R m E - S1 R m (E + 1)) := by push_cast; linarith
    have hmR : (198 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    have hER : (E : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hE.le
    calc (m : ℝ) * ((E : ℝ) * S1 R m E - ((E + 1 : ℕ) : ℝ) * S1 R m (E + 1))
        ≤ (m : ℝ) * ((E : ℝ) * (S1 R m E - S1 R m (E + 1))) :=
          mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg m)
      _ ≤ (m : ℝ) * ((2 * (m : ℝ)) * ((((m - 3).factorial : ℝ) / (m.factorial : ℝ)) * 1.1)) := by
          gcongr
          rw [hsub]
          exact mul_nonneg (by positivity) (by linarith [hb.1])
      _ = 2.2 * ((m : ℝ) / ((m : ℝ) - 2)) / ((m : ℝ) - 1) := by
          rw [fact_div_fact_sub (by omega : 3 ≤ m), Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_one]
          simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat]
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          have hm10 : (m : ℝ) - 1 ≠ 0 := by linarith
          have hm20 : (m : ℝ) - 2 ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 2.2 * (198 / 196) / ((m : ℝ) - 1) := by
          have : (m : ℝ) / ((m : ℝ) - 2) ≤ 198 / 196 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          gcongr
      _ ≤ 2.2 * (198 / 196) / 197 := by gcongr; linarith
      _ ≤ 0.02 := by norm_num
  · have hEq : S1 R m E = S1 R m (E + 1) := by
      dsimp [S1]; rw [show E - 2 = 0 by omega, show E + 1 - 2 = 0 by omega]
    have hle : (E : ℝ) * S1 R m E - ((E + 1 : ℕ) : ℝ) * S1 R m (E + 1) ≤ 0 := by
      rw [← hEq]; push_cast; nlinarith
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)).trans (by norm_num)

private lemma valNorm_mono {m E : ℕ} (hm : 198 ≤ m) (hE : E ≤ 2 * m) :
    valNorm (2 * (m.log2 + 8)) m (2 * m) (2 * m) ≤ valNorm (2 * (m.log2 + 8)) m E E := by
  set R := 2 * (m.log2 + 8)
  have hlog : 7 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have h6R : 6 * R ≤ m := by dsimp [R]; linarith [log2_bound hm]
  have hstep : ∀ k < 2 * m, valNorm R m (k + 1) (k + 1) ≤ valNorm R m k k := fun k hk ↦ by
    have h0 : (m : ℝ) * (S0 R m k - S0 R m (k + 1)) = altSum (R - 1) k (m - 1) :=
      S0_sub_succ hm
    have hb := altSum_bounds (E' := k) (M' := m - 1) (K := R - 1)
      (by omega) (by omega) (by omega) (by omega)
    have h1 : (m : ℝ) * ((k : ℝ) * S1 R m k - ((k + 1 : ℕ) : ℝ) * S1 R m (k + 1)) ≤ 0.02 :=
      S1_sub_succ_mul_le hm hk
    have h3 : (k : ℝ) * S3 R m k ≤ ((k + 1 : ℕ) : ℝ) * S3 R m (k + 1) :=
      mul_le_mul (by exact_mod_cast Nat.le_succ k)
        (oddTail_mono_E (Nat.le_succ k)) (oddTail_nonneg 3 R m k) (by positivity)
    have h5 : (k.choose 2 : ℝ) * S5 R m k ≤ ((k + 1).choose 2 : ℝ) * S5 R m (k + 1) :=
      mul_le_mul (by exact_mod_cast Nat.choose_le_choose 2 (Nat.le_succ k))
        (oddTail_mono_E (Nat.le_succ k)) (oddTail_nonneg 4 R m k) (by positivity)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_neg : (m : ℝ) * (valNorm R m (k + 1) (k + 1) - valNorm R m k k) ≤ 0 := by
      dsimp [valNorm]
      have hdiff : (m : ℝ) * ((S0 R m (k + 1) - ((k + 1 : ℕ) : ℝ) * S1 R m (k + 1) -
            ((k + 1 : ℕ) : ℝ) * S3 R m (k + 1) - ((k + 1).choose 2 : ℝ) * S5 R m (k + 1)) -
          (S0 R m k - (k : ℝ) * S1 R m k - (k : ℝ) * S3 R m k - (k.choose 2 : ℝ) * S5 R m k)) =
          -(m : ℝ) * (S0 R m k - S0 R m (k + 1)) +
            (m : ℝ) * ((k : ℝ) * S1 R m k - ((k + 1 : ℕ) : ℝ) * S1 R m (k + 1)) -
            (m : ℝ) * (((k + 1 : ℕ) : ℝ) * S3 R m (k + 1) - (k : ℝ) * S3 R m k) -
            (m : ℝ) * (((k + 1).choose 2 : ℝ) * S5 R m (k + 1) - (k.choose 2 : ℝ) * S5 R m k) := by
        ring
      rw [hdiff]
      have h0' : 0.05 ≤ (m : ℝ) * (S0 R m k - S0 R m (k + 1)) := by rw [h0]; exact hb.1
      have hS3m : 0 ≤ (m : ℝ) * (((k + 1 : ℕ) : ℝ) * S3 R m (k + 1) - (k : ℝ) * S3 R m k) :=
        mul_nonneg hm_pos.le (sub_nonneg.mpr h3)
      have hS5m : 0 ≤ (m : ℝ) * (((k + 1).choose 2 : ℝ) * S5 R m (k + 1) -
          (k.choose 2 : ℝ) * S5 R m k) :=
        mul_nonneg hm_pos.le (sub_nonneg.mpr h5)
      linarith
    exact sub_nonpos.mp (le_of_mul_le_mul_left (by simpa using hm_neg) hm_pos)
  have hind : ∀ t, E + t ≤ 2 * m → valNorm R m (E + t) (E + t) ≤ valNorm R m E E := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih => exact (hstep (E + t) (by omega)).trans (ih (by omega))
  simpa [Nat.add_sub_cancel' hE] using hind (2 * m - E) (by omega)

private lemma oddTail_two_mul_le {a m : ℕ} (ha : a ≤ 4) (hm : 198 ≤ m) :
    let R := 2 * (m.log2 + 8)
    oddTail a R m (2 * m) ≤ (((m - a).factorial : ℝ) / (m.factorial : ℝ)) *
      ((∑ t ∈ Finset.range 10,
          if (t + a) % 2 = 1 then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) + 0.001) := by
  intro R
  have hlog : 7 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have h6R : 6 * R ≤ m := by dsimp [R]; linarith [log2_bound hm]
  have hsum : oddTail a R m (2 * m) = (((m - a).factorial : ℝ) / (m.factorial : ℝ)) *
      ∑ t ∈ Finset.range (R - a),
        (if (t + a) % 2 = 1 then altTerm (2 * m - a) (m - a) t else 0) := by
    rw [oddTail, Finset.mul_sum]
    have hrew : ∀ j ∈ Finset.range R,
        (if j % 2 = 1 ∧ a ≤ j then ((2 * m - a).choose (j - a) : ℝ) else 0) *
          ((m - j).factorial : ℝ) / (m.factorial : ℝ) =
        if a ≤ j then (((m - a).factorial : ℝ) / (m.factorial : ℝ)) *
          (if ((j - a) + a) % 2 = 1 then altTerm (2 * m - a) (m - a) (j - a) else 0) else 0 :=
      fun j hj ↦ by
      rw [Finset.mem_range] at hj
      by_cases haj : a ≤ j
      · by_cases hj1 : j % 2 = 1
        · simp only [haj, hj1, and_self, ite_true, show j - a + a = j by omega]
          exact choose_mul_fact_div haj (by omega : j ≤ m)
        · simp only [haj, hj1, false_and, ite_true, ite_false, show j - a + a = j by omega]
          ring
      · simp only [haj, and_false, ite_false]; ring
    rw [Finset.sum_congr rfl hrew]
    exact sum_range_ite_ge a R (by omega) (fun t ↦
      (((m - a).factorial : ℝ) / (m.factorial : ℝ)) *
        (if (t + a) % 2 = 1 then altTerm (2 * m - a) (m - a) t else 0))
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm : ∀ t ∈ Finset.range (R - a),
      (if (t + a) % 2 = 1 then altTerm (2 * m - a) (m - a) t else 0) ≤
        if (t + a) % 2 = 1 then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0 := fun t ht ↦ by
    rw [Finset.mem_range] at ht
    split_ifs
    · refine altTerm_le_pow_div_fact (by omega : t ≤ m - a) (by norm_num) fun i hi ↦ ?_
      have hi_lt : i < t := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega : a ≤ 2 * m), Nat.cast_sub (by omega : a ≤ m)]
      have hmi : 0 < (m : ℝ) - (a : ℝ) - (i : ℝ) := by
        have : (i : ℝ) + (a : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : i + a < m)
        linarith
      rw [div_le_iff₀ hmi]
      have haR : (a : ℝ) ≤ 4 := by exact_mod_cast ha
      have h6 : 6 * ((i : ℝ) + (a : ℝ)) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 * (i + a) ≤ m)
      push_cast; linarith
    · exact le_rfl
  have hsplit : ∑ t ∈ Finset.range (R - a),
        (if (t + a) % 2 = 1 then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) ≤
      (∑ t ∈ Finset.range 10,
        if (t + a) % 2 = 1 then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) +
      ∑ t ∈ Finset.range (R - a),
        (if 10 ≤ t then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) := by
    have hpt : ∀ t ∈ Finset.range (R - a),
        (if (t + a) % 2 = 1 then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) ≤
        (if t < 10 then
          if (t + a) % 2 = 1 then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0 else 0) +
        (if 10 ≤ t then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) := fun t _ ↦ by
      by_cases ht10 : t < 10
      · simp only [ht10, ite_true, show ¬ 10 ≤ t by omega, ite_false, add_zero]; exact le_rfl
      · simp only [ht10, ite_false, show 10 ≤ t by omega, ite_true, zero_add]
        split_ifs <;> first | exact le_rfl | positivity
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ le_rfl
    have h10 : 10 ≤ R - a := by omega
    rw [show R - a = 10 + (R - a - 10) by omega, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range (R - a - 10),
        (if 10 + x < 10 then if (10 + x + a) % 2 = 1 then (2.2 : ℝ) ^ (10 + x) /
          ((10 + x).factorial : ℝ) else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [htail, add_zero]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_range] at ht; simp [ht]
  exact (Finset.sum_le_sum hterm).trans (hsplit.trans (add_le_add le_rfl (two_two_tail_sum_le _)))

private lemma valNorm_two_mul_ge {m : ℕ} (hm : 198 ≤ m) :
    (1 - 2 / (m : ℝ)) * Real.exp (-2) ≤
      valNorm (2 * (m.log2 + 8)) m (2 * m) (2 * m) := by
  set R := 2 * (m.log2 + 8)
  have hlog : 7 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have h6R : 6 * R ≤ m := by dsimp [R]; linarith [log2_bound hm]
  have hmR : (198 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hS0_lb : (m : ℝ) * Real.exp (-2) + 0.1169 ≤ (m : ℝ) * S0 R m (2 * m) := by
    rw [S0]; exact altSum_two_mul_ge hm
  have hexp2_lt : Real.exp (-2) < 0.14 := by
    have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [show (-2 : ℝ) = -((2 : ℕ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul, ← one_div,
      div_lt_iff₀ (by positivity)]
    nlinarith only [hgt]
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by linarith
  have hS1_ub : (m : ℝ) * (((2 * m : ℕ) : ℝ) * S1 R m (2 * m)) ≤
      2 * Real.exp (-2) + 0.0098 := by
    rw [S1_eq_altSum (by omega) (by omega), fact_div_fact_sub (by omega : 2 ≤ m),
      Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    have hfac : (m : ℝ) * ((2 * (m : ℝ)) * (1 / ((m : ℝ) * ((m : ℝ) - 1)) *
        altSum (R - 2) (2 * m - 2) (m - 2))) =
        (2 * (m : ℝ) / ((m : ℝ) - 1)) * altSum (R - 2) (2 * m - 2) (m - 2) := by
      have hm10 : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
      field_simp
    have h197 : (2 : ℝ) / ((m : ℝ) - 1) ≤ 2 / 197 := by
      rw [div_le_div_iff₀ hm1_pos (by norm_num)]; linarith
    have h2mm1 : 2 * (m : ℝ) / ((m : ℝ) - 1) = 2 + 2 / ((m : ℝ) - 1) := by
      field_simp; ring
    have hsum_le : altSum (R - 2) (2 * m - 2) (m - 2) ≤
        Real.exp (-2) + 1 / (1000000 * (m : ℝ) ^ 2) + 0.8 / (m : ℝ) :=
      altSum_two_mul_sub_two_le hm
    have hmul_le : (2 * (m : ℝ) / ((m : ℝ) - 1)) * altSum (R - 2) (2 * m - 2) (m - 2) ≤
        (2 + 2 / ((m : ℝ) - 1)) *
          (Real.exp (-2) + 1 / (1000000 * (m : ℝ) ^ 2) + 0.8 / (m : ℝ)) := by
      rw [← h2mm1]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    rw [hfac]
    refine hmul_le.trans ?_
    have he1 : (2 / ((m : ℝ) - 1)) * Real.exp (-2) ≤ (2 / 197) * 0.14 := by
      exact mul_le_mul h197 hexp2_lt.le (Real.exp_pos _).le (by positivity)
    have he2 : (2 + 2 / ((m : ℝ) - 1)) * (1 / (1000000 * (m : ℝ) ^ 2)) ≤ 0.0001 := by
      have h2m1 : 2 + 2 / ((m : ℝ) - 1) ≤ 3 := by linarith
      have hdiv : 1 / (1000000 * (m : ℝ) ^ 2) ≤ 1 / 1000000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hmR]
      exact (mul_le_mul h2m1 hdiv (by positivity) (by positivity)).trans (by norm_num)
    have he3 : (2 + 2 / ((m : ℝ) - 1)) * (0.8 / (m : ℝ)) ≤ (2 + 2 / 197) * (0.8 / 198) := by
      have : 0.8 / (m : ℝ) ≤ 0.8 / 198 := by gcongr
      exact mul_le_mul (by linarith) this (by positivity) (by positivity)
    have hexp_eq : (2 + 2 / ((m : ℝ) - 1)) *
        (Real.exp (-2) + 1 / (1000000 * (m : ℝ) ^ 2) + 0.8 / (m : ℝ)) =
        2 * Real.exp (-2) + (2 / ((m : ℝ) - 1)) * Real.exp (-2) +
          (2 + 2 / ((m : ℝ) - 1)) * (1 / (1000000 * (m : ℝ) ^ 2)) +
          (2 + 2 / ((m : ℝ) - 1)) * (0.8 / (m : ℝ)) := by ring
    rw [hexp_eq]
    linarith only [he1, he2, he3]
  have hS3_ub : (m : ℝ) * (((2 * m : ℕ) : ℝ) * S3 R m (2 * m)) ≤ 0.047 := by
    have hod := oddTail_two_mul_le (a := 3) (by omega) hm
    have hcoeff : (∑ t ∈ Finset.range 10,
        if (t + 3) % 2 = 1 then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) + 0.001 ≤ 4.569 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    have hS3_le : S3 R m (2 * m) ≤ (((m - 3).factorial : ℝ) / (m.factorial : ℝ)) * 4.569 := by
      rw [S3]; exact hod.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))
    calc (m : ℝ) * (((2 * m : ℕ) : ℝ) * S3 R m (2 * m))
        ≤ (m : ℝ) * ((2 * (m : ℝ)) * ((((m - 3).factorial : ℝ) / (m.factorial : ℝ)) * 4.569)) := by
          push_cast; gcongr
      _ = 2 * 4.569 * (m : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
          rw [fact_div_fact_sub (by omega : 3 ≤ m), Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_one]
          simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat]
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          field_simp
      _ = 2 * 4.569 * ((m : ℝ) / ((m : ℝ) - 2)) / ((m : ℝ) - 1) := by field_simp
      _ ≤ 2 * 4.569 * (198 / 196) / ((m : ℝ) - 1) := by
          have : (m : ℝ) / ((m : ℝ) - 2) ≤ 198 / 196 := by
            rw [div_le_div_iff₀ hm2_pos (by norm_num)]; linarith
          gcongr
      _ ≤ 2 * 4.569 * (198 / 196) / 197 := by gcongr; linarith
      _ ≤ 0.047 := by norm_num
  have hS5_ub : (m : ℝ) * (((2 * m).choose 2 : ℝ) * S5 R m (2 * m)) ≤ 0.047 := by
    have hod := oddTail_two_mul_le (a := 4) (by omega) hm
    have hcoeff : (∑ t ∈ Finset.range 10,
        if (t + 4) % 2 = 1 then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) + 0.001 ≤ 4.458 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    have hS5_le : S5 R m (2 * m) ≤ (((m - 4).factorial : ℝ) / (m.factorial : ℝ)) * 4.458 := by
      rw [S5]; exact hod.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))
    have hch : ((2 * m).choose 2 : ℝ) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
      have h2m := Nat.choose_two_right (2 * m)
      have hmul : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
      have hdiv : 2 * (m * (2 * m - 1)) / 2 = m * (2 * m - 1) := by omega
      rw [h2m, hmul, hdiv, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    have hm21 : 0 ≤ 2 * (m : ℝ) - 1 := by linarith
    calc (m : ℝ) * (((2 * m).choose 2 : ℝ) * S5 R m (2 * m))
        ≤ (m : ℝ) * ((m : ℝ) * (2 * (m : ℝ) - 1) *
            ((((m - 4).factorial : ℝ) / (m.factorial : ℝ)) * 4.458)) := by
          rw [hch]; gcongr
      _ = 4.458 * ((m : ℝ) / ((m : ℝ) - 3)) * ((2 * (m : ℝ) - 1) / ((m : ℝ) - 2)) /
            ((m : ℝ) - 1) := by
          rw [fact_div_fact_sub (by omega : 4 ≤ m), Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_succ, Finset.prod_range_one]
          simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat]
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ 4.458 * (198 / 195) * ((2 * (m : ℝ) - 1) / ((m : ℝ) - 2)) / ((m : ℝ) - 1) := by
          have : (m : ℝ) / ((m : ℝ) - 3) ≤ 198 / 195 := by
            rw [div_le_div_iff₀ hm3_pos (by norm_num)]; linarith
          gcongr
      _ ≤ 4.458 * (198 / 195) * (395 / 196) / ((m : ℝ) - 1) := by
          have : (2 * (m : ℝ) - 1) / ((m : ℝ) - 2) ≤ 395 / 196 := by
            rw [div_le_div_iff₀ hm2_pos (by norm_num)]; linarith
          gcongr
      _ ≤ 4.458 * (198 / 195) * (395 / 196) / 197 := by gcongr; linarith
      _ ≤ 0.047 := by norm_num
  have hm_ge : (m : ℝ) * ((1 - 2 / (m : ℝ)) * Real.exp (-2)) ≤
      (m : ℝ) * valNorm R m (2 * m) (2 * m) := by
    have hLHS : (m : ℝ) * ((1 - 2 / (m : ℝ)) * Real.exp (-2)) =
        (m : ℝ) * Real.exp (-2) - 2 * Real.exp (-2) := by field_simp
    have hRHS : (m : ℝ) * valNorm R m (2 * m) (2 * m) =
        (m : ℝ) * S0 R m (2 * m) - (m : ℝ) * (((2 * m : ℕ) : ℝ) * S1 R m (2 * m)) -
          (m : ℝ) * (((2 * m : ℕ) : ℝ) * S3 R m (2 * m)) -
          (m : ℝ) * (((2 * m).choose 2 : ℝ) * S5 R m (2 * m)) := by
      dsimp [valNorm]; ring
    rw [hLHS, hRHS]; linarith
  exact le_of_mul_le_mul_left hm_ge hm_pos

private lemma avoid_permGraph_card_ge {m : ℕ} (hm : 198 ≤ m) {G : Finset (Fin m × Fin m)}
    (hrow : ∀ i : Fin m, #{e ∈ G | e.1 = i} ≤ 2)
    (hcol : ∀ j : Fin m, #{e ∈ G | e.2 = j} ≤ 2) :
    (1 - 2 / (m : ℝ)) * Real.exp (-2) * (m.factorial : ℝ) ≤
      (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℝ) := by
  have hE : #G ≤ 2 * m := card_graph_le_two_mul hrow
  obtain ⟨C, hCE, hbonf_all⟩ := exists_card_avoid_permGraph_bonf_ge hrow hcol
  have hbonf : valNorm (2 * (m.log2 + 8)) m #G C ≤
      (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℝ) /
        (m.factorial : ℝ) := by
    have hcast : ((∑ j ∈ Finset.range (2 * (m.log2 + 8)),
        ((-1 : ℤ) ^ j * (((#G).choose j : ℤ) -
          (C : ℤ) * (if 2 ≤ j then ((#G - 2).choose (j - 2) : ℤ) else 0)) -
          (if j % 2 = 1 then
            (#G : ℤ) * (if 3 ≤ j then ((#G - 3).choose (j - 3) : ℤ) else 0) +
            (C.choose 2 : ℤ) *
              (if 4 ≤ j then ((#G - 4).choose (j - 4) : ℤ) else 0)
          else 0)) * ((m - j).factorial : ℤ) : ℤ) : ℝ) / (m.factorial : ℝ) ≤
        (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℝ) /
          (m.factorial : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbonf_all (m.log2 + 8) (by omega))
        (by positivity)
    refine le_trans (le_of_eq ?_) hcast
    rw [valNorm, S0, altSum_def, S1, S3, S5, oddTail, oddTail, Int.cast_sum]
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    by_cases hj : j % 2 = 1 <;> by_cases h2 : 2 ≤ j <;> by_cases h3 : 3 ≤ j <;>
      by_cases h4 : 4 ≤ j <;> simp [altTerm_def, div_eq_mul_inv, hj, h2, h3, h4] <;> ring
  have hmono := valNorm_mono hm hE
  have hleC := valNorm_le_of_le hm hCE hE
  have h2m := valNorm_two_mul_ge hm
  have hmain : (1 - 2 / (m : ℝ)) * Real.exp (-2) ≤
      (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℝ) /
        (m.factorial : ℝ) :=
    h2m.trans (hmono.trans (hleC.trans hbonf))
  have hm_fac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hmain hm_fac_pos.le
  rwa [div_mul_cancel₀ _ hm_fac_pos.ne'] at hmul

end NormalizedBonferroni

/-- **Repaired Lemma** for `n ≥ 200`: for any partial permutations `σ, π`
on `Fin n` and any size-`2` partial permutation `{p, q}` disjoint from `σ` and `π`, the number of
permutations containing `p, q` and avoiding both `σ` and `π` is at least
`(n - 2)! / e^2 - 2 (n - 3)! / e^2`. -/
theorem doubleder {n : ℕ} (hn : 200 ≤ n) {σ π : Finset (Fin n × Fin n)}
    (hσ : IsPartialPerm n σ) (hπ : IsPartialPerm n π) {p q : Fin n × Fin n}
    (hpq : IsPartialPerm n {p, q}) (hpq_card : #{p, q} = 2)
    (hpσ : p ∉ σ) (hqσ : q ∉ σ) (hpπ : p ∉ π) (hqπ : q ∉ π) :
    ((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 ≤
      (#(permAvoidTwo n σ π p q) : ℝ) := by
  obtain ⟨G, hrow, hcol, hcard⟩ :=
    exists_reduced_avoid_graph hσ hπ hpq hpq_card hpσ hqσ hpπ hqπ
  have hmain := avoid_permGraph_card_ge (m := n - 2) (by omega) hrow hcol
  have hm1 : ((n - 2).factorial : ℝ) = ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) := by
    have h := Nat.mul_factorial_pred (by omega : n - 2 ≠ 0)
    rw [show n - 2 - 1 = n - 3 by omega] at h; exact_mod_cast h.symm
  have hexp2 : Real.exp (-2) = ((Real.exp 1) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul]
  have hLHS : ((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
      2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 =
      (1 - 2 / ((n - 2 : ℕ) : ℝ)) * Real.exp (-2) * ((n - 2).factorial : ℝ) := by
    have hm0 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by rw [Nat.cast_ne_zero]; omega
    rw [hm1, hexp2]; field_simp
  rw [← hcard, ← hLHS] at hmain
  exact hmain

end Papers.arxiv_2602_11796
