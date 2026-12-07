module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Penafiel, Kádmo Laxa,
   "Metastability and phase transition in a social network model with multiple opinions",
   arXiv:2607.19651v1, https://arxiv.org/abs/2607.19651v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19651.GreedyDynamics
public import Papers.arxiv_2607_19651.KacBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Existence, Unique Stationary Measure, and Embedded Concentration (`Theorem 1`, `theo2prop1`)

This module formalizes Section 5.1 and the embedded-chain concentration results of
Section 5.2 in Penafiel and Laxa (`arXiv:2607.19651`) for the unbiased social
network process `(U_t^{\beta,u})_{t \ge 0}`:
- `foldl_piOp_mem_unbiasedStateSpace_of_surj`: entering `\mathcal{S}` from any `M_{N,M}(ℝ)` once
  all actors have expressed at least one opinion (Section 2).
- `theorem_1_nonexplosive` and `theorem_1` (Theorem 1): almost-sure
  non-explosivity, 2N-step Doeblin minorization on `unbiasedBoundedBox`, and existence/uniqueness
  of `unbiasedEmbeddedInvariant` (`\tilde{\mu}^\beta`) and `unbiasedInvariantMeasure` (`\mu^\beta`).
- `hatLadder_pos_closed`, `hatLadder_pos_stepProb_ge`, and `remark_hatladder`
  (Remark 5): invariance of `\hat{\mathcal{L}}` under positive-entry jumps
  and the exact `\eta` lower bound.
- `theo2prop1` (Proposition 9) and `theo2coro1` (Corollary 10):
  exponential bounds on `\tilde{\mu}^\beta(u)` for `u ∉ \hat{\mathcal{L}}` and
  `\tilde{\mu}^\beta(0)`.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem m_sub_one_pos_ue {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

private theorem one_div_sub_pos_ue {M : ℕ} (hM : 2 ≤ M) : 0 < 1 / ((M : ℝ) - 1) :=
  div_pos zero_lt_one (m_sub_one_pos_ue hM)

/-! ### Entering `\mathcal{S}` and Theorem 1 -/

/-- Starting from any matrix `u : Matrix (Fin N) (Fin M) ℝ`, after a finite list of `piOp`
updates in which every actor expresses at least one opinion, the resulting matrix belongs to
`unbiasedStateSpace N M` (and hence stays in `\mathcal{S}` forever by
`piOp_mem_unbiasedStateSpace`). -/
theorem foldl_piOp_mem_unbiasedStateSpace_of_surj {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (u : Matrix (Fin N) (Fin M) ℝ) (L : List (Fin N × Fin M))
    (hsurj : ∀ a : Fin N, ∃ p : Fin M, (a, p) ∈ L) :
    L.foldl (fun s i ↦ piOp i.1 i.2 s) u ∈ unbiasedStateSpace N M := by
  have hMne : (M : ℝ) - 1 ≠ 0 := (m_sub_one_pos_ue hM).ne'
  let GoodRow : Matrix (Fin N) (Fin M) ℝ → Fin N → Prop := fun m b ↦
    (∀ o : Fin M, ∃ z₁ z₂ : ℤ, m b o = (z₁ : ℝ) + (1 / ((M : ℝ) - 1)) * (z₂ : ℝ)) ∧
      ∑ o : Fin M, m b o = 0
  have hstep_good : ∀ (m : Matrix (Fin N) (Fin M) ℝ) (a : Fin N) (o : Fin M) (b : Fin N),
      (b = a ∨ GoodRow m b) → GoodRow (piOp a o m) b := by
    intro m a o b hb
    rcases hb with rfl | ⟨hlattice, hsum⟩
    · exact ⟨fun p ↦ ⟨0, 0, by simp [piOp_apply]⟩, by simp [piOp_apply]⟩
    · by_cases hba : b = a
      · subst hba; exact ⟨fun p ↦ ⟨0, 0, by simp [piOp_apply]⟩, by simp [piOp_apply]⟩
      · refine ⟨fun p ↦ ?_, ?_⟩
        · obtain ⟨z₁, z₂, hz⟩ := hlattice p
          simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
          split_ifs
          · exact ⟨z₁ + 1, z₂, by rw [hz]; push_cast; ring⟩
          · exact ⟨z₁, z₂ - 1, by rw [hz]; push_cast; ring⟩
        · have hrow : (∑ p : Fin M, piOp a o m b p) = (∑ p : Fin M, m b p) +
              ∑ p : Fin M, (if p = o then (1 : ℝ) else -(1 / ((M : ℝ) - 1))) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
            split_ifs <;> ring
          have hdelta : (∑ p : Fin M, (if p = o then (1 : ℝ) else -(1 / ((M : ℝ) - 1)))) = 0 := by
            have hconst : (∑ _ ∈ Finset.univ.erase o, (-(1 / ((M : ℝ) - 1)))) = -1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one,
                mul_neg, mul_one_div, div_self hMne]
            rw [← Finset.add_sum_erase Finset.univ _ (mem_univ o)]
            simp only [ite_true]
            rw [Finset.sum_congr rfl fun p hp ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hp), hconst]; ring
          rw [hrow, hsum, hdelta, zero_add]
  have hind : ∀ (xs : List (Fin N × Fin M)) (m : Matrix (Fin N) (Fin M) ℝ), xs ≠ [] →
      (∀ b : Fin N, GoodRow m b → GoodRow (xs.foldl (fun s i ↦ piOp i.1 i.2 s) m) b) ∧
      (∀ i ∈ xs, GoodRow (xs.foldl (fun s i ↦ piOp i.1 i.2 s) m) i.1) ∧
      (∃ a₀ : Fin N, ∀ p : Fin M, (xs.foldl (fun s i ↦ piOp i.1 i.2 s) m) a₀ p = 0) := by
    intro xs; induction xs with
    | nil => intro _ hne; exact absurd rfl hne
    | cons i₀ xs ih =>
      intro m _
      rcases xs with _ | ⟨i₁, xs'⟩
      · refine ⟨fun b hb ↦ hstep_good m i₀.1 i₀.2 b (Or.inr hb), fun j hj ↦ ?_,
          ⟨i₀.1, fun p ↦ by simp [piOp_apply]⟩⟩
        rw [List.mem_singleton.mp hj]; exact hstep_good m i₀.1 i₀.2 i₀.1 (Or.inl rfl)
      · obtain ⟨ih_keep, ih_mem, ih_zero⟩ := ih (piOp i₀.1 i₀.2 m) (List.cons_ne_nil _ _)
        refine ⟨fun b hb ↦ ih_keep b (hstep_good m i₀.1 i₀.2 b (Or.inr hb)), fun j hj ↦ ?_,
          ih_zero⟩
        rcases List.mem_cons.mp hj with rfl | hj_tl
        · exact ih_keep j.1 (hstep_good m j.1 j.2 j.1 (Or.inl rfl))
        · exact ih_mem j hj_tl
  have hL_ne : L ≠ [] := by obtain ⟨p, hp⟩ := hsurj 0; exact List.ne_nil_of_mem hp
  obtain ⟨_, hmem_L, a₀, ha₀⟩ := hind L u hL_ne
  refine mem_unbiasedStateSpace_iff.mpr ⟨fun b o ↦ ?_, (minRowNorm_eq_zero_iff _).mpr ⟨a₀, ha₀⟩,
    fun b ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hsurj b; exact (hmem_L (b, p) hp).1 o
  · obtain ⟨p, hp⟩ := hsurj b; exact (hmem_L (b, p) hp).2

/-- Part 1 of Theorem 1: for `3 ≤ N`, `2 ≤ M`, and `β ≥ 0`, the unbiased Markov
jump process is almost surely non-explosive from every starting state `u ∈ \mathcal{S}`. -/
theorem theorem_1_nonexplosive {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) (u : UnbiasedState N M) :
    ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
      (unbiasedProcess N M hM β).explosionTime u ω = ⊤ := by
  let P := unbiasedProcess N M hM β
  refine MarkJumpProcess.ae_explosionTime_eq_top_of_block_rate_le P (K := N) (by omega)
    (Real.exp_pos (β * (N : ℝ))) u fun ω _ k ↦ ?_
  obtain ⟨n, hnN, hnorm⟩ := prop1 hM β (P.stateAtStep u ω (k * N)) (shiftJumpClock (k * N) ω)
  refine ⟨k * N + n, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
    rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left hnN _⟩, ?_⟩
  rw [show k * N + n = n + k * N by ring, ← P.stateAtStep_shiftJumpClock u (k * N) ω n,
    ← P.markAtStep_shiftJumpClock u (k * N) ω n]
  simp only [P, unbiasedProcess_rate]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (((le_abs_self _).trans (abs_le_rowNorm _ _ _)).trans hnorm.le) hβ)

/-- Uniform positive total-rate lower bound `(M : ℝ) ≤ totalRate u` on `UnbiasedState N M`. -/
theorem unbiased_totalRate_ge {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : UnbiasedState N M) : (M : ℝ) ≤ (unbiasedProcess N M hM β).totalRate u := by
  obtain ⟨a₀, ha₀⟩ := (minRowNorm_eq_zero_iff u.val).mp (mem_unbiasedStateSpace_iff.mp u.mem).2.1
  rw [unbiasedProcess_totalRate, Finset.sum_comm,
    ← show ∑ o : Fin M, Real.exp (β * u.val a₀ o) = (M : ℝ) by simp [ha₀]]
  exact Finset.single_le_sum (f := fun a ↦ ∑ o : Fin M, Real.exp (β * u.val a o))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (mem_univ a₀)

/-- Every non-zero unbiased state has total exit rate at least `exp(β / (M - 1))`. -/
theorem unbiased_totalRate_ne_zero_ge {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {u : UnbiasedState N M} (hu : u ≠ unbiasedZero N M) :
    Real.exp (β / ((M : ℝ) - 1)) ≤ (unbiasedProcess N M hM β).totalRate u := by
  have hex : ∃ (a : Fin N) (o : Fin M), 0 < u.val a o := by
    by_contra hnone; push Not at hnone; apply hu; ext a o
    rw [val_unbiasedZero, Matrix.zero_apply]
    exact (Finset.sum_eq_zero_iff_of_nonpos fun p _ ↦ hnone a p).mp
      ((mem_unbiasedStateSpace_iff.mp u.mem).2.2 a) o (mem_univ o)
  obtain ⟨a, o, hao⟩ := hex; obtain ⟨z, hz⟩ := unbiasedStateSpace_entry_eq_div hM u.mem a o
  have hMpos := m_sub_one_pos_ue hM
  have hz_pos : 0 < z := by exact_mod_cast (div_pos_iff_of_pos_right hMpos).mp (hz ▸ hao)
  have hval_ge : 1 / ((M : ℝ) - 1) ≤ u.val a o := by
    rw [hz]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt hz_pos) hMpos.le
  rw [unbiasedProcess_totalRate]
  refine le_trans (Real.exp_le_exp.mpr (by
    have hmul := mul_le_mul_of_nonneg_left hval_ge hβ
    linarith [show β / ((M : ℝ) - 1) = β * (1 / ((M : ℝ) - 1)) by ring]))
    ((Finset.single_le_sum (f := fun b ↦ Real.exp (β * u.val b o))
      (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ a)).trans
      (Finset.single_le_sum (f := fun p ↦ ∑ b : Fin N, Real.exp (β * u.val b p))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (mem_univ o)))

/-- Finite box `{v ∈ \mathcal{S} | -M*N < v(a, o) < N}` used in the 2N-step Doeblin bound. -/
def unbiasedBoundedBox (N M : ℕ) [NeZero N] [NeZero M] : Set (UnbiasedState N M) :=
  {v | ∀ (a : Fin N) (o : Fin M), -((M * N : ℕ) : ℝ) < v.val a o ∧ v.val a o < (N : ℝ)}

theorem unbiasedBoundedBox_def (N M : ℕ) [NeZero N] [NeZero M] :
    unbiasedBoundedBox N M =
      {v | ∀ (a : Fin N) (o : Fin M), -((M * N : ℕ) : ℝ) < v.val a o ∧ v.val a o < (N : ℝ)} := by
  unfold unbiasedBoundedBox; rfl

@[simp, grind =]
theorem mem_unbiasedBoundedBox_iff {N M : ℕ} [NeZero N] [NeZero M] {v : UnbiasedState N M} :
    v ∈ unbiasedBoundedBox N M ↔
      ∀ (a : Fin N) (o : Fin M), -((M * N : ℕ) : ℝ) < v.val a o ∧ v.val a o < (N : ℝ) := by
  unfold unbiasedBoundedBox; rfl

theorem unbiasedZero_mem_unbiasedBoundedBox (N M : ℕ) [NeZero N] [NeZero M] :
    unbiasedZero N M ∈ unbiasedBoundedBox N M :=
  mem_unbiasedBoundedBox_iff.mpr fun _ _ ↦ by
    rw [val_unbiasedZero, Matrix.zero_apply]
    exact ⟨neg_lt_zero.mpr (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos M) (NeZero.pos N))),
      Nat.cast_pos.mpr (NeZero.pos N)⟩

theorem unbiasedBoundedBox_finite {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) :
    (unbiasedBoundedBox N M).Finite := by
  classical
  have hMpos := m_sub_one_pos_ue hM
  let lo : ℤ := -((M * N : ℕ) : ℤ) * ((M : ℤ) - 1); let hi : ℤ := (N : ℤ) * ((M : ℤ) - 1)
  let enc : unbiasedBoundedBox N M → (Fin N × Fin M → Finset.Ioo lo hi) := fun v p ↦
    let h := unbiasedStateSpace_entry_eq_div hM v.1.mem p.1 p.2
    let z := Classical.choose h; have hz := Classical.choose_spec h
    have hbd := (mem_unbiasedBoundedBox_iff.mp v.2) p.1 p.2
    ⟨z, Finset.mem_Ioo.mpr
      ⟨by exact_mod_cast show (lo : ℝ) < (z : ℝ) by
            dsimp [lo]; push_cast; have h1 := mul_lt_mul_of_pos_right hbd.1 hMpos
            rw [Nat.cast_mul] at h1; rwa [hz, div_mul_cancel₀ _ hMpos.ne'] at h1,
       by exact_mod_cast show (z : ℝ) < (hi : ℝ) by
            dsimp [hi]; push_cast; have h1 := mul_lt_mul_of_pos_right hbd.2 hMpos
            rwa [hz, div_mul_cancel₀ _ hMpos.ne'] at h1⟩⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective enc fun v₁ v₂ heq ↦ ?_); ext a p
  have h1 := Classical.choose_spec (unbiasedStateSpace_entry_eq_div hM v₁.1.mem a p)
  have h2 := Classical.choose_spec (unbiasedStateSpace_entry_eq_div hM v₂.1.mem a p)
  have hz := congrArg (fun f ↦ (f (a, p)).1) heq; dsimp [enc] at hz; rw [h1, h2, hz]

private theorem unbiased_foldl_canonLadder {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (f : Fin N ≃ Fin N) (l₀ : UnbiasedState N M)
    (hl0 : ∀ a : Fin N, l₀.val a 0 = (f a : ℝ))
    (hl_other : ∀ a : Fin N, ∀ p : Fin M, p ≠ 0 → l₀.val a p = -l₀.val a 0 / ((M : ℝ) - 1))
    (v : UnbiasedState N M) :
    let L : List (Fin N × Fin M) :=
      List.ofFn fun k : Fin N ↦ (f.symm ⟨N - 1 - k.1, by omega⟩, (0 : Fin M))
    (L.foldl (fun s i ↦ (unbiasedProcess N M hM β).step i s) v) = l₀ := by
  intro L; have hMne := (m_sub_one_pos_ue hM).ne'
  have hval : ∀ (t : ℕ) (ht : t ≤ N), ∀ (k : ℕ) (hk : k < t) (p : Fin M),
      ((L.take t).foldl (fun s i ↦ (unbiasedProcess N M hM β).step i s) v).val
          (f.symm ⟨N - 1 - k, by omega⟩) p =
        if p = 0 then ((t - 1 - k : ℕ) : ℝ) else -((t - 1 - k : ℕ) : ℝ) / ((M : ℝ) - 1) := by
    intro t; induction t with
    | zero => intro _ k hk; omega
    | succ t ih =>
      intro ht k hk p; have ht_len : t < L.length := by simp [L]; omega
      rw [List.take_succ_eq_append_getElem ht_len, List.foldl_append, List.foldl_cons,
        List.foldl_nil, unbiasedProcess_step, val_unbiasedStep,
        show L[t] = (f.symm ⟨N - 1 - t, by omega⟩, (0 : Fin M)) by simp [L], piOp_apply]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkt | rfl
      · have hne : f.symm ⟨N - 1 - k, by omega⟩ ≠ f.symm ⟨N - 1 - t, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val (f.symm.injective h); dsimp at hv; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ih (Nat.le_of_lt ht) k hkt p]
        have hsub : t + 1 - 1 - k = (t - 1 - k) + 1 := by omega
        by_cases hp : p = 0
        · simp only [hp, ite_true, hsub]; push_cast; rfl
        · simp only [hp, ite_false, hsub]; push_cast; field_simp [hMne]; ring
      · simp
  ext a p; have hsub : N - 1 - (N - 1 - (f a).1) = (f a).1 := by have := (f a).2; omega
  have ha_eq : f.symm ⟨N - 1 - (N - 1 - (f a).1), by omega⟩ = a := by
    rw [show (⟨N - 1 - (N - 1 - (f a).1), by omega⟩ : Fin N) = f a from Fin.ext hsub,
      f.symm_apply_apply]
  have h0 := hval N le_rfl (N - 1 - (f a).1) (by have := (f a).2; omega) p
  rw [List.take_of_length_le (by simp [L]), ha_eq, hsub] at h0; rw [h0]
  by_cases hp : p = 0 <;> simp [hp, hl_other a p, hl0 a]

theorem unbiased_embedded_minorization {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) : ∃ ε : ℝ, 0 < ε ∧ ∀ u : UnbiasedState N M, ENNReal.ofReal ε ≤
      ((unbiasedProcess N M hM β).embeddedKernel ^ (2 * N)) u {canonLadder hM 0} := by
  classical
  let P := unbiasedProcess N M hM β; let l₀ := canonLadder (N := N) hM 0
  rcases mem_ladderSet_iff.mp (mem_unbiasedSet_iff.mp (canonLadder_mem_ladderSet (N := N) hM 0))
    with ⟨_, ⟨f, hf⟩, hother⟩
  let Bfin : Finset (UnbiasedState N M) := (unbiasedBoundedBox_finite (N := N) hM).toFinset
  have hBne : Bfin.Nonempty := ⟨unbiasedZero N M,
    (unbiasedBoundedBox_finite hM).mem_toFinset.mpr (unbiasedZero_mem_unbiasedBoundedBox N M)⟩
  let L : List (Fin N × Fin M) :=
    List.ofFn fun k : Fin N ↦ (f.symm ⟨N - 1 - k.1, by omega⟩, (0 : Fin M))
  have hstep_pos (v : UnbiasedState N M) : 0 < (P.embeddedKernel ^ N) v {l₀} := by
    rw [P.embeddedKernel_pow_apply v N {l₀}]
    refine lt_of_lt_of_le (markPath_pos_prob P v L) (measure_mono fun ω hω ↦ ?_)
    have hst := stateAtStep_of_markPath P v L hω; rw [show L.length = N by simp [L]] at hst
    exact Set.mem_singleton_iff.mpr (hst.trans (unbiased_foldl_canonLadder hM β f l₀ hf hother v))
  let ε_enn : ℝ≥0∞ := Bfin.inf' hBne fun v ↦ (P.embeddedKernel ^ N) v {l₀}
  have hε_pos_enn : 0 < ε_enn := (Finset.lt_inf'_iff hBne).mpr fun v _ ↦ hstep_pos v
  have hε_lt_top : ε_enn < ⊤ :=
    let ⟨_, hv₀⟩ := hBne
    (Finset.inf'_le (f := fun v ↦ (P.embeddedKernel ^ N) v {l₀}) hv₀).trans_lt (measure_lt_top _ _)
  refine ⟨zetaBeta N M β ^ N * ε_enn.toReal,
    mul_pos (pow_pos (zetaBeta_pos N M β) N) (ENNReal.toReal_pos hε_pos_enn.ne' hε_lt_top.ne),
    fun u ↦ ?_⟩
  have hfirst : ENNReal.ofReal (zetaBeta N M β ^ N) ≤
      (P.embeddedKernel ^ N) u (unbiasedBoundedBox N M) := by
    rw [P.embeddedKernel_pow_apply u N (unbiasedBoundedBox N M)]
    exact (prop4 hM hβ u N).trans (measure_mono fun ω hω a o ↦ prop2 hM β u (fun j hj ↦
      (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) j)) (Finset.mem_range.mpr hj)) a o)
  rw [show 2 * N = N + N by omega,
    Kernel.pow_add_apply_eq_lintegral P.embeddedKernel N N u (measurableSet_singleton l₀)]
  calc ENNReal.ofReal (zetaBeta N M β ^ N * ε_enn.toReal)
      = ENNReal.ofReal (zetaBeta N M β ^ N) * ε_enn := by
        rw [ENNReal.ofReal_mul (pow_nonneg (zetaBeta_pos N M β).le N),
          ENNReal.ofReal_toReal hε_lt_top.ne]
    _ ≤ (P.embeddedKernel ^ N) u (unbiasedBoundedBox N M) * ε_enn := by gcongr
    _ = ∫⁻ _ in unbiasedBoundedBox N M, ε_enn ∂((P.embeddedKernel ^ N) u) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ v in unbiasedBoundedBox N M, (P.embeddedKernel ^ N) v {l₀}
        ∂((P.embeddedKernel ^ N) u) :=
        setLIntegral_mono' (DiscreteMeasurableSpace.forall_measurableSet _) fun v hv ↦
          Finset.inf'_le (f := fun v ↦ (P.embeddedKernel ^ N) v {l₀})
            ((unbiasedBoundedBox_finite hM).mem_toFinset.mpr hv)
    _ ≤ ∫⁻ v, (P.embeddedKernel ^ N) v {l₀} ∂((P.embeddedKernel ^ N) u) :=
        setLIntegral_le_lintegral _ _

/-- Existence and uniqueness of the invariant probability measure for the embedded skeleton
chain `\tilde{U}_n^{\beta, u}`. -/
theorem unbiased_embedded_existsUnique {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) : ∃! μ : Measure (UnbiasedState N M),
      IsProbabilityMeasure μ ∧ (unbiasedProcess N M hM β).embeddedKernel.Invariant μ :=
  let ⟨_, hε, hmin⟩ := unbiased_embedded_minorization (N := N) (M := M) hM hβ
  Kernel.existsUnique_invariant_of_pow_singleton_ge (by omega : 1 ≤ 2 * N) hε hmin

/-- Unique embedded invariant probability measure `\tilde{\mu}^\beta`. -/
noncomputable def unbiasedEmbeddedInvariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) : Measure (UnbiasedState N M) :=
  Classical.choose (unbiased_embedded_existsUnique hN hM hβ).exists

instance isProbabilityMeasure_unbiasedEmbeddedInvariant {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (unbiasedEmbeddedInvariant hN hM hβ) :=
  (Classical.choose_spec (unbiased_embedded_existsUnique hN hM hβ).exists).1

theorem unbiasedEmbeddedInvariant_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    (unbiasedProcess N M hM β).embeddedKernel.Invariant (unbiasedEmbeddedInvariant hN hM hβ) :=
  (Classical.choose_spec (unbiased_embedded_existsUnique hN hM hβ).exists).2

theorem eq_unbiasedEmbeddedInvariant_of_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (UnbiasedState N M)} [IsProbabilityMeasure μ]
    (hμ : (unbiasedProcess N M hM β).embeddedKernel.Invariant μ) :
    μ = unbiasedEmbeddedInvariant hN hM hβ :=
  (unbiased_embedded_existsUnique hN hM hβ).unique ⟨inferInstance, hμ⟩
    ⟨isProbabilityMeasure_unbiasedEmbeddedInvariant hN hM hβ,
      unbiasedEmbeddedInvariant_invariant hN hM hβ⟩

/-- Unique continuous-time invariant probability measure `\mu^\beta`. -/
noncomputable def unbiasedInvariantMeasure {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) : Measure (UnbiasedState N M) :=
  (unbiasedProcess N M hM β).stationaryMeasureOfEmbedded (unbiasedEmbeddedInvariant hN hM hβ)

theorem unbiasedInvariantMeasure_def {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    unbiasedInvariantMeasure hN hM hβ =
      (unbiasedProcess N M hM β).stationaryMeasureOfEmbedded
        (unbiasedEmbeddedInvariant hN hM hβ) := by
  unfold unbiasedInvariantMeasure; rfl

instance isProbabilityMeasure_unbiasedInvariantMeasure {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (unbiasedInvariantMeasure hN hM hβ) :=
  (unbiasedProcess N M hM β).isProbabilityMeasure_stationaryMeasureOfEmbedded
    (Nat.cast_pos.mpr (NeZero.pos M)) (unbiased_totalRate_ge hM β)

theorem unbiasedInvariantMeasure_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    ((unbiasedProcess N M hM β).transitionKernel t).Invariant
      (unbiasedInvariantMeasure hN hM hβ) :=
  (unbiasedProcess N M hM β).stationaryMeasureOfEmbedded_invariant
    (unbiasedEmbeddedInvariant_invariant hN hM hβ)
    (Nat.cast_pos.mpr (NeZero.pos M)) (unbiased_totalRate_ge hM β)
    (theorem_1_nonexplosive hN hM hβ) ht

/-- Theorem 1: for `3 ≤ N`, `2 ≤ M`, and `β ≥ 0`, the unbiased process is almost
surely non-explosive and admits a unique invariant probability measure `\mu^\beta`. -/
theorem theorem_1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ u : UnbiasedState N M, ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
        (unbiasedProcess N M hM β).explosionTime u ω = ⊤) ∧
      (∃! π : Measure (UnbiasedState N M), IsProbabilityMeasure π ∧
        ∀ t : ℝ, 0 ≤ t → ((unbiasedProcess N M hM β).transitionKernel t).Invariant π) := by
  obtain ⟨ε, hε, hmin⟩ := unbiased_embedded_minorization (N := N) (M := M) hM hβ
  exact ⟨theorem_1_nonexplosive hN hM hβ,
    (unbiasedProcess N M hM β).existsUnique_invariant_of_embedded_pow_singleton_ge
      (by omega : 1 ≤ 2 * N) hε hmin (Nat.cast_pos.mpr (NeZero.pos M))
      (unbiased_totalRate_ge hM β) (theorem_1_nonexplosive hN hM hβ)⟩

theorem eq_unbiasedInvariantMeasure_of_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) {π : Measure (UnbiasedState N M)} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → ((unbiasedProcess N M hM β).transitionKernel t).Invariant π) :
    π = unbiasedInvariantMeasure hN hM hβ :=
  (theorem_1 hN hM hβ).2.unique ⟨inferInstance, hπ⟩
    ⟨isProbabilityMeasure_unbiasedInvariantMeasure hN hM hβ,
      fun _ ht ↦ unbiasedInvariantMeasure_invariant hN hM hβ ht⟩

/-! ### Steep ladder stability (`rem:hatladder`), `theo2prop1`, and `theo2coro1` -/

/-- A positive-entry jump from `\hat{\mathcal{L}}^o` preserves `\hat{\mathcal{L}}^o`. -/
theorem hatLadder_pos_closed_mem {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {u : Matrix (Fin N) (Fin M) ℝ} {o p : Fin M} {a : Fin N}
    (hu : u ∈ hatLadderSet N M o) (hpos : 0 < u a p) :
    p = o ∧ piOp a p u ∈ hatLadderSet N M o := by
  rcases mem_hatLadderSet_iff.mp hu with ⟨huS, hk, hinj, _, hother⟩
  have hMpos := m_sub_one_pos_ue hM
  have hpo : p = o := by
    by_contra hne; obtain ⟨k, hka⟩ := hk a; rw [hother a p hne, hka] at hpos
    linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hMpos.le]
  refine ⟨hpo, ?_⟩; subst hpo
  refine mem_hatLadderSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM huS a p, fun b ↦ ?_, ?_,
    ⟨a, by simp [piOp_apply]⟩, fun b q hqp ↦ ?_⟩
  · by_cases hba : b = a
    · exact ⟨0, by simp [piOp_apply, hba]⟩
    · obtain ⟨k, hkb⟩ := hk b; exact ⟨k + 1, by simp [piOp_apply, hba, hkb]⟩
  · intro b₁ b₂ heq; dsimp only at heq; simp only [piOp_apply, ite_true] at heq
    split_ifs at heq with h1 h2
    · exact h1.trans h2.symm
    · obtain ⟨k₂, hk₂⟩ := hk b₂; rw [hk₂] at heq; linarith [(Nat.cast_nonneg k₂ : (0 : ℝ) ≤ k₂)]
    · obtain ⟨k₁, hk₁⟩ := hk b₁; rw [hk₁] at heq; linarith [(Nat.cast_nonneg k₁ : (0 : ℝ) ≤ k₁)]
    · exact hinj (add_right_cancel heq)
  · by_cases hba : b = a
    · simp [piOp_apply, hba]
    · simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba, ite_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
      rw [hother b q hqp]; field_simp [hMpos.ne']; ring

/-- Positive-entry jumps leave `\hat{\mathcal{L}}` invariant. -/
theorem hatLadder_pos_closed {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {u : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} {a : Fin N}
    (hu : u ∈ totalHatLadderSet N M) (hpos : 0 < u a o) :
    piOp a o u ∈ totalHatLadderSet N M :=
  let ⟨o', ho'⟩ := mem_totalHatLadderSet_iff.mp hu
  mem_totalHatLadderSet_iff.mpr ⟨o', (hatLadder_pos_closed_mem hM ho' hpos).2⟩

/-- Exact lower bound `\eta = (\sum_{j=1}^{N-1} e^{\beta j}) / (\sum_{j=0}^{N-1} e^{\beta j} + MN)`
from Remark 5. -/
noncomputable def hatLadderEta (N M : ℕ) (β : ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 N, Real.exp (β * (j : ℝ))) /
    ((∑ j ∈ Finset.range N, Real.exp (β * (j : ℝ))) + (M : ℝ) * (N : ℝ))

theorem hatLadderEta_def (N M : ℕ) (β : ℝ) :
    hatLadderEta N M β =
      (∑ j ∈ Finset.Ico 1 N, Real.exp (β * (j : ℝ))) /
        ((∑ j ∈ Finset.range N, Real.exp (β * (j : ℝ))) + (M : ℝ) * (N : ℝ)) := by
  unfold hatLadderEta; rfl

private lemma unbiased_stepPosProb_eq_of_rowSpec {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (o : Fin M) (σ : Fin N ≃ Fin N) (k : Fin N → ℕ)
    (hk0 : k 0 = 0) (hk_pos : ∀ j : Fin N, j ≠ 0 → 1 ≤ k j)
    (hk_o : ∀ j : Fin N, u.val (σ j) o = (k j : ℝ))
    (hother : ∀ (a : Fin N) (p : Fin M), p ≠ o → u.val a p = -u.val a o / ((M : ℝ) - 1)) :
    jumpClockStepMeasure (Fin N × Fin M)
        {w | 0 < u.val ((unbiasedProcess N M hM β).stepMark u w).1
          ((unbiasedProcess N M hM β).stepMark u w).2} =
      ENNReal.ofReal
        ((∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ))) /
          ((∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ))) +
            ((M : ℝ) + ((M : ℝ) - 1) * ∑ j ∈ Finset.univ.erase (0 : Fin N),
              Real.exp (-β * (k j : ℝ) / ((M : ℝ) - 1))))) := by
  classical
  let P := unbiasedProcess N M hM β
  let Y : Finset (Fin N × Fin M) := Finset.univ.filter fun i ↦ 0 < u.val i.1 i.2
  have hset : {w : Fin N × Fin M → ℝ | 0 < u.val (P.stepMark u w).1 (P.stepMark u w).2} =
      ⋃ i ∈ Y, {w | P.stepMark u w = i} := by ext w; simp [Y]
  have hdisj : (Y : Set (Fin N × Fin M)).PairwiseDisjoint (fun i ↦ {w | P.stepMark u w = i}) :=
    fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun w h1 h2 ↦
      hij ((Set.mem_ofPred_eq.mp h1).symm.trans (Set.mem_ofPred_eq.mp h2))
  have hmeas : jumpClockStepMeasure (Fin N × Fin M)
        {w | 0 < u.val (P.stepMark u w).1 (P.stepMark u w).2} =
      ENNReal.ofReal ((∑ i ∈ Y, P.rate u i) / (∑ i ∈ Y, P.rate u i + ∑ i ∈ Yᶜ, P.rate u i)) := by
    rw [hset, measure_biUnion_finset hdisj fun i _ ↦ P.measurableSet_stepMark_eq u i]
    simp_rw [P.jumpClockStepMeasure_stepMark_eq u]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        div_nonneg (P.rate_pos u i).le (P.totalRate_pos u).le,
      ← Finset.sum_div, P.totalRate_apply, Finset.sum_add_sum_compl Y (P.rate u)]
  have hMsub := m_sub_one_pos_ue hM
  have hpos_iff (j : Fin N) (p : Fin M) : 0 < u.val (σ j) p ↔ p = o ∧ j ≠ 0 := by
    by_cases hpo : p = o
    · subst hpo; rw [hk_o j]; constructor
      · intro h; refine ⟨rfl, fun hj0 ↦ ?_⟩; subst hj0; rw [hk0] at h; norm_num at h
      · rintro ⟨_, hj0⟩; exact_mod_cast hk_pos j hj0
    · rw [hother (σ j) p hpo, hk_o j]
      have hle : -(k j : ℝ) / ((M : ℝ) - 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hMsub.le
      exact ⟨fun h ↦ absurd h (not_lt.mpr hle), fun h ↦ absurd h.1 hpo⟩
  have hY_sum : ∑ i ∈ Y, P.rate u i =
      ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ)) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, ← σ.sum_comp]
    have hrow (j : Fin N) : (∑ p : Fin M, if 0 < u.val (σ j) p then P.rate u (σ j, p) else 0) =
        if j ≠ 0 then Real.exp (β * (k j : ℝ)) else 0 := by
      by_cases hj0 : j ≠ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h, Finset.sum_eq_single o]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hpos_iff j o).mpr ⟨rfl, hj0⟩) h]
          simp [P, unbiasedProcess_rate, hk_o j]
        · intro p _ hpo; simp [(hpos_iff j p).not.mpr fun h ↦ hpo h.1]
        · intro ho; exact absurd (mem_univ o) ho
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
        exact Finset.sum_eq_zero fun p _ ↦ by simp [(hpos_iff j p).not.mpr fun h ↦ hj0 h.2]
    simp_rw [hrow]
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (0 : Fin N)),
      ite_eq_right_iff.mpr fun h ↦ absurd rfl h, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.ne_of_mem_erase hj) h
  have hYc_sum : ∑ i ∈ Yᶜ, P.rate u i = (M : ℝ) + ((M : ℝ) - 1) *
      ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (-β * (k j : ℝ) / ((M : ℝ) - 1)) := by
    rw [show Yᶜ = Finset.univ.filter (fun i ↦ ¬ 0 < u.val i.1 i.2) from by ext i; simp [Y],
      Finset.sum_filter, Fintype.sum_prod_type, ← σ.sum_comp]
    have hrow (j : Fin N) :
        (∑ p : Fin M, if ¬ 0 < u.val (σ j) p then P.rate u (σ j, p) else 0) =
          if j = 0 then (M : ℝ) else ((M : ℝ) - 1) * Real.exp (-β * (k j : ℝ) / ((M : ℝ) - 1)) := by
      by_cases hj0 : j = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
        have hval0 (p : Fin M) : u.val (σ j) p = 0 := by
          by_cases hpo : p = o
          · subst hpo; rw [hk_o j, hj0, hk0]; simp
          · rw [hother (σ j) p hpo, hk_o j, hj0, hk0]; simp
        simp [P, unbiasedProcess_rate, hval0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
          ← Finset.add_sum_erase Finset.univ _ (mem_univ o),
          ite_eq_right_iff.mpr fun h ↦ absurd ((hpos_iff j o).mpr ⟨rfl, hj0⟩) h, zero_add]
        have hconst : ∑ p ∈ Finset.univ.erase o,
            (if ¬ 0 < u.val (σ j) p then P.rate u (σ j, p) else 0) =
            ∑ _ ∈ Finset.univ.erase o, Real.exp (-β * (k j : ℝ) / ((M : ℝ) - 1)) :=
          Finset.sum_congr rfl fun p hp ↦ by
            have hpo := Finset.ne_of_mem_erase hp
            have hnot : ¬ 0 < u.val (σ j) p := fun hlt ↦ hpo ((hpos_iff j p).mp hlt).1
            split_ifs
            simp only [P, unbiasedProcess_rate, hother (σ j) p hpo, hk_o j]; congr 1; ring
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    simp_rw [hrow]
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (0 : Fin N)),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
  rw [hmeas, hY_sum, hYc_sum]

private lemma stepPosProb_eq_of_hatLadder {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) {u : UnbiasedState N M} {o : Fin M} (hu : u.val ∈ hatLadderSet N M o) :
    ∃ (k : Fin N → ℕ), (k 0 = 0) ∧ (∀ j : Fin N, j.1 ≤ k j) ∧
      jumpClockStepMeasure (Fin N × Fin M)
          {w | 0 < u.val ((unbiasedProcess N M hM β).stepMark u w).1
            ((unbiasedProcess N M hM β).stepMark u w).2} =
        ENNReal.ofReal
          ((∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ))) /
            ((∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ))) +
              ((M : ℝ) + ((M : ℝ) - 1) * ∑ j ∈ Finset.univ.erase (0 : Fin N),
                Real.exp (-β * (k j : ℝ) / ((M : ℝ) - 1))))) := by
  classical
  rcases mem_hatLadderSet_iff.mp hu with ⟨_, hk, hinj, ⟨a₀, ha₀⟩, hother⟩
  let kn : Fin N → ℕ := fun a ↦ Classical.choose (hk a)
  have hkn (a : Fin N) : u.val a o = (kn a : ℝ) := Classical.choose_spec (hk a)
  have hkn_inj : Function.Injective kn := fun a b hab ↦ hinj (by dsimp only; rw [hkn a, hkn b, hab])
  let S : Finset ℕ := Finset.univ.image kn
  have hS_card : S.card = N := (Finset.card_image_of_injective Finset.univ hkn_inj).trans (by simp)
  let eS : Fin N ≃o S := S.orderIsoOfFin hS_card
  let f : Fin N → Fin N := fun j ↦ Classical.choose (Finset.mem_image.mp (eS j).2)
  have hf_spec (j : Fin N) : kn (f j) = (eS j).1 :=
    (Classical.choose_spec (Finset.mem_image.mp (eS j).2)).2
  have hf_inj : Function.Injective f := fun i j hij ↦
    eS.injective (Subtype.ext (by rw [← hf_spec i, ← hf_spec j, hij]))
  let σ : Fin N ≃ Fin N :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  let k : Fin N → ℕ := fun j ↦ kn (σ j)
  have hk_ge : ∀ n : ℕ, ∀ j : Fin N, j.1 = n → n ≤ k j := fun n ↦ by
    induction n with
    | zero => intro _ _; exact Nat.zero_le _
    | succ n ih =>
      intro j hj
      have hnN : n < N := by have := j.2; omega
      have hj_lt : (⟨n, hnN⟩ : Fin N) < j := by simp [Fin.lt_def, hj]
      have hlt : k ⟨n, hnN⟩ < k j := by simpa [k, σ, hf_spec] using hj_lt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih ⟨n, hnN⟩ rfl) hlt)
  have h0_mem : 0 ∈ S := Finset.mem_image.mpr ⟨a₀, mem_univ a₀, by
    exact_mod_cast (hkn a₀).symm.trans ha₀⟩
  let j0 : Fin N := eS.symm ⟨0, h0_mem⟩
  have hk0 : k 0 = 0 := by
    have hle : k 0 ≤ k j0 := by
      rcases eq_or_lt_of_le (Nat.zero_le j0.1) with h0 | hpos
      · exact (congrArg k (Fin.ext (by rw [Fin.val_zero, h0]))).le
      · have h0lt : (0 : Fin N) < j0 := Fin.lt_def.mpr (by simp [hpos])
        simp [k, σ, hf_spec]
    have hj0_eq : k j0 = 0 := by simp [k, σ, hf_spec, j0]
    omega
  refine ⟨k, hk0, fun j ↦ hk_ge j.1 j rfl, unbiased_stepPosProb_eq_of_rowSpec hM β u o σ k hk0
    (fun j hj ↦ (Nat.pos_of_ne_zero fun hz ↦ hj (Fin.ext (by simp [hz]))).trans_le
      (hk_ge j.1 j rfl))
    (fun j ↦ hkn (σ j)) hother⟩

/-- Lower bound on the single-step probability of choosing a strictly positive entry from
`\hat{\mathcal{L}}` (Remark 5). -/
theorem hatLadder_pos_stepProb_ge {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {u : UnbiasedState N M} (hu : u.val ∈ totalHatLadderSet N M) :
    ENNReal.ofReal (Real.exp (β * ((N : ℝ) - 1)) /
        (Real.exp (β * ((N : ℝ) - 1)) + (M : ℝ) * (N : ℝ))) ≤
      jumpClockStepMeasure (Fin N × Fin M)
        {w | 0 < u.val ((unbiasedProcess N M hM β).stepMark u w).1
          ((unbiasedProcess N M hM β).stepMark u w).2} := by
  classical
  let P := unbiasedProcess N M hM β; obtain ⟨o, ho⟩ := mem_totalHatLadderSet_iff.mp hu
  rcases mem_hatLadderSet_iff.mp ho with ⟨_, hk, hinj, _, _⟩
  let kn : Fin N → ℕ := fun a ↦ Classical.choose (hk a)
  have hkn (a) : u.val a o = (kn a : ℝ) := Classical.choose_spec (hk a)
  obtain ⟨a_max, ha_max⟩ := exists_ge_pred_of_injective_nat (by omega : 1 ≤ N) kn
    fun a b hab ↦ hinj (by dsimp only; rw [hkn a, hkn b, hab])
  have hval_ge : (N : ℝ) - 1 ≤ u.val a_max o := by
    rw [hkn a_max, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N)]; exact_mod_cast ha_max
  have hprob := stepProb_ge_of_witness P u (fun i ↦ 0 < u.val i.1 i.2) (a_max, o)
    (show 0 < u.val (a_max, o).1 (a_max, o).2 by
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    (Real.exp_pos _).le (c := Real.exp (-β * ((N : ℝ) - 1))) fun ⟨b, q⟩ hnot ↦ by
      simp only [P, unbiasedProcess_rate, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      linarith [mul_le_mul_of_nonneg_left hval_ge hβ,
        mul_nonpos_of_nonneg_of_nonpos hβ (not_lt.mp hnot)]
  refine le_trans (le_of_eq ?_) hprob
  congr 1; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    show Real.exp (-β * ((N : ℝ) - 1)) = (Real.exp (β * ((N : ℝ) - 1)))⁻¹ by
      rw [← Real.exp_neg]; ring_nf]
  push_cast; field_simp [(Real.exp_pos (β * ((N : ℝ) - 1))).ne']

/-- Remark 5: for `3 ≤ N`, `2 ≤ M`, `β ≥ 0`, any `\hat{l} ∈ \hat{\mathcal{L}}`,
and any `l ∈ \mathcal{L}`, choosing a strictly positive entry from `\hat{l}` satisfies
`P(U_0^{\beta,\hat{l}}(A_1, O_1) > 0) \ge P(U_0^{\beta,l}(A_1, O_1) > 0) \ge \eta`, where
`\eta = (\sum_{j=1}^{N-1} e^{\beta j}) / (\sum_{j=0}^{N-1} e^{\beta j} + MN)`. -/
theorem remark_hatladder {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {lhat l : UnbiasedState N M}
    (hlhat : lhat.val ∈ totalHatLadderSet N M) (hl : l.val ∈ totalLadderSet N M) :
    ENNReal.ofReal (hatLadderEta N M β) ≤
        jumpClockStepMeasure (Fin N × Fin M)
          {w | 0 < l.val ((unbiasedProcess N M hM β).stepMark l w).1
            ((unbiasedProcess N M hM β).stepMark l w).2} ∧
      jumpClockStepMeasure (Fin N × Fin M)
          {w | 0 < l.val ((unbiasedProcess N M hM β).stepMark l w).1
            ((unbiasedProcess N M hM β).stepMark l w).2} ≤
        jumpClockStepMeasure (Fin N × Fin M)
          {w | 0 < lhat.val ((unbiasedProcess N M hM β).stepMark lhat w).1
            ((unbiasedProcess N M hM β).stepMark lhat w).2} := by
  have hN1 : 1 ≤ N := by omega
  have hMsub := m_sub_one_pos_ue hM
  obtain ⟨o', ho'⟩ := mem_totalHatLadderSet_iff.mp hlhat
  obtain ⟨o, ho⟩ := mem_totalLadderSet_iff.mp hl
  obtain ⟨k_hat, _, hk_ge, hprob_hat⟩ := stepPosProb_eq_of_hatLadder hM β ho'
  have hfin_ico (F : ℕ → ℝ) :
      (∑ j ∈ Finset.univ.erase (0 : Fin N), F j.1) = ∑ n ∈ Finset.Ico 1 N, F n := by
    have h1 : (∑ j ∈ Finset.univ.erase (0 : Fin N), F j.1) =
        ∑ j : Fin N, if j.1 = 0 then 0 else F j.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (0 : Fin N))]
      simp only [Fin.val_zero, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.1 ≠ 0 := fun hz ↦ Finset.ne_of_mem_erase hj (Fin.ext (by simp [hz]))
      simp [hne]
    rw [h1, Fin.sum_univ_eq_sum_range (fun n ↦ if n = 0 then 0 else F n)]
    have h2 : Finset.Ico 1 N = (Finset.range N).erase 0 := by ext n; simp; omega
    rw [← Finset.add_sum_erase (Finset.range N) _ (Finset.mem_range.mpr hN1)]
    simp only [↓reduceIte, zero_add]; rw [h2]
    exact Finset.sum_congr rfl fun n hn ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hn)
  have hl_exact : jumpClockStepMeasure (Fin N × Fin M)
      {w | 0 < l.val ((unbiasedProcess N M hM β).stepMark l w).1
        ((unbiasedProcess N M hM β).stepMark l w).2} =
      ENNReal.ofReal
        ((∑ j ∈ Finset.Ico 1 N, Real.exp (β * (j : ℝ))) /
          ((∑ j ∈ Finset.Ico 1 N, Real.exp (β * (j : ℝ))) +
            ((M : ℝ) + ((M : ℝ) - 1) * ∑ j ∈ Finset.Ico 1 N,
              Real.exp (-β * (j : ℝ) / ((M : ℝ) - 1))))) := by
    rcases mem_ladderSet_iff.mp ho with ⟨_, ⟨f, hf⟩, hother⟩
    have hrow := unbiased_stepPosProb_eq_of_rowSpec hM β l o f.symm Fin.val (by simp)
      (fun j hj ↦ Nat.pos_of_ne_zero fun hz ↦ hj (Fin.ext (by simp [hz])))
      (fun j ↦ by simp [hf]) hother
    rw [hfin_ico (fun n ↦ Real.exp (β * (n : ℝ))),
      hfin_ico (fun n ↦ Real.exp (-β * (n : ℝ) / ((M : ℝ) - 1)))] at hrow
    exact hrow
  let A_l : ℝ := ∑ j ∈ Finset.Ico 1 N, Real.exp (β * (j : ℝ))
  let B_l : ℝ := (M : ℝ) + ((M : ℝ) - 1) *
    ∑ j ∈ Finset.Ico 1 N, Real.exp (-β * (j : ℝ) / ((M : ℝ) - 1))
  let A_h : ℝ := ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k_hat j : ℝ))
  let B_h : ℝ := (M : ℝ) + ((M : ℝ) - 1) *
    ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (-β * (k_hat j : ℝ) / ((M : ℝ) - 1))
  have hA_pos : 0 < A_l := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hB_l_pos : 0 < B_l := by positivity
  have hB_h_pos : 0 < B_h := by positivity
  have hA_le : A_l ≤ A_h := by
    rw [show A_l = ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (j.1 : ℝ)) from
      (hfin_ico _).symm]
    exact Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk_ge j) hβ)
  have hB_le : B_h ≤ B_l := by
    rw [show B_l = (M : ℝ) + ((M : ℝ) - 1) * ∑ j ∈ Finset.univ.erase (0 : Fin N),
        Real.exp (-β * (j.1 : ℝ) / ((M : ℝ) - 1)) by dsimp [B_l]; rw [← hfin_ico]]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by
        have hjk : (j.1 : ℝ) ≤ (k_hat j : ℝ) := by exact_mod_cast hk_ge j
        nlinarith) hMsub.le)) hMsub.le)
  have hBl_mn : B_l ≤ 1 + (M : ℝ) * (N : ℝ) := by
    have hsum_le : ∑ j ∈ Finset.Ico 1 N, Real.exp (-β * (j : ℝ) / ((M : ℝ) - 1)) ≤
        ((N : ℝ) - 1) := by
      calc ∑ j ∈ Finset.Ico 1 N, Real.exp (-β * (j : ℝ) / ((M : ℝ) - 1))
          ≤ ∑ _ ∈ Finset.Ico 1 N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (Nat.cast_nonneg _)) hMsub.le)
        _ = (N : ℝ) - 1 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
              Nat.cast_sub hN1, Nat.cast_one]
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [show B_l ≤ (M : ℝ) + ((M : ℝ) - 1) * ((N : ℝ) - 1) by
      dsimp [B_l]; gcongr]
  have heta_eq : hatLadderEta N M β = A_l / (A_l + (1 + (M : ℝ) * (N : ℝ))) := by
    have hsplit : ∑ j ∈ Finset.range N, Real.exp (β * (j : ℝ)) = 1 + A_l := by
      have h2 : Finset.Ico 1 N = (Finset.range N).erase 0 := by ext n; simp; omega
      rw [← Finset.add_sum_erase (Finset.range N) _ (Finset.mem_range.mpr hN1), ← h2]; simp [A_l]
    rw [hatLadderEta_def, hsplit]; congr 1; ring
  rw [hl_exact, hprob_hat, heta_eq]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hBl_mn, hA_pos]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hA_le, hB_le, hA_pos]

/-- Proposition 9: for `3 ≤ N`, `2 ≤ M`, `β > 0`, and any state
`u ∉ \hat{\mathcal{L}}`, `\tilde{\mu}^\beta(u) ≤ (NM)^{(M+1)N+1} e^{-\beta(N-1)}`. -/
theorem theo2prop1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 < β) {u : UnbiasedState N M} (hu : u.val ∉ totalHatLadderSet N M) :
    (unbiasedEmbeddedInvariant hN hM hβ.le).real {u} ≤
      ((N * M : ℝ) ^ ((M + 1) * N + 1)) * Real.exp (-β * ((N : ℝ) - 1)) := by
  let μ := unbiasedEmbeddedInvariant hN hM hβ.le
  let P := unbiasedProcess N M hM β; let K₀ := (M + 1) * N
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNM_ge2 : (2 : ℝ) ≤ (N : ℝ) * (M : ℝ) := by nlinarith
  have hNM_pos : (0 : ℝ) < (N : ℝ) * (M : ℝ) := by linarith
  by_cases hβ_small : β < ((M : ℝ) - 1) * Real.log ((N : ℝ) * (M : ℝ))
  · have hlog_pos : 0 < Real.log ((N : ℝ) * (M : ℝ)) := Real.log_pos (by linarith)
    have hMN_lt : ((M : ℝ) - 1) * ((N : ℝ) - 1) ≤ ((K₀ + 1 : ℕ) : ℝ) := by
      dsimp [K₀]; push_cast; nlinarith
    have hexp_le : Real.exp (β * ((N : ℝ) - 1)) ≤ ((N * M : ℝ) ^ (K₀ + 1)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNM_pos, mul_comm (Real.log _)]
      exact Real.exp_le_exp.mpr ((by nlinarith : β * ((N : ℝ) - 1) ≤
        ((M : ℝ) - 1) * ((N : ℝ) - 1) * Real.log ((N : ℝ) * (M : ℝ))).trans
          (mul_le_mul_of_nonneg_right hMN_lt hlog_pos.le))
    refine (@measureReal_le_one _ _ μ _ {u}).trans ?_
    rw [show -β * ((N : ℝ) - 1) = -(β * ((N : ℝ) - 1)) by ring, Real.exp_neg,
      ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
    exact hexp_le
  · push Not at hβ_small; have hMpos := m_sub_one_pos_ue hM
    have hinv_le_zeta : ((N : ℝ) * (M : ℝ))⁻¹ ≤ zetaBeta N M β := by
      have hMN_le_exp : (M : ℝ) * (N : ℝ) ≤ Real.exp (β / ((M : ℝ) - 1)) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (M : ℝ) * N)]
        exact Real.exp_le_exp.mpr ((le_div_iff₀ hMpos).mpr
          (by rw [mul_comm (N : ℝ)] at hβ_small; linarith))
      have hhalf : (2 : ℝ)⁻¹ ≤ zetaBeta N M β := by
        rw [zetaBeta_def, le_div_iff₀ (by positivity)]; linarith
      exact (inv_anti₀ two_pos hNM_ge2).trans hhalf
    let η' : ℝ := Real.exp (β * ((N : ℝ) - 1)) /
      (Real.exp (β * ((N : ℝ) - 1)) + (M : ℝ) * (N : ℝ))
    have hη'_lt1 : η' < 1 := by dsimp [η']; rw [div_lt_one (by positivity)]; linarith
    have hkac := kac_notMem_invariant_le P (unbiasedEmbeddedInvariant_invariant hN hM hβ.le)
      (Nat.mul_pos (by omega) (by omega) : 1 ≤ K₀) (L := unbiasedSet (totalLadderSet N M))
      (H := unbiasedSet (totalHatLadderSet N M))
      (fun s hs ↦ let ⟨o, ho⟩ := mem_totalLadderSet_iff.mp (mem_unbiasedSet_iff.mp hs)
        mem_unbiasedSet_iff.mpr
          (mem_totalHatLadderSet_iff.mpr ⟨o, ladderSet_subset_hatLadderSet N M o ho⟩))
      (fun s i ↦ IsGreedyPair s.val i) (fun s i ↦ 0 < s.val i.1 i.2)
      (zetaBeta_pos N M β) (by positivity) hη'_lt1
      (fun v ↦ (prop4 hM hβ.le v K₀).trans_eq <| congrArg (markJumpClockMeasure (Fin N × Fin M)) <|
        by ext ω; simp only [Set.mem_iInter, Finset.mem_range, mem_greedyEvent_iff,
          Set.mem_ofPred_eq, P, K₀])
      (fun v ω hω ↦ mem_unbiasedSet_iff.mpr (prop3 (by omega : 2 ≤ N) hM β v fun j hj ↦
        mem_greedyEvent_iff.mpr (hω j hj)))
      (fun s hs i hi ↦ by
        obtain ⟨o, ho⟩ := mem_totalLadderSet_iff.mp (mem_unbiasedSet_iff.mp hs)
        dsimp only [P]; rw [mem_unbiasedSet_iff, unbiasedProcess_step, val_unbiasedStep]
        exact mem_totalLadderSet_iff.mpr ⟨o, unbiasedLadder_greedy_closed (by omega) hM ho hi⟩)
      (fun s hs i hi ↦ by
        dsimp only [P]; rw [mem_unbiasedSet_iff, unbiasedProcess_step, val_unbiasedStep]
        exact hatLadder_pos_closed hM (mem_unbiasedSet_iff.mp hs) hi)
      (fun s hs ↦ hatLadder_pos_stepProb_ge hN hM hβ.le (mem_unbiasedSet_iff.mp hs))
      (mt mem_unbiasedSet_iff.mp hu)
    have h1_sub_η' : 1 - η' ≤ (M : ℝ) * (N : ℝ) * Real.exp (-β * ((N : ℝ) - 1)) := by
      have hden_pos : 0 < Real.exp (β * ((N : ℝ) - 1)) + (M : ℝ) * (N : ℝ) := by positivity
      rw [show 1 - η' = ((M : ℝ) * (N : ℝ)) /
          (Real.exp (β * ((N : ℝ) - 1)) + (M : ℝ) * (N : ℝ)) by
          dsimp [η']; field_simp [hden_pos.ne']; ring,
        show -β * ((N : ℝ) - 1) = -(β * ((N : ℝ) - 1)) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (by linarith)
    have hpow_le : (zetaBeta N M β ^ K₀)⁻¹ ≤ (N * M : ℝ) ^ K₀ := by
      rw [← inv_pow]; have h1 := inv_anti₀ (inv_pos.mpr hNM_pos) hinv_le_zeta; rw [inv_inv] at h1
      exact pow_le_pow_left₀ (inv_nonneg.mpr (zetaBeta_pos N M β).le) h1 K₀
    calc μ.real {u} ≤ (1 - η') / zetaBeta N M β ^ K₀ := hkac
      _ = (1 - η') * (zetaBeta N M β ^ K₀)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((M : ℝ) * (N : ℝ) * Real.exp (-β * ((N : ℝ) - 1))) * ((N * M : ℝ) ^ K₀) :=
        mul_le_mul h1_sub_η' hpow_le (inv_nonneg.mpr (pow_nonneg (zetaBeta_pos N M β).le K₀))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N)) (Real.exp_pos _).le)
      _ = ((N * M : ℝ) ^ (K₀ + 1)) * Real.exp (-β * ((N : ℝ) - 1)) := by rw [pow_succ']; ring

/-- Canonical pre-zero configuration with row `a` zero and every other actor having `-1` at `o`
and `1 / (M - 1)` elsewhere. -/
noncomputable def preZeroMatrix {N : ℕ} (M_nat : ℕ) (a : Fin N) (o : Fin M_nat) :
    Matrix (Fin N) (Fin M_nat) ℝ :=
  fun b p ↦ if b = a then 0 else if p = o then -1 else 1 / ((M_nat : ℝ) - 1)

theorem preZeroMatrix_apply {N M_nat : ℕ} (a : Fin N) (o : Fin M_nat) (b : Fin N)
    (p : Fin M_nat) :
    preZeroMatrix M_nat a o b p =
      if b = a then 0 else if p = o then -1 else 1 / ((M_nat : ℝ) - 1) := by
  unfold preZeroMatrix; rfl

theorem piOp_eq_zero_iff_preZeroMatrix {N M : ℕ} [NeZero N] [NeZero M]
    {v : Matrix (Fin N) (Fin M) ℝ} (hv : v ∈ unbiasedStateSpace N M)
    (a : Fin N) (o : Fin M) : piOp a o v = 0 → v = preZeroMatrix M a o := by
  intro hzero
  have ha_zero : ∀ p : Fin M, v a p = 0 := by
    obtain ⟨a₀, ha₀⟩ := (minRowNorm_eq_zero_iff v).mp (mem_unbiasedStateSpace_iff.mp hv).2.1
    by_cases haa₀ : a₀ = a
    · exact haa₀ ▸ ha₀
    · exfalso; have h0 := congrFun (congrFun hzero a₀) o
      simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h haa₀, ite_true,
        Matrix.zero_apply, ha₀ o, zero_add] at h0; norm_num at h0
  ext b p; simp only [preZeroMatrix_apply]
  by_cases hba : b = a
  · subst hba; simpa using ha_zero p
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba]
    have hbp := congrFun (congrFun hzero b) p
    simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba, Matrix.zero_apply] at hbp
    split_ifs at hbp ⊢ <;> linarith

/-- Corollary 10: for `3 ≤ N`, `2 ≤ M`, and `β > 0`,
`\tilde{\mu}^\beta(0) ≤ (NM)^{(M+1)N+2} e^{-\beta(N-1 + 1/(M-1))}`. -/
theorem theo2coro1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 < β) :
    (unbiasedEmbeddedInvariant hN hM hβ.le).real {unbiasedZero N M} ≤
      ((N * M : ℝ) ^ ((M + 1) * N + 2)) *
        Real.exp (-β * ((N : ℝ) - 1 + 1 / ((M : ℝ) - 1))) := by
  classical
  let μ := unbiasedEmbeddedInvariant hN hM hβ.le
  let P := unbiasedProcess N M hM β; let z₀ := unbiasedZero N M
  have hreal_sum : μ.real {z₀} =
      ∑' v : UnbiasedState N M, μ.real {v} * (P.embeddedKernel v {z₀}).toReal := by
    have hto := congrArg ENNReal.toReal ((Kernel.invariant_iff_singleton.mp
      (unbiasedEmbeddedInvariant_invariant hN hM hβ.le)) z₀)
    rw [ENNReal.tsum_toReal_eq fun v ↦
      ENNReal.mul_ne_top (measure_ne_top μ {v}) (measure_ne_top (P.embeddedKernel v) {z₀})]
      at hto
    simpa [Measure.real, ENNReal.toReal_mul] using hto.symm
  let prePairs : Finset (Fin N × Fin M) :=
    Finset.univ.filter fun p ↦ preZeroMatrix M p.1 p.2 ∈ unbiasedStateSpace N M
  let preStates : Finset (UnbiasedState N M) :=
    prePairs.attach.image fun ⟨p, hp⟩ ↦ ⟨preZeroMatrix M p.1 p.2, (Finset.mem_filter.mp hp).2⟩
  have hpre_card : preStates.card ≤ N * M := Finset.card_image_le.trans <|
    (Finset.card_attach (s := prePairs)).symm ▸ (Finset.card_filter_le _ _).trans (by simp)
  have hterm_zero (v : UnbiasedState N M) (hv : v ∉ preStates) :
      (P.embeddedKernel v {z₀}).toReal = 0 := by
    by_contra hne
    have hker_ne : P.embeddedKernel v {z₀} ≠ 0 := fun h0 ↦ hne (by rw [h0, ENNReal.toReal_zero])
    rw [P.embeddedKernel_singleton v z₀] at hker_ne
    have hsum_ne : (∑ i : Fin N × Fin M,
        ({z₀} : Set (UnbiasedState N M)).indicator (fun _ ↦ P.rate v i) (P.step i v)) ≠ 0 :=
      fun h0 ↦ hker_ne (by rw [h0, zero_div, ENNReal.ofReal_zero])
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hstep : P.step i v = z₀ := by by_contra hne_s; simp [hne_s] at hi
    have hv_eq := piOp_eq_zero_iff_preZeroMatrix v.mem i.1 i.2
      ((val_unbiasedStep hM i v).symm.trans
        (by rw [← unbiasedProcess_step hM β, hstep, val_unbiasedZero]))
    exact hv (Finset.mem_image.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv_eq ▸ v.mem⟩⟩,
      Finset.mem_attach _ _, by ext a p; exact (congrFun (congrFun hv_eq a) p).symm⟩)
  have hterm_bd (v : UnbiasedState N M) (hv : v ∈ preStates) :
      μ.real {v} * (P.embeddedKernel v {z₀}).toReal ≤
      ((N * M : ℝ) ^ ((M + 1) * N + 1)) *
        Real.exp (-β * ((N : ℝ) - 1 + 1 / ((M : ℝ) - 1))) := by
    obtain ⟨⟨⟨a, o⟩, _⟩, _, hsome⟩ := Finset.mem_image.mp hv
    have hv_eq : v.val = preZeroMatrix M a o := congrArg UnbiasedState.val hsome.symm
    let b : Fin N := ⟨if a.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hb : b ≠ a := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp [b] at hval; split_ifs at hval <;> omega
    have hnot_hat : v.val ∉ totalHatLadderSet N M := fun hhat ↦ by
      obtain ⟨o', ho'⟩ := mem_totalHatLadderSet_iff.mp hhat
      obtain ⟨b₁, b₂, hb1, hb2, hb12⟩ := exists_two_ne_fin hN a
      exact hb12 ((mem_hatLadderSet_iff.mp ho').2.2.1
        (by rw [hv_eq]; simp [preZeroMatrix_apply, hb1, hb2]))
    have hker_bd : (P.embeddedKernel v {z₀}).toReal ≤ Real.exp (-β / ((M : ℝ) - 1)) := by
      rw [P.embeddedKernel_singleton v z₀,
        ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun i _ ↦ by
          by_cases h : P.step i v ∈ ({z₀} : Set _) <;> simp [h, (P.rate_pos v i).le])
          (P.totalRate_pos v).le)]
      have huniq : ∀ i : Fin N × Fin M, P.step i v = z₀ → i = (a, o) := fun ⟨a', o'⟩ hstep ↦ by
        have hmat : preZeroMatrix M a o = preZeroMatrix M a' o' :=
          hv_eq.symm.trans (piOp_eq_zero_iff_preZeroMatrix v.mem a' o'
            ((val_unbiasedStep hM (a', o') v).symm.trans
              (by rw [← unbiasedProcess_step hM β, hstep, val_unbiasedZero])))
        have h1 : a = a' := by
          by_contra hne; have h0 := congrFun (congrFun hmat a') o
          simp only [preZeroMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hne),
            ite_true] at h0; norm_num at h0
        have h2 : o = o' := by
          by_contra hne; have h0 := congrFun (congrFun hmat b) o
          simp only [preZeroMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
            ite_eq_right_iff.mpr fun h ↦ absurd h (h1 ▸ hb), ite_true,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h0
          linarith [one_div_sub_pos_ue hM]
        exact Prod.ext h1.symm h2.symm
      have hnum : (∑ i : Fin N × Fin M,
          ({z₀} : Set (UnbiasedState N M)).indicator (fun _ ↦ P.rate v i) (P.step i v)) ≤ 1 := by
        calc (∑ i : Fin N × Fin M,
              ({z₀} : Set (UnbiasedState N M)).indicator (fun _ ↦ P.rate v i) (P.step i v))
            ≤ ∑ i : Fin N × Fin M, if i = (a, o) then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun i _ ↦ by
                by_cases hs : P.step i v = z₀
                · have hi := huniq i hs; subst hi
                  have hv0 : v.val a o = 0 := by rw [hv_eq]; simp [preZeroMatrix_apply]
                  simp only [Set.mem_singleton_iff, hs, Set.indicator_of_mem, ite_true, P,
                    unbiasedProcess_rate, hv0, mul_zero, Real.exp_zero, le_refl]
                · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hs)]
                  split_ifs <;> norm_num
          _ = 1 := by simp
      have hv_ne0 : v ≠ z₀ := fun heq ↦ by
        have h0 := congrFun (congrFun (congrArg UnbiasedState.val heq) b) o
        rw [hv_eq] at h0; simp [preZeroMatrix_apply, hb, z₀] at h0
      rw [div_le_iff₀ (P.totalRate_pos v)]
      calc _ ≤ 1 := hnum
        _ = Real.exp (-β / ((M : ℝ) - 1)) * Real.exp (β / ((M : ℝ) - 1)) := by
          rw [← Real.exp_add]; simp [show -β / ((M : ℝ) - 1) + β / ((M : ℝ) - 1) = 0 by ring]
        _ ≤ Real.exp (-β / ((M : ℝ) - 1)) * P.totalRate v :=
          mul_le_mul_of_nonneg_left (unbiased_totalRate_ne_zero_ge hM hβ.le hv_ne0)
            (Real.exp_pos _).le
    calc μ.real {v} * (P.embeddedKernel v {z₀}).toReal
        ≤ (((N * M : ℝ) ^ ((M + 1) * N + 1)) * Real.exp (-β * ((N : ℝ) - 1))) *
            Real.exp (-β / ((M : ℝ) - 1)) :=
          mul_le_mul (theo2prop1 hN hM hβ hnot_hat) hker_bd ENNReal.toReal_nonneg (by positivity)
      _ = ((N * M : ℝ) ^ ((M + 1) * N + 1)) *
            Real.exp (-β * ((N : ℝ) - 1 + 1 / ((M : ℝ) - 1))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hreal_sum, tsum_eq_sum (s := preStates) fun v hv ↦ by rw [hterm_zero v hv, mul_zero]]
  refine (Finset.sum_le_sum hterm_bd).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (show (preStates.card : ℝ) ≤ (N : ℝ) * (M : ℝ) by exact_mod_cast hpre_card)
    (by positivity)).trans_eq ?_
  rw [show (M + 1) * N + 2 = ((M + 1) * N + 1) + 1 by ring, pow_succ']; ring

end Papers.arxiv_2607_19651
