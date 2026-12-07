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

public import Papers.arxiv_2607_19651.BiasedGreedyDynamics
public import Papers.arxiv_2607_19651.KacBounds
public import Papers.arxiv_2607_19651.UnbiasedExistence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Biased Existence, Stationary Measure, and Embedded Concentration (`Theorem 1_2`, `theo2prop1_2`)

This module formalizes the communication-biased (`0 < α < 1 / (M - 1)`) existence, uniqueness,
steep-ladder stability, and embedded-chain concentration results from Appendix
C of Penafiel and Laxa (`arXiv:2607.19651`):
- `theorem_1_2_nonexplosive` and `theorem_1_2` (Theorem 25): almost-sure
  non-explosivity, 2N-step Doeblin minorization on `biasedBoundedBox`, and existence/uniqueness of
  `biasedEmbeddedInvariant` (`\tilde{\mu}^{\alpha,\beta}`) and `biasedInvariantMeasure`
  (`\mu^{\alpha,\beta}`).
- `biasedHatLadder_pos_closed_mem`, `biasedHatLadder_pos_closed`,
  `biasedHatLadder_pos_stepProb_ge`, and `remark_biased_hatladder`: invariance of
  `\hat{\mathcal{L}}_\alpha` under positive-entry jumps and the `\eta` lower bound.
- `theo2prop1_2` (Proposition 26): exponential upper bound on
  `\tilde{\mu}^{\alpha,\beta}(u)` for `u ∉ \hat{\mathcal{L}}_\alpha`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem m_sub_one_pos_be {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

private theorem one_div_sub_le_one_be {M : ℕ} (hM : 2 ≤ M) : 1 / ((M : ℝ) - 1) ≤ 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-! ### Non-explosivity, bounded box, Doeblin minorization, and Theorem `1_2` -/

/-- Part 1 of Theorem 25: for `3 ≤ N`, `2 ≤ M`, `α < 1 / (M - 1)`, and `β ≥ 0`,
the communication-biased Markov jump process is almost surely non-explosive from every starting
state `u ∈ \mathcal{S}^\alpha`. -/
theorem theorem_1_2_nonexplosive {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) (u : BiasedState N M α) :
    ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
      (biasedProcess N M hM α β).explosionTime u ω = ⊤ := by
  let P := biasedProcess N M hM α β
  refine MarkJumpProcess.ae_explosionTime_eq_top_of_block_rate_le P (K := N) (by omega)
    (Real.exp_pos (β * (N : ℝ))) u fun ω _ k ↦ ?_
  obtain ⟨n, hnN, hlt⟩ :=
    prop1_alpha hM hα β (P.stateAtStep u ω (k * N)) (shiftJumpClock (k * N) ω)
  refine ⟨k * N + n, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
    rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left hnN _⟩, ?_⟩
  rw [show k * N + n = n + k * N by ring, ← P.stateAtStep_shiftJumpClock u (k * N) ω n,
    ← P.markAtStep_shiftJumpClock u (k * N) ω n]
  simp only [P, biasedProcess_rate]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hlt _).le hβ)

/-- Uniform positive total-rate lower bound `(M : ℝ) ≤ totalRate u` on `BiasedState N M α`. -/
theorem biased_totalRate_ge {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (α β : ℝ)
    (u : BiasedState N M α) : (M : ℝ) ≤ (biasedProcess N M hM α β).totalRate u := by
  obtain ⟨a₀, ha₀⟩ := (minRowNorm_eq_zero_iff u.val).mp (biasedStateSpace_minRowNorm_eq_zero u.mem)
  rw [biasedProcess_totalRate, Finset.sum_comm,
    ← show ∑ o : Fin M, Real.exp (β * u.val a₀ o) = (M : ℝ) by simp [ha₀]]
  exact Finset.single_le_sum (f := fun a ↦ ∑ o : Fin M, Real.exp (β * u.val a o))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (mem_univ a₀)

/-- Finite box `{v ∈ \mathcal{S}^\alpha | -M*N < v(a, o) < N}` used in the 2N-step Doeblin
minorization bound. -/
def biasedBoundedBox (N M : ℕ) (α : ℝ) : Set (BiasedState N M α) :=
  {v | ∀ (a : Fin N) (o : Fin M), -((M * N : ℕ) : ℝ) < v.val a o ∧ v.val a o < (N : ℝ)}

theorem biasedBoundedBox_def (N M : ℕ) (α : ℝ) :
    biasedBoundedBox N M α =
      {v | ∀ (a : Fin N) (o : Fin M), -((M * N : ℕ) : ℝ) < v.val a o ∧ v.val a o < (N : ℝ)} := by
  unfold biasedBoundedBox; rfl

@[simp, grind =]
theorem mem_biasedBoundedBox_iff {N M : ℕ} {α : ℝ}
    {v : BiasedState N M α} :
    v ∈ biasedBoundedBox N M α ↔
      ∀ (a : Fin N) (o : Fin M), -((M * N : ℕ) : ℝ) < v.val a o ∧ v.val a o < (N : ℝ) := by
  unfold biasedBoundedBox; rfl

/-- The canonical biased ladder state `canonBiasedLadder α o` lies in `biasedBoundedBox N M α`
whenever `0 ≤ α < 1 / (M - 1)`. -/
theorem canonBiasedLadder_mem_biasedBoundedBox {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1)) (o : Fin M) :
    canonBiasedLadder (N := N) α o ∈ biasedBoundedBox N M α := by
  rcases mem_biasedLadderSet_iff.mp
    (mem_biasedSet_iff.mp (canonBiasedLadder_mem_biasedLadderSet (N := N) α o))
    with ⟨_, ⟨f, hf⟩, hother⟩
  have hγ0 : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hγ1 : gammaParam M α ≤ 1 := (gammaParam_le_of_nonneg hα0).trans (one_div_sub_le_one_be hM)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMN_pos : (0 : ℝ) < ((M * N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos M) (NeZero.pos N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hMN_ge : (N : ℝ) ≤ ((M * N : ℕ) : ℝ) := by push_cast; nlinarith
  refine mem_biasedBoundedBox_iff.mpr fun a p ↦ ?_
  have hfa_lt : (f a : ℝ) < (N : ℝ) := by exact_mod_cast (f a).2
  have hfa_nn : (0 : ℝ) ≤ (f a : ℝ) := Nat.cast_nonneg _
  by_cases hpo : p = o
  · subst hpo; rw [hf a]; exact ⟨by linarith, hfa_lt⟩
  · rw [hother a p hpo, hf a]
    exact ⟨by nlinarith, by nlinarith⟩

/-- For `2 ≤ M` and `0 < α`, the bounded box `biasedBoundedBox N M α` is finite. -/
theorem biasedBoundedBox_finite {N M : ℕ} [NeZero M] (hM : 2 ≤ M) {α : ℝ}
    (hα0 : 0 < α) : (biasedBoundedBox N M α).Finite := by
  classical
  have hMsub := m_sub_one_pos_be hM
  have hden : 0 < ((M : ℝ) - 1) * α := mul_pos hMsub hα0
  let B : ℕ := Nat.ceil (((M : ℝ) * (N : ℝ)) / (((M : ℝ) - 1) * α))
  let enc : biasedBoundedBox N M α → (Fin N → Fin M → Fin (B + 1)) := fun v a p ↦
    let hc := mem_biasedStateSpace_iff.mp v.1.mem
    let c := Classical.choose hc
    have hrow : ∀ b q, v.1.val b q = biasedRow α (c b) q := (Classical.choose_spec hc).2.2
    have hsum_lt : ((∑ q : Fin M, c a q : ℕ) : ℝ) * (((M : ℝ) - 1) * α) <
        (M : ℝ) * (N : ℝ) := by
      calc ((∑ q : Fin M, c a q : ℕ) : ℝ) * (((M : ℝ) - 1) * α)
          = ∑ q : Fin M, biasedRow α (c a) q := by rw [sum_biasedRow hM α (c a)]; ring
        _ = ∑ q : Fin M, v.1.val a q := Finset.sum_congr rfl fun q _ ↦ (hrow a q).symm
        _ < ∑ _ : Fin M, (N : ℝ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun q _ ↦ (mem_biasedBoundedBox_iff.mp v.2 a q).2
        _ = (M : ℝ) * (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_nat : ∑ q : Fin M, c a q < B + 1 := by
      have hreal : ((∑ q : Fin M, c a q : ℕ) : ℝ) < (B : ℝ) :=
        ((lt_div_iff₀ hden).mpr hsum_lt).trans_le (Nat.le_ceil _)
      have hltB : ∑ q : Fin M, c a q < B := by exact_mod_cast hreal
      omega
    ⟨c a p, (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ p)).trans_lt hsum_nat⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective enc fun v₁ v₂ heq ↦ ?_)
  ext a p
  have h1 := (Classical.choose_spec (mem_biasedStateSpace_iff.mp v₁.1.mem)).2.2 a p
  have h2 := (Classical.choose_spec (mem_biasedStateSpace_iff.mp v₂.1.mem)).2.2 a p
  have hc_eq : ∀ q : Fin M,
      Classical.choose (mem_biasedStateSpace_iff.mp v₁.1.mem) a q =
        Classical.choose (mem_biasedStateSpace_iff.mp v₂.1.mem) a q := fun q ↦ by
    have hq := congrArg (fun g ↦ (g a q).1) heq
    simpa [enc] using hq
  rw [h1, h2]; simp only [biasedRow_apply, hc_eq]

private theorem biased_foldl_canonLadder {N M : ℕ} [NeZero M] (hM : 2 ≤ M)
    (α β : ℝ) (f : Fin N ≃ Fin N) (l₀ : BiasedState N M α)
    (hl0 : ∀ a : Fin N, l₀.val a 0 = (f a : ℝ))
    (hl_other : ∀ a : Fin N, ∀ p : Fin M, p ≠ 0 → l₀.val a p = -gammaParam M α * l₀.val a 0)
    (v : BiasedState N M α) :
    let L : List (Fin N × Fin M) :=
      List.ofFn fun k : Fin N ↦ (f.symm ⟨N - 1 - k.1, by omega⟩, (0 : Fin M))
    (L.foldl (fun s i ↦ (biasedProcess N M hM α β).step i s) v) = l₀ := by
  intro L
  have hval : ∀ (t : ℕ) (ht : t ≤ N), ∀ (k : ℕ) (hk : k < t) (p : Fin M),
      ((L.take t).foldl (fun s i ↦ (biasedProcess N M hM α β).step i s) v).val
          (f.symm ⟨N - 1 - k, by omega⟩) p =
        if p = 0 then ((t - 1 - k : ℕ) : ℝ) else -gammaParam M α * ((t - 1 - k : ℕ) : ℝ) := by
    intro t; induction t with
    | zero => intro _ k hk; omega
    | succ t ih =>
      intro ht k hk p; have ht_len : t < L.length := by simp [L]; omega
      rw [List.take_succ_eq_append_getElem ht_len, List.foldl_append, List.foldl_cons,
        List.foldl_nil, biasedProcess_step, val_biasedStep,
        show L[t] = (f.symm ⟨N - 1 - t, by omega⟩, (0 : Fin M)) by simp [L]]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkt | rfl
      · have hne : f.symm ⟨N - 1 - k, by omega⟩ ≠ f.symm ⟨N - 1 - t, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val (f.symm.injective h); dsimp at hv; omega
        have hsub : t + 1 - 1 - k = (t - 1 - k) + 1 := by omega
        by_cases hp : p = 0
        · rw [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            ite_eq_left_iff.mpr fun h ↦ absurd hp h, ih (Nat.le_of_lt ht) k hkt p]
          simp only [hp, ite_true, hsub]; push_cast; rfl
        · rw [biasOp_eq_gamma α _ _ _ _ p hne hp, ih (Nat.le_of_lt ht) k hkt p]
          simp only [hp, ite_false, hsub]; push_cast; ring
      · simp [biasOp_apply]
  ext a p; have hsub : N - 1 - (N - 1 - (f a).1) = (f a).1 := by have := (f a).2; omega
  have ha_eq : f.symm ⟨N - 1 - (N - 1 - (f a).1), by omega⟩ = a := by
    rw [show (⟨N - 1 - (N - 1 - (f a).1), by omega⟩ : Fin N) = f a from Fin.ext hsub,
      f.symm_apply_apply]
  have h0 := hval N le_rfl (N - 1 - (f a).1) (by have := (f a).2; omega) p
  rw [List.take_of_length_le (by simp [L]), ha_eq, hsub] at h0; rw [h0]
  by_cases hp : p = 0 <;> simp [hp, hl_other a p, hl0 a]

/-- Uniform `2N`-step Doeblin minorization for the embedded skeleton chain of the
communication-biased process onto `{canonBiasedLadder α 0}`. -/
theorem biased_embedded_minorization {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : BiasedState N M α, ENNReal.ofReal ε ≤
      ((biasedProcess N M hM α β).embeddedKernel ^ (2 * N)) u {canonBiasedLadder α 0} := by
  classical
  let P := biasedProcess N M hM α β; let l₀ := canonBiasedLadder (N := N) α (0 : Fin M)
  rcases mem_biasedLadderSet_iff.mp
    (mem_biasedSet_iff.mp (canonBiasedLadder_mem_biasedLadderSet (N := N) α (0 : Fin M)))
    with ⟨_, ⟨f, hf⟩, hother⟩
  let Bfin : Finset (BiasedState N M α) := (biasedBoundedBox_finite (N := N) hM hα0).toFinset
  have hBne : Bfin.Nonempty := ⟨l₀,
    (biasedBoundedBox_finite hM hα0).mem_toFinset.mpr
      (canonBiasedLadder_mem_biasedBoundedBox hM hα0.le hα 0)⟩
  let L : List (Fin N × Fin M) :=
    List.ofFn fun k : Fin N ↦ (f.symm ⟨N - 1 - k.1, by omega⟩, (0 : Fin M))
  have hstep_pos (v : BiasedState N M α) : 0 < (P.embeddedKernel ^ N) v {l₀} := by
    rw [P.embeddedKernel_pow_apply v N {l₀}]
    refine lt_of_lt_of_le (markPath_pos_prob P v L) (measure_mono fun ω hω ↦ ?_)
    have hst := stateAtStep_of_markPath P v L hω; rw [show L.length = N by simp [L]] at hst
    exact Set.mem_singleton_iff.mpr
      (hst.trans (biased_foldl_canonLadder hM α β f l₀ hf hother v))
  let ε_enn : ℝ≥0∞ := Bfin.inf' hBne fun v ↦ (P.embeddedKernel ^ N) v {l₀}
  have hε_pos_enn : 0 < ε_enn := (Finset.lt_inf'_iff hBne).mpr fun v _ ↦ hstep_pos v
  have hε_lt_top : ε_enn < ⊤ :=
    let ⟨_, hv₀⟩ := hBne
    (Finset.inf'_le (f := fun v ↦ (P.embeddedKernel ^ N) v {l₀}) hv₀).trans_lt (measure_lt_top _ _)
  refine ⟨zetaAlphaBeta N M α β ^ N * ε_enn.toReal,
    mul_pos (pow_pos (zetaAlphaBeta_pos N M α β) N)
      (ENNReal.toReal_pos hε_pos_enn.ne' hε_lt_top.ne),
    fun u ↦ ?_⟩
  have hfirst : ENNReal.ofReal (zetaAlphaBeta N M α β ^ N) ≤
      (P.embeddedKernel ^ N) u (biasedBoundedBox N M α) := by
    rw [P.embeddedKernel_pow_apply u N (biasedBoundedBox N M α)]
    exact (prop4_2 hM hα hβ u N).trans (measure_mono fun ω hω a o ↦
      prop2_2 hM hα0.le hα β u (fun j hj ↦
        (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) j)) (Finset.mem_range.mpr hj)) a o)
  rw [show 2 * N = N + N by omega,
    Kernel.pow_add_apply_eq_lintegral P.embeddedKernel N N u (measurableSet_singleton l₀)]
  calc ENNReal.ofReal (zetaAlphaBeta N M α β ^ N * ε_enn.toReal)
      = ENNReal.ofReal (zetaAlphaBeta N M α β ^ N) * ε_enn := by
        rw [ENNReal.ofReal_mul (pow_nonneg (zetaAlphaBeta_pos N M α β).le N),
          ENNReal.ofReal_toReal hε_lt_top.ne]
    _ ≤ (P.embeddedKernel ^ N) u (biasedBoundedBox N M α) * ε_enn := by gcongr
    _ = ∫⁻ _ in biasedBoundedBox N M α, ε_enn ∂((P.embeddedKernel ^ N) u) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ v in biasedBoundedBox N M α, (P.embeddedKernel ^ N) v {l₀}
        ∂((P.embeddedKernel ^ N) u) :=
        setLIntegral_mono' (DiscreteMeasurableSpace.forall_measurableSet _) fun v hv ↦
          Finset.inf'_le (f := fun v ↦ (P.embeddedKernel ^ N) v {l₀})
            ((biasedBoundedBox_finite hM hα0).mem_toFinset.mpr hv)
    _ ≤ ∫⁻ v, (P.embeddedKernel ^ N) v {l₀} ∂((P.embeddedKernel ^ N) u) :=
        setLIntegral_le_lintegral _ _

/-- Existence and uniqueness of the invariant probability measure for the communication-biased
embedded skeleton chain `\tilde{U}_n^{\alpha,\beta,u}`. -/
theorem biased_embedded_existsUnique {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    ∃! μ : Measure (BiasedState N M α),
      IsProbabilityMeasure μ ∧ (biasedProcess N M hM α β).embeddedKernel.Invariant μ :=
  let ⟨_, hε, hmin⟩ := biased_embedded_minorization (N := N) (M := M) hM hα0 hα hβ
  Kernel.existsUnique_invariant_of_pow_singleton_ge (by omega : 1 ≤ 2 * N) hε hmin

/-- Unique embedded invariant probability measure `\tilde{\mu}^{\alpha,\beta}`. -/
noncomputable def biasedEmbeddedInvariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    Measure (BiasedState N M α) :=
  Classical.choose (biased_embedded_existsUnique hN hM hα0 hα hβ).exists

theorem biasedEmbeddedInvariant_def {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    biasedEmbeddedInvariant hN hM hα0 hα hβ =
      Classical.choose (biased_embedded_existsUnique hN hM hα0 hα hβ).exists := by
  unfold biasedEmbeddedInvariant; rfl

instance isProbabilityMeasure_biasedEmbeddedInvariant {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1))
    (hβ : 0 ≤ β) : IsProbabilityMeasure (biasedEmbeddedInvariant hN hM hα0 hα hβ) :=
  (Classical.choose_spec (biased_embedded_existsUnique hN hM hα0 hα hβ).exists).1

theorem biasedEmbeddedInvariant_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    (biasedProcess N M hM α β).embeddedKernel.Invariant
      (biasedEmbeddedInvariant hN hM hα0 hα hβ) :=
  (Classical.choose_spec (biased_embedded_existsUnique hN hM hα0 hα hβ).exists).2

theorem eq_biasedEmbeddedInvariant_of_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β)
    {μ : Measure (BiasedState N M α)} [IsProbabilityMeasure μ]
    (hμ : (biasedProcess N M hM α β).embeddedKernel.Invariant μ) :
    μ = biasedEmbeddedInvariant hN hM hα0 hα hβ :=
  (biased_embedded_existsUnique hN hM hα0 hα hβ).unique ⟨inferInstance, hμ⟩
    ⟨isProbabilityMeasure_biasedEmbeddedInvariant hN hM hα0 hα hβ,
      biasedEmbeddedInvariant_invariant hN hM hα0 hα hβ⟩

/-- Unique continuous-time invariant probability measure `\mu^{\alpha,\beta}`. -/
noncomputable def biasedInvariantMeasure {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    Measure (BiasedState N M α) :=
  (biasedProcess N M hM α β).stationaryMeasureOfEmbedded
    (biasedEmbeddedInvariant hN hM hα0 hα hβ)

theorem biasedInvariantMeasure_def {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    biasedInvariantMeasure hN hM hα0 hα hβ =
      (biasedProcess N M hM α β).stationaryMeasureOfEmbedded
        (biasedEmbeddedInvariant hN hM hα0 hα hβ) := by
  unfold biasedInvariantMeasure; rfl

instance isProbabilityMeasure_biasedInvariantMeasure {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1))
    (hβ : 0 ≤ β) : IsProbabilityMeasure (biasedInvariantMeasure hN hM hα0 hα hβ) :=
  (biasedProcess N M hM α β).isProbabilityMeasure_stationaryMeasureOfEmbedded
    (Nat.cast_pos.mpr (NeZero.pos M)) (biased_totalRate_ge hM α β)

theorem biasedInvariantMeasure_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β)
    {t : ℝ} (ht : 0 ≤ t) :
    ((biasedProcess N M hM α β).transitionKernel t).Invariant
      (biasedInvariantMeasure hN hM hα0 hα hβ) :=
  (biasedProcess N M hM α β).stationaryMeasureOfEmbedded_invariant
    (biasedEmbeddedInvariant_invariant hN hM hα0 hα hβ)
    (Nat.cast_pos.mpr (NeZero.pos M)) (biased_totalRate_ge hM α β)
    (theorem_1_2_nonexplosive hN hM hα hβ) ht

/-- Theorem 25: for `3 ≤ N`, `2 ≤ M`, `0 < α < 1 / (M - 1)`, and `β ≥ 0`, the
communication-biased process is almost surely non-explosive and admits a unique invariant
probability measure `\mu^{\alpha,\beta}`. -/
theorem theorem_1_2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) :
    (∀ u : BiasedState N M α, ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
        (biasedProcess N M hM α β).explosionTime u ω = ⊤) ∧
      (∃! π : Measure (BiasedState N M α), IsProbabilityMeasure π ∧
        ∀ t : ℝ, 0 ≤ t → ((biasedProcess N M hM α β).transitionKernel t).Invariant π) := by
  obtain ⟨ε, hε, hmin⟩ := biased_embedded_minorization (N := N) (M := M) hM hα0 hα hβ
  exact ⟨theorem_1_2_nonexplosive hN hM hα hβ,
    (biasedProcess N M hM α β).existsUnique_invariant_of_embedded_pow_singleton_ge
      (by omega : 1 ≤ 2 * N) hε hmin (Nat.cast_pos.mpr (NeZero.pos M))
      (biased_totalRate_ge hM α β) (theorem_1_2_nonexplosive hN hM hα hβ)⟩

theorem eq_biasedInvariantMeasure_of_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β)
    {π : Measure (BiasedState N M α)} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → ((biasedProcess N M hM α β).transitionKernel t).Invariant π) :
    π = biasedInvariantMeasure hN hM hα0 hα hβ :=
  (theorem_1_2 hN hM hα0 hα hβ).2.unique ⟨inferInstance, hπ⟩
    ⟨isProbabilityMeasure_biasedInvariantMeasure hN hM hα0 hα hβ,
      fun _ ht ↦ biasedInvariantMeasure_invariant hN hM hα0 hα hβ ht⟩

/-! ### Steep biased ladder stability, `\eta` remark, and Proposition 26 -/

/-- A positive-entry jump from `\hat{\mathcal{L}}_\alpha^o` preserves
`\hat{\mathcal{L}}_\alpha^o`. -/
theorem biasedHatLadder_pos_closed_mem {N M : ℕ} (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) {u : Matrix (Fin N) (Fin M) ℝ} {o p : Fin M} {a : Fin N}
    (hu : u ∈ biasedHatLadderSet N M α o) (hpos : 0 < u a p) :
    p = o ∧ biasOp α a p u ∈ biasedHatLadderSet N M α o := by
  rcases mem_biasedHatLadderSet_iff.mp hu with ⟨huS, hk, hinj, _, hother⟩
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hpo : p = o := by
    by_contra hne; obtain ⟨k, hka⟩ := hk a; rw [hother a p hne, hka] at hpos
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨hpo, ?_⟩; subst hpo
  refine mem_biasedHatLadderSet_iff.mpr ⟨biasOp_mem_biasedStateSpace hM α a p huS, fun b ↦ ?_, ?_,
    ⟨a, by simp [biasOp_apply]⟩, fun b q hqp ↦ ?_⟩
  · by_cases hba : b = a
    · exact ⟨0, by simp [biasOp_apply, hba]⟩
    · obtain ⟨k, hkb⟩ := hk b; exact ⟨k + 1, by simp [biasOp_apply, hba, hkb]⟩
  · intro b₁ b₂ heq; dsimp only at heq; simp only [biasOp_apply, ite_true] at heq
    split_ifs at heq with h1 h2
    · exact h1.trans h2.symm
    · obtain ⟨k₂, hk₂⟩ := hk b₂; rw [hk₂] at heq; linarith [(Nat.cast_nonneg k₂ : (0 : ℝ) ≤ k₂)]
    · obtain ⟨k₁, hk₁⟩ := hk b₁; rw [hk₁] at heq; linarith [(Nat.cast_nonneg k₁ : (0 : ℝ) ≤ k₁)]
    · exact hinj (add_right_cancel heq)
  · by_cases hba : b = a
    · simp [biasOp_apply, hba]
    · rw [biasOp_eq_gamma α a p u b q hba hqp, biasOp_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hba, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        hother b q hqp]
      ring

/-- Positive-entry jumps leave `\hat{\mathcal{L}}_\alpha` invariant. -/
theorem biasedHatLadder_pos_closed {N M : ℕ} (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) {u : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} {a : Fin N}
    (hu : u ∈ totalBiasedHatLadderSet N M α) (hpos : 0 < u a o) :
    biasOp α a o u ∈ totalBiasedHatLadderSet N M α :=
  let ⟨o', ho'⟩ := mem_totalBiasedHatLadderSet_iff.mp hu
  mem_totalBiasedHatLadderSet_iff.mpr ⟨o', (biasedHatLadder_pos_closed_mem hM hα ho' hpos).2⟩

private lemma biased_stepPosProb_eq_of_rowSpec {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) (u : BiasedState N M α) (o : Fin M)
    (σ : Fin N ≃ Fin N) (k : Fin N → ℕ) (hk0 : k 0 = 0) (hk_pos : ∀ j : Fin N, j ≠ 0 → 1 ≤ k j)
    (hk_o : ∀ j : Fin N, u.val (σ j) o = (k j : ℝ))
    (hother : ∀ (a : Fin N) (p : Fin M), p ≠ o → u.val a p = -gammaParam M α * u.val a o) :
    jumpClockStepMeasure (Fin N × Fin M)
        {w | 0 < u.val ((biasedProcess N M hM α β).stepMark u w).1
          ((biasedProcess N M hM α β).stepMark u w).2} =
      ENNReal.ofReal
        ((∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ))) /
          ((∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ))) +
            ((M : ℝ) + ((M : ℝ) - 1) * ∑ j ∈ Finset.univ.erase (0 : Fin N),
              Real.exp (-β * gammaParam M α * (k j : ℝ))))) := by
  classical
  let P := biasedProcess N M hM α β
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
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  have hpos_iff (j : Fin N) (p : Fin M) : 0 < u.val (σ j) p ↔ p = o ∧ j ≠ 0 := by
    by_cases hpo : p = o
    · subst hpo; rw [hk_o j]; constructor
      · intro h; refine ⟨rfl, fun hj0 ↦ ?_⟩; subst hj0; rw [hk0] at h; norm_num at h
      · rintro ⟨_, hj0⟩; exact_mod_cast hk_pos j hj0
    · rw [hother (σ j) p hpo, hk_o j]
      have hle : -gammaParam M α * (k j : ℝ) ≤ 0 := by
        nlinarith [(Nat.cast_nonneg (k j) : (0 : ℝ) ≤ k j)]
      exact ⟨fun h ↦ absurd h (not_lt.mpr hle), fun h ↦ absurd h.1 hpo⟩
  have hY_sum : ∑ i ∈ Y, P.rate u i =
      ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ)) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, ← σ.sum_comp]
    have hrow (j : Fin N) : (∑ p : Fin M, if 0 < u.val (σ j) p then P.rate u (σ j, p) else 0) =
        if j ≠ 0 then Real.exp (β * (k j : ℝ)) else 0 := by
      by_cases hj0 : j ≠ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h, Finset.sum_eq_single o]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hpos_iff j o).mpr ⟨rfl, hj0⟩) h]
          simp [P, biasedProcess_rate, hk_o j]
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
      ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (-β * gammaParam M α * (k j : ℝ)) := by
    rw [show Yᶜ = Finset.univ.filter (fun i ↦ ¬ 0 < u.val i.1 i.2) from by ext i; simp [Y],
      Finset.sum_filter, Fintype.sum_prod_type, ← σ.sum_comp]
    have hrow (j : Fin N) :
        (∑ p : Fin M, if ¬ 0 < u.val (σ j) p then P.rate u (σ j, p) else 0) =
          if j = 0 then (M : ℝ)
          else ((M : ℝ) - 1) * Real.exp (-β * gammaParam M α * (k j : ℝ)) := by
      by_cases hj0 : j = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
        have hval0 (p : Fin M) : u.val (σ j) p = 0 := by
          by_cases hpo : p = o
          · subst hpo; rw [hk_o j, hj0, hk0]; simp
          · rw [hother (σ j) p hpo, hk_o j, hj0, hk0]; simp
        simp [P, biasedProcess_rate, hval0, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
          ← Finset.add_sum_erase Finset.univ _ (mem_univ o),
          ite_eq_right_iff.mpr fun h ↦ absurd ((hpos_iff j o).mpr ⟨rfl, hj0⟩) h, zero_add]
        have hconst : ∑ p ∈ Finset.univ.erase o,
            (if ¬ 0 < u.val (σ j) p then P.rate u (σ j, p) else 0) =
            ∑ _ ∈ Finset.univ.erase o, Real.exp (-β * gammaParam M α * (k j : ℝ)) :=
          Finset.sum_congr rfl fun p hp ↦ by
            have hpo := Finset.ne_of_mem_erase hp
            have hnot : ¬ 0 < u.val (σ j) p := fun hlt ↦ hpo ((hpos_iff j p).mp hlt).1
            split_ifs
            simp only [P, biasedProcess_rate, hother (σ j) p hpo, hk_o j]; congr 1; ring
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    simp_rw [hrow]
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (0 : Fin N)),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
  rw [hmeas, hY_sum, hYc_sum]

private lemma biased_stepPosProb_eq_of_hatLadder {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) (β : ℝ) {u : BiasedState N M α} {o : Fin M}
    (hu : u.val ∈ biasedHatLadderSet N M α o) :
    ∃ (k : Fin N → ℕ), (k 0 = 0) ∧ (∀ j : Fin N, j.1 ≤ k j) ∧
      jumpClockStepMeasure (Fin N × Fin M)
          {w | 0 < u.val ((biasedProcess N M hM α β).stepMark u w).1
            ((biasedProcess N M hM α β).stepMark u w).2} =
        ENNReal.ofReal
          ((∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ))) /
            ((∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k j : ℝ))) +
              ((M : ℝ) + ((M : ℝ) - 1) * ∑ j ∈ Finset.univ.erase (0 : Fin N),
                Real.exp (-β * gammaParam M α * (k j : ℝ))))) := by
  classical
  rcases mem_biasedHatLadderSet_iff.mp hu with ⟨_, hk, hinj, ⟨a₀, ha₀⟩, hother⟩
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
  refine ⟨k, hk0, fun j ↦ hk_ge j.1 j rfl,
    biased_stepPosProb_eq_of_rowSpec hM hα β u o σ k hk0
      (fun j hj ↦ (Nat.pos_of_ne_zero fun hz ↦ hj (Fin.ext (by simp [hz]))).trans_le
        (hk_ge j.1 j rfl))
      (fun j ↦ hkn (σ j)) hother⟩

/-- Lower bound on the single-step probability of choosing a strictly positive entry from
`\hat{\mathcal{L}}_\alpha`. -/
theorem biasedHatLadder_pos_stepProb_ge {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hβ : 0 ≤ β) {u : BiasedState N M α}
    (hu : u.val ∈ totalBiasedHatLadderSet N M α) :
    ENNReal.ofReal (Real.exp (β * ((N : ℝ) - 1)) /
        (Real.exp (β * ((N : ℝ) - 1)) + (M : ℝ) * (N : ℝ))) ≤
      jumpClockStepMeasure (Fin N × Fin M)
        {w | 0 < u.val ((biasedProcess N M hM α β).stepMark u w).1
          ((biasedProcess N M hM α β).stepMark u w).2} := by
  classical
  let P := biasedProcess N M hM α β; obtain ⟨o, ho⟩ := mem_totalBiasedHatLadderSet_iff.mp hu
  rcases mem_biasedHatLadderSet_iff.mp ho with ⟨_, hk, hinj, _, _⟩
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
      simp only [P, biasedProcess_rate, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      linarith [mul_le_mul_of_nonneg_left hval_ge hβ,
        mul_nonpos_of_nonneg_of_nonpos hβ (not_lt.mp hnot)]
  refine le_trans (le_of_eq ?_) hprob
  congr 1; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    show Real.exp (-β * ((N : ℝ) - 1)) = (Real.exp (β * ((N : ℝ) - 1)))⁻¹ by
      rw [← Real.exp_neg]; ring_nf]
  push_cast; field_simp [(Real.exp_pos (β * ((N : ℝ) - 1))).ne']

/-- Biased analogue of Remark 5 (Appendix C): for
`3 ≤ N`, `2 ≤ M`, `α < 1 / (M - 1)`, `β ≥ 0`, any `\hat{l} ∈ \hat{\mathcal{L}}_\alpha`, and any
`l ∈ \mathcal{L}_\alpha`, choosing a strictly positive entry satisfies
`P(U_0^{\alpha,\hat{l}}(A_1^\alpha, O_1^\alpha) > 0) ≥`
`P(U_0^{\alpha,l}(A_1^\alpha, O_1^\alpha) > 0) ≥ \eta`. -/
theorem remark_biased_hatladder {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) {lhat l : BiasedState N M α}
    (hlhat : lhat.val ∈ totalBiasedHatLadderSet N M α)
    (hl : l.val ∈ totalBiasedLadderSet N M α) :
    ENNReal.ofReal (hatLadderEta N M β) ≤
        jumpClockStepMeasure (Fin N × Fin M)
          {w | 0 < l.val ((biasedProcess N M hM α β).stepMark l w).1
            ((biasedProcess N M hM α β).stepMark l w).2} ∧
      jumpClockStepMeasure (Fin N × Fin M)
          {w | 0 < l.val ((biasedProcess N M hM α β).stepMark l w).1
            ((biasedProcess N M hM α β).stepMark l w).2} ≤
        jumpClockStepMeasure (Fin N × Fin M)
          {w | 0 < lhat.val ((biasedProcess N M hM α β).stepMark lhat w).1
            ((biasedProcess N M hM α β).stepMark lhat w).2} := by
  have hN1 : 1 ≤ N := by omega
  have hMsub := m_sub_one_pos_be hM
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  obtain ⟨o', ho'⟩ := mem_totalBiasedHatLadderSet_iff.mp hlhat
  obtain ⟨o, ho⟩ := mem_totalBiasedLadderSet_iff.mp hl
  obtain ⟨k_hat, _, hk_ge, hprob_hat⟩ := biased_stepPosProb_eq_of_hatLadder hM hα β ho'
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
      {w | 0 < l.val ((biasedProcess N M hM α β).stepMark l w).1
        ((biasedProcess N M hM α β).stepMark l w).2} =
      ENNReal.ofReal
        ((∑ j ∈ Finset.Ico 1 N, Real.exp (β * (j : ℝ))) /
          ((∑ j ∈ Finset.Ico 1 N, Real.exp (β * (j : ℝ))) +
            ((M : ℝ) + ((M : ℝ) - 1) * ∑ j ∈ Finset.Ico 1 N,
              Real.exp (-β * gammaParam M α * (j : ℝ))))) := by
    rcases mem_biasedLadderSet_iff.mp ho with ⟨_, ⟨f, hf⟩, hother⟩
    have hrow := biased_stepPosProb_eq_of_rowSpec hM hα β l o f.symm Fin.val (by simp)
      (fun j hj ↦ Nat.pos_of_ne_zero fun hz ↦ hj (Fin.ext (by simp [hz])))
      (fun j ↦ by simp [hf]) hother
    rw [hfin_ico (fun n ↦ Real.exp (β * (n : ℝ))),
      hfin_ico (fun n ↦ Real.exp (-β * gammaParam M α * (n : ℝ)))] at hrow
    exact hrow
  let A_l : ℝ := ∑ j ∈ Finset.Ico 1 N, Real.exp (β * (j : ℝ))
  let B_l : ℝ := (M : ℝ) + ((M : ℝ) - 1) *
    ∑ j ∈ Finset.Ico 1 N, Real.exp (-β * gammaParam M α * (j : ℝ))
  let A_h : ℝ := ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (β * (k_hat j : ℝ))
  let B_h : ℝ := (M : ℝ) + ((M : ℝ) - 1) *
    ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (-β * gammaParam M α * (k_hat j : ℝ))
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
        Real.exp (-β * gammaParam M α * (j.1 : ℝ)) by dsimp [B_l]; rw [← hfin_ico]]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      Real.exp_le_exp.mpr (by
        have hjk : (j.1 : ℝ) ≤ (k_hat j : ℝ) := by exact_mod_cast hk_ge j
        have hβγ : 0 ≤ β * gammaParam M α := mul_nonneg hβ hγ.le
        nlinarith)) hMsub.le)
  have hBl_mn : B_l ≤ 1 + (M : ℝ) * (N : ℝ) := by
    have hsum_le : ∑ j ∈ Finset.Ico 1 N, Real.exp (-β * gammaParam M α * (j : ℝ)) ≤
        ((N : ℝ) - 1) := by
      calc ∑ j ∈ Finset.Ico 1 N, Real.exp (-β * gammaParam M α * (j : ℝ))
          ≤ ∑ _ ∈ Finset.Ico 1 N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
            Real.exp_le_one_iff.mpr (by
              have hβγ : 0 ≤ β * gammaParam M α := mul_nonneg hβ hγ.le
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
              nlinarith)
        _ = (N : ℝ) - 1 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
              Nat.cast_sub hN1, Nat.cast_one]
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [show B_l ≤ (M : ℝ) + ((M : ℝ) - 1) * ((N : ℝ) - 1) by dsimp [B_l]; gcongr]
  have heta_eq : hatLadderEta N M β = A_l / (A_l + (1 + (M : ℝ) * (N : ℝ))) := by
    have hsplit : ∑ j ∈ Finset.range N, Real.exp (β * (j : ℝ)) = 1 + A_l := by
      have h2 : Finset.Ico 1 N = (Finset.range N).erase 0 := by ext n; simp; omega
      rw [← Finset.add_sum_erase (Finset.range N) _ (Finset.mem_range.mpr hN1), ← h2]; simp [A_l]
    rw [hatLadderEta_def, hsplit]; congr 1; ring
  rw [hl_exact, hprob_hat, heta_eq]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hBl_mn, hA_pos]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hA_le, hB_le, hA_pos]

/-- Proposition 26: for `3 ≤ N`, `2 ≤ M`, and `0 < α < 1 / (M - 1)`, there
exists `C_tilde > 0` (depending only on `M, N, α`) such that for all `β > 0` and all
`u ∉ \hat{\mathcal{L}}_\alpha`, `\tilde{\mu}^{\alpha,\beta}(u) ≤ C_tilde e^{-\beta(N-1)}`. -/
theorem theo2prop1_2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) :
    ∃ C_tilde : ℝ, 0 < C_tilde ∧ ∀ {β : ℝ} (hβ : 0 < β), ∀ {u : BiasedState N M α},
      u.val ∉ totalBiasedHatLadderSet N M α →
      (biasedEmbeddedInvariant hN hM hα0 hα hβ.le).real {u} ≤
        C_tilde * Real.exp (-β * ((N : ℝ) - 1)) := by
  let K₀ := biasedHorizon M N α
  let γ := gammaParam M α
  have hγ : 0 < γ := gammaParam_pos_of_lt hα
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNM_ge2 : (2 : ℝ) ≤ (N : ℝ) * (M : ℝ) := by nlinarith
  have hNM_pos : (0 : ℝ) < (N : ℝ) * (M : ℝ) := by linarith
  let C_tilde : ℝ := max ((N * M : ℝ) ^ (K₀ + 1))
    (Real.exp ((2 / γ) * Real.log ((N : ℝ) * (M : ℝ)) * ((N : ℝ) - 1)))
  refine ⟨C_tilde, lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _), fun {β} hβ {u} hu ↦ ?_⟩
  let μ := biasedEmbeddedInvariant hN hM hα0 hα hβ.le
  let P := biasedProcess N M hM α β
  by_cases hβ_small : β < (2 / γ) * Real.log ((N : ℝ) * (M : ℝ))
  · have hexp_le : Real.exp (β * ((N : ℝ) - 1)) ≤ C_tilde :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
    refine (@measureReal_le_one _ _ μ _ {u}).trans ?_
    rw [show -β * ((N : ℝ) - 1) = -(β * ((N : ℝ) - 1)) by ring, Real.exp_neg,
      ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
    exact hexp_le
  · push Not at hβ_small
    have hinv_le_zeta : ((N : ℝ) * (M : ℝ))⁻¹ ≤ zetaAlphaBeta N M α β := by
      have hMN_le_exp : (M : ℝ) * (N : ℝ) ≤ Real.exp ((β / 2) * γ) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (M : ℝ) * N)]
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_right hβ_small (div_pos hγ two_pos).le
        have hlhs : (2 / γ) * Real.log ((N : ℝ) * (M : ℝ)) * (γ / 2) =
            Real.log ((M : ℝ) * (N : ℝ)) := by
          rw [mul_comm (N : ℝ) (M : ℝ)]; field_simp [hγ.ne']
        have hrhs : β * (γ / 2) = (β / 2) * γ := by ring
        linarith
      have hhalf : (2 : ℝ)⁻¹ ≤ zetaAlphaBeta N M α β := by
        rw [zetaAlphaBeta_def, le_div_iff₀ (by positivity)]
        change _ ≤ Real.exp ((β / 2) * γ) at hMN_le_exp
        change (2 : ℝ)⁻¹ * (Real.exp ((β / 2) * γ) + (M : ℝ) * (N : ℝ)) ≤ Real.exp ((β / 2) * γ)
        linarith
      exact (inv_anti₀ two_pos hNM_ge2).trans hhalf
    let η' : ℝ := Real.exp (β * ((N : ℝ) - 1)) /
      (Real.exp (β * ((N : ℝ) - 1)) + (M : ℝ) * (N : ℝ))
    have hη'_lt1 : η' < 1 := by dsimp [η']; rw [div_lt_one (by positivity)]; linarith
    have hkac := kac_notMem_invariant_le P (biasedEmbeddedInvariant_invariant hN hM hα0 hα hβ.le)
      (one_le_biasedHorizon M N α) (L := biasedSet (totalBiasedLadderSet N M α))
      (H := biasedSet (totalBiasedHatLadderSet N M α))
      (fun s hs ↦ let ⟨o, ho⟩ := mem_totalBiasedLadderSet_iff.mp (mem_biasedSet_iff.mp hs)
        mem_biasedSet_iff.mpr (mem_totalBiasedHatLadderSet_iff.mpr
          ⟨o, biasedLadderSet_subset_biasedHatLadderSet N M α o ho⟩))
      (fun s i ↦ IsNearGreedyPair α s.val i) (fun s i ↦ 0 < s.val i.1 i.2)
      (zetaAlphaBeta_pos N M α β) (by positivity) hη'_lt1
      (fun v ↦ (prop4_2 hM hα hβ.le v K₀).trans_eq <|
        congrArg (markJumpClockMeasure (Fin N × Fin M)) <| by
          ext ω; simp only [Set.mem_iInter, Finset.mem_range, mem_nearGreedyEvent_iff,
            Set.mem_ofPred_eq, P, K₀])
      (fun v ω hω ↦ mem_biasedSet_iff.mpr (prop3_2 (by omega : 2 ≤ N) hM hα0 hα β v fun j hj ↦
        mem_nearGreedyEvent_iff.mpr (hω j hj)))
      (fun s hs i hi ↦ by
        obtain ⟨o, ho⟩ := mem_totalBiasedLadderSet_iff.mp (mem_biasedSet_iff.mp hs)
        dsimp only [P]; rw [mem_biasedSet_iff, biasedProcess_step, val_biasedStep]
        exact mem_totalBiasedLadderSet_iff.mpr
          ⟨o, biasedLadder_nearGreedy_closed (by omega) hM hα0.le hα ho hi⟩)
      (fun s hs i hi ↦ by
        dsimp only [P]; rw [mem_biasedSet_iff, biasedProcess_step, val_biasedStep]
        exact biasedHatLadder_pos_closed hM hα (mem_biasedSet_iff.mp hs) hi)
      (fun s hs ↦ biasedHatLadder_pos_stepProb_ge hN hM hβ.le (mem_biasedSet_iff.mp hs))
      (mt mem_biasedSet_iff.mp hu)
    have h1_sub_η' : 1 - η' ≤ (M : ℝ) * (N : ℝ) * Real.exp (-β * ((N : ℝ) - 1)) := by
      have hden_pos : 0 < Real.exp (β * ((N : ℝ) - 1)) + (M : ℝ) * (N : ℝ) := by positivity
      rw [show 1 - η' = ((M : ℝ) * (N : ℝ)) /
          (Real.exp (β * ((N : ℝ) - 1)) + (M : ℝ) * (N : ℝ)) by
          dsimp [η']; field_simp [hden_pos.ne']; ring,
        show -β * ((N : ℝ) - 1) = -(β * ((N : ℝ) - 1)) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (by linarith)
    have hpow_le : (zetaAlphaBeta N M α β ^ K₀)⁻¹ ≤ (N * M : ℝ) ^ K₀ := by
      rw [← inv_pow]
      have h1 := inv_anti₀ (inv_pos.mpr hNM_pos) hinv_le_zeta; rw [inv_inv] at h1
      exact pow_le_pow_left₀ (inv_nonneg.mpr (zetaAlphaBeta_pos N M α β).le) h1 K₀
    have hbound : μ.real {u} ≤ ((N * M : ℝ) ^ (K₀ + 1)) * Real.exp (-β * ((N : ℝ) - 1)) := calc
      μ.real {u} ≤ (1 - η') / zetaAlphaBeta N M α β ^ K₀ := hkac
      _ = (1 - η') * (zetaAlphaBeta N M α β ^ K₀)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((M : ℝ) * (N : ℝ) * Real.exp (-β * ((N : ℝ) - 1))) * ((N * M : ℝ) ^ K₀) :=
        mul_le_mul h1_sub_η' hpow_le
          (inv_nonneg.mpr (pow_nonneg (zetaAlphaBeta_pos N M α β).le K₀))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N)) (Real.exp_pos _).le)
      _ = ((N * M : ℝ) ^ (K₀ + 1)) * Real.exp (-β * ((N : ℝ) - 1)) := by rw [pow_succ']; ring
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end Papers.arxiv_2607_19651
