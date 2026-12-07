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

public import Papers.arxiv_2607_19651.ExitSandwich
public import Papers.arxiv_2607_19651.UnbiasedExistence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbiased Exit Calibration, `prop:evamonm`, and `theo3lemm1`

This module formalizes Remark 6 and the first half of Section 5.3
in Penafiel and Laxa (`arXiv:2607.19651v1`) for the unbiased social network process:
- `theo2rem1` (Remark 6): fast hitting of `\mathcal{L}^o` prior to
  `\mathcal{C}^{-o}` uniformly from `u ∈ \mathcal{C}^o`.
- `unbiased_ae_explosionTime_eq_top` and `unbiased_hittingTime_tail_tendsto_zero`: almost-sure
  non-explosivity and finite hitting time of `\mathcal{C}^{-o}`.
- `cBeta`, `cBeta_pos`, `cBeta_spec_all`: the calibrated time scale `c_\beta > 0`.
- `prop_evamonm` (Proposition 12): basin-sandwich exponential exit
  approximation.
- `theo3lemm1` (Lemma 13): uniform `2 * \beta` ladder hitting bound.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

private theorem m_sub_one_pos_ueb {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

private theorem one_div_sub_pos_ueb {M : ℕ} (hM : 2 ≤ M) : 0 < 1 / ((M : ℝ) - 1) :=
  div_pos zero_lt_one (m_sub_one_pos_ueb hM)

private theorem unbiased_stateAtStep_succ_ueb {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M)) (k : ℕ) :
    ((unbiasedProcess N M hM β).stateAtStep u ω (k + 1)).val =
      piOp ((unbiasedProcess N M hM β).markAtStep u ω k).1
        ((unbiasedProcess N M hM β).markAtStep u ω k).2
        ((unbiasedProcess N M hM β).stateAtStep u ω k).val := by
  rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply,
    unbiasedProcess_step, val_unbiasedStep]

/-! ### Remark 6 -/

private theorem unbiased_consensus_greedy_step_ueb {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {v : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hv : v ∈ consensusSet N M o)
    {a : Fin N} {p : Fin M} (hg : IsGreedyPair v (a, p)) :
    p = o ∧ piOp a p v ∈ consensusSet N M o := by
  rcases mem_consensusSet_iff.mp hv with ⟨hvS, hvne, hpos, hneg⟩
  have hmax_pos : 0 < maxEntry v := by
    by_contra hle; push Not at hle; apply hvne; ext b q
    exact (Finset.sum_eq_zero_iff_of_nonpos fun r _ ↦ (le_maxEntry v b r).trans hle).mp
      ((mem_unbiasedStateSpace_iff.mp hvS).2.2 b) q (mem_univ q)
  have hpo : p = o := by by_contra hne; linarith [isGreedyPair_iff.mp hg, hneg a p hne]
  refine ⟨hpo, ?_⟩; subst hpo
  obtain ⟨b₀, hb₀⟩ := exists_ne_fin hN a
  have hv'ne : piOp a p v ≠ 0 := fun h0 ↦ by
    have he := congrArg (fun m ↦ m b₀ p) h0
    simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb₀, ite_true,
      Matrix.zero_apply] at he; linarith [hpos b₀]
  have hpos_M := one_div_sub_pos_ueb hM
  refine mem_consensusSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM hvS a p, hv'ne,
    fun b ↦ by simp only [piOp_apply]; split_ifs <;> linarith [hpos b], fun b q hqp ↦ ?_⟩
  simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
  split_ifs <;> linarith [hneg b q hqp]

private theorem unbiased_consensus_stay_and_ladder {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) (β : ℝ) (u : UnbiasedState N M) (ω : JumpClockSpace (Fin N × Fin M))
    (o : Fin M) (hu : u.val ∈ consensusSet N M o) (hω : ∀ j < N, ω ∈ greedyEvent hM β u j) :
    (∀ j ≤ N, ((unbiasedProcess N M hM β).stateAtStep u ω j).val ∈ consensusSet N M o) ∧
      ((unbiasedProcess N M hM β).stateAtStep u ω N).val ∈ ladderSet N M o := by
  let P := unbiasedProcess N M hM β; let S := fun k ↦ (P.stateAtStep u ω k).val
  let A := fun k ↦ (P.markAtStep u ω k).1; let O := fun k ↦ (P.markAtStep u ω k).2
  have hS_succ (k) : S (k + 1) = piOp (A k) (O k) (S k) := unbiased_stateAtStep_succ_ueb hM β u ω k
  have hMpos := one_div_sub_pos_ueb hM; have hMne := (m_sub_one_pos_ueb hM).ne'
  have hstep : ∀ t ≤ N, S t ∈ consensusSet N M o ∧
      (∀ j < t, O j = o) ∧ (∀ i j, i < j → j < t → A i ≠ A j) := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ ⟨by simpa [S] using hu, fun _ hj ↦ by omega, fun _ _ _ hj ↦ by omega⟩
    | succ t ih =>
      intro ht; obtain ⟨hcons, hop, hinj⟩ := ih (by omega)
      obtain ⟨ht_o, hcons'⟩ :=
        unbiased_consensus_greedy_step_ueb hN hM hcons (mem_greedyEvent_iff.mp (hω t (by omega)))
      refine ⟨by rw [hS_succ]; exact hcons', fun j hj ↦ ?_, fun i j hij hj ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exacts [hop j hlt, ht_o]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjt
        · exact hinj i j hij hlt
        · rw [hjt] at hij ⊢; intro heq
          have ⟨b, hb⟩ : ∃ b : Fin N, b ∉ (Finset.range t).image A := by
            by_contra hall; push Not at hall
            have hc := (Finset.card_le_card (Finset.univ_subset_iff.mpr
              (Finset.eq_univ_iff_forall.mpr hall))).trans
              (Finset.card_image_le.trans (Finset.card_range t).le)
            simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
          have hval_b : ∀ d ≤ t, S d b o = u.val b o + (d : ℝ) := fun d ↦ by
            induction d with
            | zero => intro _; simp [S]
            | succ d ihd =>
              intro hd; have hnb : A d ≠ b := fun h ↦ hb (Finset.mem_image.mpr
                ⟨d, Finset.mem_range.mpr (by omega), h⟩)
              rw [hS_succ, piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnb.symm,
                ite_eq_left_iff.mpr fun h ↦ absurd (hop d (by omega)).symm h, ihd (by omega)]
              push_cast; ring
          have hb_ge : (t : ℝ) ≤ S t b o := by
            rw [hval_b t le_rfl]; linarith [(mem_consensusSet_iff.mp hu).2.2.1 b]
          have hle_a : ∀ (d : ℕ) (p : Fin M), S (i + 1 + d) (A t) p ≤ (d : ℝ) := fun d ↦ by
            induction d with
            | zero => intro p; rw [add_zero, hS_succ, piOp_apply,
                ite_eq_left_iff.mpr fun h ↦ absurd heq.symm h]; norm_num
            | succ d ihd =>
              intro p; rw [← Nat.add_assoc, hS_succ, piOp_apply]
              split_ifs <;> have := ihd p <;> push_cast <;> linarith [hMpos]
          have ha_lt : S t (A t) (O t) < (t : ℝ) := by
            have h1 := hle_a (t - (i + 1)) (O t)
            rw [show i + 1 + (t - (i + 1)) = t by omega] at h1
            exact h1.trans_lt (by exact_mod_cast (by omega : t - (i + 1) < t))
          have hmax := isGreedyPair_iff.mp (mem_greedyEvent_iff.mp (hω t (by omega)))
          linarith [le_maxEntry (S t) b o]
  refine ⟨fun j hj ↦ (hstep j hj).1, ?_⟩; obtain ⟨hcons_N, hop_N, hinj_N⟩ := hstep N le_rfl
  let A_fin : Fin N → Fin N := fun j ↦ A j.1
  have hinj_fin : Function.Injective A_fin := fun x y hxy ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    exacts [hinj_N x.1 y.1 hlt y.2 hxy, hinj_N y.1 x.1 hlt x.2 hxy.symm]
  let e : Fin N ≃ Fin N := Equiv.ofBijective A_fin
    ((Fintype.bijective_iff_injective_and_card A_fin).mpr ⟨hinj_fin, rfl⟩)
  have hcol : ∀ b : Fin N, ∀ d : ℕ, (e.symm b).1 + 1 + d ≤ N →
      S ((e.symm b).1 + 1 + d) b o = (d : ℝ) ∧
      (∀ p : Fin M, p ≠ o → S ((e.symm b).1 + 1 + d) b p = -(d : ℝ) / ((M : ℝ) - 1)) := by
    intro b d; induction d with
    | zero =>
      intro _; have hAb : A (e.symm b).1 = b := e.apply_symm_apply b
      have hz : ∀ q : Fin M, S ((e.symm b).1 + 1) b q = 0 := fun q ↦ by
        rw [hS_succ, piOp_apply, hAb, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact ⟨by simpa using hz o, fun p _ ↦ by simpa using hz p⟩
    | succ d ih =>
      intro hd; obtain ⟨ih_o, ih_p⟩ := ih (by omega)
      have hne_b : A ((e.symm b).1 + 1 + d) ≠ b := fun heqm ↦ by
        have h1 : A_fin ⟨(e.symm b).1 + 1 + d, by omega⟩ = A_fin (e.symm b) :=
          heqm.trans (e.apply_symm_apply b).symm
        have hval := congrArg Fin.val (hinj_fin h1); dsimp at hval; omega
      have hop_d : O ((e.symm b).1 + 1 + d) = o := hop_N ((e.symm b).1 + 1 + d) (by omega)
      refine ⟨?_, fun p hpo ↦ ?_⟩
      · rw [show (e.symm b).1 + 1 + (d + 1) = ((e.symm b).1 + 1 + d) + 1 by omega,
          hS_succ, piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_b.symm,
          ite_eq_left_iff.mpr fun h ↦ absurd hop_d.symm h, ih_o]; push_cast; ring
      · have hp' : p ≠ O ((e.symm b).1 + 1 + d) := fun hc ↦ hpo (hc.trans hop_d)
        rw [show (e.symm b).1 + 1 + (d + 1) = ((e.symm b).1 + 1 + d) + 1 by omega, hS_succ,
          piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_b.symm,
          ite_eq_right_iff.mpr fun h ↦ absurd h hp', ih_p p hpo]
        push_cast; field_simp [hMne]; ring
  refine mem_ladderSet_iff.mpr ⟨(mem_consensusSet_iff.mp hcons_N).1,
    ⟨e.symm.trans Fin.revPerm, fun b ↦ ?_⟩, fun b p hpo ↦ ?_⟩
  · have hb := (hcol b (N - 1 - (e.symm b).1) (by omega)).1
    rw [show (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = N by omega] at hb
    change S N b o = _; rw [hb]; simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have hltN : (e.symm b).1 < N := (e.symm b).2; congr 1; omega
  · obtain ⟨hb_o, hb_p⟩ := hcol b (N - 1 - (e.symm b).1) (by omega)
    rw [show (e.symm b).1 + 1 + (N - 1 - (e.symm b).1) = N by omega] at hb_o hb_p
    change S N b p = -S N b o / ((M : ℝ) - 1); rw [hb_p p hpo, hb_o]

/-- Remark 6: for any fixed opinion `o : Fin M` and `δ > 0`, starting from any
state `u ∈ \mathcal{C}^o`, the process hits `\mathcal{L}^o` before both
`e^{-\beta/(M-1)(1-\delta)}` and `\mathcal{C}^{-o}` with probability tending to `1` uniformly in
`u ∈ \mathcal{C}^o` as `\beta \to +\infty`. -/
theorem theo2rem1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M) (o : Fin M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ u : UnbiasedState N M, u.val ∈ consensusSet N M o →
      1 - ε ≤ (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | (unbiasedProcess N M hM β).hittingTime u (unbiasedSet (ladderSet N M o)) ω <
          min (ENNReal.ofReal (Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))))
            ((unbiasedProcess N M hM β).hittingTime
              u (unbiasedSet (otherConsensusSet N M o)) ω)} := by
  intro ε hε
  have hsum_tend : Filter.Tendsto (fun β : ℝ ↦ (1 - zetaBeta N M β ^ N) +
      (N : ℝ) * Real.exp (-Real.exp (β / ((M : ℝ) - 1)) *
        (Real.exp (-β / ((M : ℝ) - 1) * (1 - δ)) / (N : ℝ)))) Filter.atTop (nhds 0) :=
    (tendsto_pow_add_double_exp (one_div_sub_pos_ueb hM) hδ N (by omega : 0 < N)
      (zetaBeta_tendsto_one (N := N) hM)).congr fun β ↦ by
        rw [show β * (1 / ((M : ℝ) - 1)) = β / ((M : ℝ) - 1) by ring,
          show -β * (1 / ((M : ℝ) - 1)) * (1 - δ) = -β / ((M : ℝ) - 1) * (1 - δ) by ring]
  obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp (hsum_tend.eventually (Iic_mem_nhds hε))
  refine ⟨max 0 β₁, fun β hβ u hu ↦ ?_⟩
  have hβ0 : 0 ≤ β := (le_max_left 0 β₁).trans hβ
  let P := unbiasedProcess N M hM β; let t : ℝ := Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))
  let E := {ω : JumpClockSpace (Fin N × Fin M) |
    P.hittingTime u (unbiasedSet (ladderSet N M o)) ω <
      min (ENNReal.ofReal t) (P.hittingTime u (unbiasedSet (otherConsensusSet N M o)) ω)}
  let F := ⋂ j ∈ Finset.range N, greedyEvent hM β u j
  have hE_meas : MeasurableSet E := measurableSet_lt (P.measurable_hittingTime u _)
    (measurable_const.min (P.measurable_hittingTime u _))
  have hF_meas : MeasurableSet F := by
    rw [show F = ⋂ j ∈ Finset.range N,
        {ω | IsGreedyPair (P.stateAtStep u ω j).val (P.markAtStep u ω j)} by ext ω; simp [F, P]]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (P.isPrefixMeasurableSet_step_mark_pred u j (fun s i ↦ IsGreedyPair s.val i)).measurableSet
  have hsub : F ∩ {ω | P.jumpTime u ω N < t} ∩
      {ω | (∀ m : ℕ, 0 < P.holdAtStep u ω m) ∧ P.explosionTime u ω = ⊤} ⊆ E := by
    rintro ω ⟨⟨hFω, hjt⟩, hpos, hexp⟩
    obtain ⟨hstay, hladder⟩ := unbiased_consensus_stay_and_ladder (by omega : 2 ≤ N) hM β u ω o hu
      fun j hj ↦ (Set.mem_iInter.mp ((Set.mem_iInter.mp hFω) j)) (Finset.mem_range.mpr hj)
    have hhit_L : P.hittingTime u (unbiasedSet (ladderSet N M o)) ω ≤
        ENNReal.ofReal (P.jumpTime u ω N) := P.hittingTime_apply _ _ _ ▸
      sInf_le ⟨P.jumpTime u ω N, ⟨P.jumpTime_nonneg u ω N, by
        rw [P.processAt_eq_of_jumpTime_le_lt u ω le_rfl
          (by rw [P.jumpTime_succ]; linarith [hpos N])]
        exact mem_unbiasedSet_iff.mpr hladder⟩, rfl⟩
    have hlt_C : ENNReal.ofReal (P.jumpTime u ω N) <
        P.hittingTime u (unbiasedSet (otherConsensusSet N M o)) ω :=
      (P.ofReal_lt_hittingTime_iff_of_pos u _ (P.jumpTime_nonneg u ω N) hpos hexp).mpr
        ⟨N, by rw [P.jumpTime_succ]; linarith [hpos N], fun k hk hother ↦
          Set.disjoint_left.mp (consensusSet_disjoint_otherConsensusSet N M o)
            (hstay k hk) (mem_unbiasedSet_iff.mp hother)⟩
    exact lt_min (hhit_L.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hjt))
      (hhit_L.trans_lt hlt_C)
  have hcompl_sub : Eᶜ ⊆ Fᶜ ∪ {ω | ∀ j < N, Real.exp (β / ((M : ℝ) - 1)) ≤
        P.totalRate (P.stateAtStep u ω j) ∧ t ≤ P.jumpTime u ω N} ∪
      {ω | (∀ m : ℕ, 0 < P.holdAtStep u ω m) ∧ P.explosionTime u ω = ⊤}ᶜ := fun ω hω ↦ by
    by_cases hgood : (∀ m : ℕ, 0 < P.holdAtStep u ω m) ∧ P.explosionTime u ω = ⊤
    · by_cases hFω : ω ∈ F
      · refine Or.inl (Or.inr fun j hj ↦ ⟨?_, by
          by_contra hlt; push Not at hlt; exact hω (hsub ⟨⟨hFω, hlt⟩, hgood⟩)⟩)
        have hcons := (unbiased_consensus_stay_and_ladder (by omega : 2 ≤ N) hM β u ω o hu
          fun k hk ↦ (Set.mem_iInter.mp ((Set.mem_iInter.mp hFω) k))
            (Finset.mem_range.mpr hk)).1 j hj.le
        exact unbiased_totalRate_ne_zero_ge hM hβ0 fun heq ↦
          (mem_consensusSet_iff.mp hcons).2.1 ((congrArg UnbiasedState.val heq).trans
            (val_unbiasedZero N M))
      · exact Or.inl (Or.inl (Set.mem_compl hFω))
    · exact Or.inr (Set.mem_compl hgood)
  have hgood_split : {ω : JumpClockSpace (Fin N × Fin M) | ∀ j < N,
        Real.exp (β / ((M : ℝ) - 1)) ≤ P.totalRate (P.stateAtStep u ω j) ∧
          t ≤ P.jumpTime u ω N} ⊆
      {ω | (∀ j < N, Real.exp (β / ((M : ℝ) - 1)) ≤ P.totalRate (P.stateAtStep u ω j)) ∧
          t < P.jumpTime u ω N} ∪ {ω | P.jumpTime u ω N = t} := fun ω hω ↦ by
    rcases eq_or_lt_of_le (hω 0 (by omega : 0 < N)).2 with heq | hlt
    exacts [Or.inr heq.symm, Or.inl ⟨fun j hj ↦ (hω j hj).1, hlt⟩]
  have hF_compl : markJumpClockMeasure (Fin N × Fin M) Fᶜ ≤
      ENNReal.ofReal (1 - zetaBeta N M β ^ N) := by
    rw [measure_compl hF_meas (measure_ne_top _ _), measure_univ,
      ENNReal.ofReal_sub 1 (pow_nonneg (zetaBeta_pos N M β).le N), ENNReal.ofReal_one]
    exact tsub_le_tsub_left (prop4 hM hβ0 u N) 1
  have hnull_good : markJumpClockMeasure (Fin N × Fin M)
      {ω | (∀ m : ℕ, 0 < P.holdAtStep u ω m) ∧ P.explosionTime u ω = ⊤}ᶜ = 0 := by
    rw [Set.compl_def, ← ae_iff]
    exact (P.ae_holdAtStep_pos u).and (theorem_1_nonexplosive hN hM hβ0 u)
  have hEc_le : markJumpClockMeasure (Fin N × Fin M) Eᶜ ≤
      ENNReal.ofReal ((1 - zetaBeta N M β ^ N) +
        (N : ℝ) * Real.exp (-Real.exp (β / ((M : ℝ) - 1)) * (t / (N : ℝ)))) := by
    have h1 := (measure_mono hcompl_sub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) hnull_good.le))
    have h2 := (measure_mono hgood_split).trans ((measure_union_le _ _).trans
      (add_le_add (P.markJumpClockMeasure_jumpTime_gt_of_forall_totalRate_ge u
        (by omega : 1 ≤ N) (Λ := Real.exp (β / ((M : ℝ) - 1))) (Real.exp_pos _).le)
        (P.markJumpClockMeasure_jumpTime_eq_zero u (by omega : 1 ≤ N) t).le))
    rw [add_zero] at h1 h2
    rw [ENNReal.ofReal_add (sub_nonneg.mpr (pow_le_one₀ (zetaBeta_pos N M β).le
      (zetaBeta_le_one N M β))) (by positivity)]
    exact h1.trans (add_le_add hF_compl h2)
  have hEc_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEc_le
  rw [ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr (pow_le_one₀
    (zetaBeta_pos N M β).le (zetaBeta_le_one N M β))) (by positivity))] at hEc_real
  have hEc_ε : (markJumpClockMeasure (Fin N × Fin M)).real Eᶜ ≤ ε :=
    hEc_real.trans (hβ₁ β ((le_max_right 0 β₁).trans hβ))
  rw [measureReal_compl hE_meas, probReal_univ] at hEc_ε; linarith

/-! ### Unbiased non-explosivity, `cBeta`, `prop_evamonm`, and `theo3lemm1` -/

private theorem unbiased_one_div_le_maxEntry_of_ne_zero {N M : ℕ} [NeZero N] [NeZero M]
    (hM : 2 ≤ M) {s : Matrix (Fin N) (Fin M) ℝ} (hs : s ∈ unbiasedStateSpace N M)
    (hs0 : s ≠ 0) : 1 / ((M : ℝ) - 1) ≤ maxEntry s := by
  have hmax_pos : 0 < maxEntry s := by
    by_contra hle; push Not at hle; apply hs0; ext b q
    exact (Finset.sum_eq_zero_iff_of_nonpos fun r _ ↦ (le_maxEntry s b r).trans hle).mp
      ((mem_unbiasedStateSpace_iff.mp hs).2.2 b) q (mem_univ q)
  obtain ⟨a₀, o₀, ha₀⟩ := exists_eq_maxEntry s
  obtain ⟨z, hz⟩ := unbiasedStateSpace_entry_eq_div hM hs a₀ o₀
  have hMsub := m_sub_one_pos_ueb hM
  have hz_pos : (0 : ℝ) < z := (div_pos_iff_of_pos_right hMsub).mp (hz ▸ ha₀.symm ▸ hmax_pos)
  have hz_int : (1 : ℤ) ≤ z := Int.add_one_le_of_lt (by exact_mod_cast hz_pos)
  rw [← ha₀, hz]; exact div_le_div_of_nonneg_right (by exact_mod_cast hz_int) hMsub.le

/-- Almost-sure non-explosivity of the unbiased social-pressure Markov jump process. -/
theorem unbiased_ae_explosionTime_eq_top {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (u : UnbiasedState N M) :
    ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
      (unbiasedProcess N M hM β).explosionTime u ω = ⊤ := by
  let P := unbiasedProcess N M hM β
  refine P.ae_explosionTime_eq_top_of_block_rate_le (K := N) (Nat.pos_of_ne_zero (NeZero.ne N))
    (Λ := Real.exp (|β| * (N : ℝ))) (Real.exp_pos _) u fun ω _ k ↦ ?_
  obtain ⟨n, hn, hrow⟩ := prop1 hM β (P.stateAtStep u ω (k * N)) (shiftJumpClock (k * N) ω)
  refine ⟨k * N + n, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
    rw [show (k + 1) * N = k * N + N by ring]; omega⟩, ?_⟩
  have hst := (P.stateAtStep_shiftJumpClock u (k * N) ω n).symm
  have hmk := (P.markAtStep_shiftJumpClock u (k * N) ω n).symm
  rw [Nat.add_comm] at hst hmk; simp only [P, unbiasedProcess_rate] at hst hmk ⊢; rw [hst, hmk]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_le_rowNorm _ _ _).trans hrow.le)
    (abs_nonneg β)

private theorem unbiased_hittingTime_unif_of_le {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {β β_max : ℝ} (hβ : 0 ≤ β) (hβ_max : β ≤ β_max) (o : Fin M) :
    let q₀ : ℝ := (1 / (1 + (M : ℝ) * (N : ℝ))) ^ N
    let q₁ : ℝ := Real.exp (-2 * β_max * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ))
    let q_G : ℝ := min 1 (q₀ * q₁ ^ N)
    let K_tot : ℕ := N + N
    let L_t : ℝ := (K_tot : ℝ) / (M : ℝ) * Real.log (2 * (K_tot : ℝ) / q_G)
    0 < L_t ∧ 0 < q_G / 2 ∧ q_G / 2 ≤ 1 / 2 ∧
      ∀ v : UnbiasedState N M, ENNReal.ofReal (q_G / 2) ≤
        markJumpClockMeasure (Fin N × Fin M)
          {ω | (unbiasedProcess N M hM β).hittingTime v
            (unbiasedSet (otherConsensusSet N M o)) ω ≤ ENNReal.ofReal L_t} := by
  let P := unbiasedProcess N M hM β
  obtain ⟨p, hp⟩ := exists_ne_fin hM o
  let ms : List (Fin N × Fin M) := List.ofFn (fun k : Fin N ↦ (k, p))
  have hms_len : ms.length = N := List.length_ofFn
  let B : ℕ → Set (UnbiasedState N M) := fun r ↦
    {v | (∀ a q, |v.val a q| ≤ ((M * N : ℕ) : ℝ) + (r : ℝ)) ∧
      ∀ a : Fin N, a.1 < r → v.val a p = (r : ℝ) - 1 - (a.1 : ℝ) ∧
        ∀ q : Fin M, q ≠ p → v.val a q = -((r : ℝ) - 1 - (a.1 : ℝ)) / ((M : ℝ) - 1)}
  let F : UnbiasedState N M → Set (JumpClockSpace (Fin N × Fin M)) := fun v ↦
    ⋂ j ∈ Finset.range N, greedyEvent hM β v j
  let q₀ : ℝ := (1 / (1 + (M : ℝ) * (N : ℝ))) ^ N
  let q₁ : ℝ := Real.exp (-2 * β_max * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ))
  have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₁_pos : 0 < q₁ := by positivity
  have hF_pre : ∀ v, IsPrefixMeasurableSet N (F v) := fun v ↦
    isPrefixMeasurableSet_biInter _ fun j hj ↦ by
      rw [greedyEvent_def]; exact (P.isPrefixMeasurableSet_step_mark_pred v j
        (fun s i ↦ IsGreedyPair s.val i)).mono_le (Finset.mem_range.mp hj)
  have hF_prob : ∀ v, ENNReal.ofReal q₀ ≤ markJumpClockMeasure (Fin N × Fin M) (F v) := fun v ↦ by
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ N)).trans
      (prop4 hM hβ v N)
    rw [zetaBeta_def, div_le_div_iff₀ (by positivity) (by positivity)]
    have hexp_ge1 : 1 ≤ Real.exp (β / ((M : ℝ) - 1)) :=
      Real.one_le_exp (div_nonneg hβ (m_sub_one_pos_ueb hM).le)
    nlinarith [hMN_pos]
  have hF_mem : ∀ v ω, ω ∈ F v → P.stateAtStep v ω N ∈ B 0 := fun v ω hω ↦ by
    refine ⟨fun a q ↦ ?_, fun a ha ↦ by omega⟩
    have h2 := prop2 hM β v (fun j hj ↦ Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr hj)) a q
    have hN_le : (N : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ M))
    rw [Nat.cast_zero, add_zero]; exact abs_le.mpr ⟨h2.1.le, h2.2.le.trans hN_le⟩
  have hms_step : ∀ k hk, ∀ s ∈ B k,
      P.step ms[k] s ∈ B (k + 1) ∧ q₁ ≤ P.rate s ms[k] / P.totalRate s := by
    intro k hk s ⟨hbd, hrow⟩; have hkN : k < N := hk.trans_eq hms_len
    rw [show ms[k] = (⟨k, hkN⟩, p) by simp [ms]]
    have hMsub := m_sub_one_pos_ueb hM
    have h1_le : 1 / ((M : ℝ) - 1) ≤ 1 := div_le_one_of_le₀
      (by linarith [show (2 : ℝ) ≤ M from by exact_mod_cast hM]) hMsub.le
    refine ⟨⟨fun a q ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
    · simp only [P, unbiasedProcess_step, val_unbiasedStep, piOp_apply]
      have hb := abs_le.mp (hbd a q); rw [Nat.cast_mul] at hb
      have h0_le : 0 ≤ 1 / ((M : ℝ) - 1) := div_nonneg zero_le_one hMsub.le
      split_ifs
      · rw [abs_zero]; positivity
      all_goals push_cast; exact abs_le.mpr ⟨by linarith only [hb.1, h1_le],
        by linarith only [hb.2, h0_le]⟩
    · simp only [P, unbiasedProcess_step, val_unbiasedStep, piOp_apply]
      by_cases hka : a = ⟨k, hkN⟩
      · subst hka; refine ⟨by simp only [ite_true]; push_cast; ring, fun q hqp ↦ by simp⟩
      · obtain ⟨hp_eq, hq_eq⟩ := hrow a (by have : a.1 ≠ k := fun h ↦ hka (Fin.ext h); omega)
        refine ⟨?_, fun q hqp ↦ ?_⟩
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hka, ite_true]
          rw [hp_eq]; push_cast; ring
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hka,
            ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
          rw [hq_eq q hqp]; push_cast; field_simp [hMsub.ne']; ring
    · have hMN_k : ((M * N : ℕ) : ℝ) + (k : ℝ) ≤ ((M : ℝ) + 1) * (N : ℝ) := by
        rw [Nat.cast_mul]; linarith [show (k : ℝ) ≤ N from by exact_mod_cast hkN.le]
      have htot_le : P.totalRate s ≤
          (M : ℝ) * (N : ℝ) * Real.exp (2 * β * (((M : ℝ) + 1) * (N : ℝ))) *
            P.rate s (⟨k, hkN⟩, p) := by
        rw [unbiasedProcess_totalRate]
        refine (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun b _ ↦
          show Real.exp (β * s.val b q) ≤
              Real.exp (2 * β * (((M : ℝ) + 1) * (N : ℝ))) * P.rate s (⟨k, hkN⟩, p) by
            simp only [P, unbiasedProcess_rate, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have h1 := (abs_le.mp ((hbd b q).trans hMN_k)).2
            have h2 := (abs_le.mp ((hbd ⟨k, hkN⟩ p).trans hMN_k)).1
            nlinarith [show s.val b q - s.val ⟨k, hkN⟩ p ≤
              2 * (((M : ℝ) + 1) * (N : ℝ)) by linarith]).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hq₁_le : q₁ ≤ Real.exp (-2 * β * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ)) := by
        dsimp only [q₁]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hMN_pos.le
        nlinarith [hβ_max, hMN_pos]
      refine hq₁_le.trans ((le_div_iff₀ (P.totalRate_pos s)).mpr ?_)
      calc (Real.exp (-2 * β * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ))) *
            P.totalRate s
          ≤ (Real.exp (-2 * β * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ))) *
              ((M : ℝ) * (N : ℝ) * Real.exp (2 * β * (((M : ℝ) + 1) * (N : ℝ))) *
                P.rate s (⟨k, hkN⟩, p)) := mul_le_mul_of_nonneg_left htot_le (by positivity)
        _ = P.rate s (⟨k, hkN⟩, p) := by
            rw [show -2 * β * (((M : ℝ) + 1) * (N : ℝ)) =
                -(2 * β * (((M : ℝ) + 1) * (N : ℝ))) by ring, Real.exp_neg]
            field_simp [hMN_pos.ne', (Real.exp_pos _).ne']
  have hB_hit : B ms.length ⊆ unbiasedSet (otherConsensusSet N M o) := fun s ⟨_, hrow⟩ ↦ by
    rw [mem_unbiasedSet_iff, mem_otherConsensusSet_iff]
    refine ⟨p, hp, ladderSet_subset_consensusSet hN hM p (mem_ladderSet_iff.mpr ⟨s.mem,
      ⟨Fin.revPerm, fun a ↦ ?_⟩, fun a q hqp ↦ ?_⟩)⟩
    · have ha := (hrow a (a.isLt.trans_eq hms_len.symm)).1; rw [hms_len] at ha
      rw [ha, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub (by omega : a.1 + 1 ≤ N),
        Nat.cast_add, Nat.cast_one]; ring
    · obtain ⟨hp_eq, hq_eq⟩ := hrow a (a.isLt.trans_eq hms_len.symm)
      rw [hms_len] at hp_eq hq_eq; rw [hq_eq q hqp, hp_eq]
  have htot : ∀ s : UnbiasedState N M, (M : ℝ) ≤ P.totalRate s := fun s ↦ by
    obtain ⟨a₀, ha₀⟩ :=
      (minRowNorm_eq_zero_iff s.val).mp (mem_unbiasedStateSpace_iff.mp s.mem).2.1
    rw [unbiasedProcess_totalRate]
    exact (by simp [ha₀] : (M : ℝ) = ∑ q : Fin M, Real.exp (β * s.val a₀ q)).trans_le <|
      Finset.sum_le_sum fun q _ ↦ Finset.single_le_sum (f := fun a ↦ Real.exp (β * s.val a q))
        (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ a₀)
  obtain ⟨hLt, hq_pos, _, hunif⟩ := markJump_hittingTime_unif_of_prefix_marks P
    (unbiasedSet (otherConsensusSet N M o)) (by omega) B F ms hq₀_pos hq₁_pos hM_pos
    hF_pre hF_prob hF_mem hms_step hB_hit htot
  rw [hms_len] at hLt hq_pos hunif
  exact ⟨hLt, hq_pos, div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num), hunif⟩

/-- Uniform tail decay to `0` and almost-sure finiteness of hitting times of `\mathcal{C}^{-o}`
for the unbiased process at `β ≥ 0`. -/
theorem unbiased_hittingTime_tail_tendsto_zero {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) (o : Fin M) (u : UnbiasedState N M) :
    Filter.Tendsto (fun t : ℝ ↦ (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime u
          (unbiasedSet (otherConsensusSet N M o)) ω})
      Filter.atTop (nhds 0) ∧
    markJumpClockMeasure (Fin N × Fin M)
        {ω | (unbiasedProcess N M hM β).hittingTime u
          (unbiasedSet (otherConsensusSet N M o)) ω = ⊤} = 0 := by
  obtain ⟨hLt, hq_pos, hq_le, hunif⟩ := unbiased_hittingTime_unif_of_le hN hM hβ le_rfl o
  exact markJump_hittingTime_tail_tendsto_zero (unbiasedProcess N M hM β)
    (unbiasedSet (otherConsensusSet N M o)) hLt hq_pos (hq_le.trans (by norm_num))
    (unbiased_ae_explosionTime_eq_top hM β) hunif u

private theorem canonLadder_calibrated_exists {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧ (markJumpClockMeasure (Fin N × Fin M)).real
      {ω | ENNReal.ofReal c < (unbiasedProcess N M hM β).hittingTime
        (canonLadder hM 0) (unbiasedSet (otherConsensusSet N M 0)) ω} = Real.exp (-1) :=
  markJump_calibrated_scale (unbiasedProcess N M hM β)
    (unbiasedSet (otherConsensusSet N M 0)) (canonLadder hM 0)
    (by
      rw [mem_unbiasedSet_iff]
      exact (consensusSet_disjoint_otherConsensusSet N M 0).notMem_of_mem_left
        (ladderSet_subset_consensusSet hN hM 0 (mem_unbiasedSet_iff.mp
          (canonLadder_mem_ladderSet hM 0))))
    (unbiased_ae_explosionTime_eq_top hM β (canonLadder hM 0))
    (unbiased_hittingTime_tail_tendsto_zero hN hM hβ 0 (canonLadder hM 0)).1

/-- Calibrated exit-time scale `c_β > 0` satisfying `P_l(R(l, C^{-o}) > c_β) = exp (-1)` for
every `o ∈ O` and `l ∈ L^o` (when `β ≥ 0`). -/
noncomputable def cBeta (N M : ℕ) [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    (β : ℝ) : ℝ :=
  if hβ : 0 ≤ β then Classical.choose (canonLadder_calibrated_exists hN hM hβ) else 1

theorem cBeta_pos {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M) (β : ℝ) :
    0 < cBeta N M hN hM β := by
  unfold cBeta; split_ifs with hβ
  exacts [(Classical.choose_spec (canonLadder_calibrated_exists hN hM hβ)).1, zero_lt_one]

theorem cBeta_spec_all {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) (o : Fin M) {l : UnbiasedState N M} (hl : l.val ∈ ladderSet N M o) :
    (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (cBeta N M hN hM β) <
          (unbiasedProcess N M hM β).hittingTime l (unbiasedSet (otherConsensusSet N M o)) ω} =
      Real.exp (-1) := by
  have hcanon : (markJumpClockMeasure (Fin N × Fin M)).real
      {ω | ENNReal.ofReal (cBeta N M hN hM β) <
        (unbiasedProcess N M hM β).hittingTime (canonLadder hM 0)
          (unbiasedSet (otherConsensusSet N M 0)) ω} = Real.exp (-1) := by
    dsimp only [cBeta]; split_ifs
    exact (Classical.choose_spec (canonLadder_calibrated_exists hN hM hβ)).2
  rwa [Measure.real, unbiasedProcess_ladder_hittingTime_gt_eq hM β hl
    (mem_unbiasedSet_iff.mp (canonLadder_mem_ladderSet hM 0))]

private theorem unbiased_consensus_stay_mem {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N)
    (hM : 2 ≤ M) {v : Matrix (Fin N) (Fin M) ℝ} {o : Fin M} (hv : v ∈ consensusSet N M o)
    (a : Fin N) : piOp a o v ∈ consensusSet N M o := by
  rcases mem_consensusSet_iff.mp hv with ⟨hvS, _, hpos, hneg⟩
  obtain ⟨b, hb⟩ := exists_ne_fin hN a
  have hne0 : piOp a o v ≠ 0 := fun h0 ↦ by
    have he := congrArg (fun m ↦ m b o) h0
    simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_true,
      Matrix.zero_apply] at he
    linarith [hpos b]
  have hMpos := one_div_sub_pos_ueb hM
  refine mem_consensusSet_iff.mpr ⟨piOp_mem_unbiasedStateSpace hM hvS a o, hne0, fun c ↦ ?_,
    fun c p hpo ↦ ?_⟩
  · simp only [piOp_apply]; split_ifs <;> linarith [hpos c]
  · simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpo]
    split_ifs <;> linarith [hneg c p hpo]

private theorem unbiased_consensus_hittingTime_mean_bounds {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) {β β_max : ℝ} (hβ : 0 ≤ β) (hβ_max : β ≤ β_max) (o : Fin M)
    (u : UnbiasedState N M) (hu : u.val ∈ consensusSet N M o) :
    let q₀ : ℝ := (1 / (1 + (M : ℝ) * (N : ℝ))) ^ N
    let q₁ : ℝ := Real.exp (-2 * β_max * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ))
    let q_G : ℝ := min 1 (q₀ * q₁ ^ N)
    let K_tot : ℕ := N + N
    let L_t : ℝ := (K_tot : ℝ) / (M : ℝ) * Real.log (2 * (K_tot : ℝ) / q_G)
    Integrable (fun ω ↦ ((unbiasedProcess N M hM β).hittingTime u
      (unbiasedSet (otherConsensusSet N M o)) ω).toReal)
      (markJumpClockMeasure (Fin N × Fin M)) ∧
    Real.exp (-((M : ℝ) * (N : ℝ))) ≤
      ∫ ω, ((unbiasedProcess N M hM β).hittingTime u
        (unbiasedSet (otherConsensusSet N M o)) ω).toReal
        ∂markJumpClockMeasure (Fin N × Fin M) ∧
    ∫ ω, ((unbiasedProcess N M hM β).hittingTime u
      (unbiasedSet (otherConsensusSet N M o)) ω).toReal
      ∂markJumpClockMeasure (Fin N × Fin M) ≤ L_t / (q_G / 2) := by
  classical
  obtain ⟨hLt, hq_pos, hq_le, hunif⟩ := unbiased_hittingTime_unif_of_le hN hM hβ hβ_max o
  let P := unbiasedProcess N M hM β
  let μ := markJumpClockMeasure (Fin N × Fin M)
  let θ := unbiasedSet (otherConsensusSet N M o)
  let q₀ : ℝ := (1 / (1 + (M : ℝ) * (N : ℝ))) ^ N
  let q₁ : ℝ := Real.exp (-2 * β_max * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ))
  let q_G : ℝ := min 1 (q₀ * q₁ ^ N)
  let K_tot : ℕ := N + N
  let L_t : ℝ := (K_tot : ℝ) / (M : ℝ) * Real.log (2 * (K_tot : ℝ) / q_G)
  have hq1_nn : 0 ≤ 1 - q_G / 2 := by linarith
  have hq1_lt : 1 - q_G / 2 < 1 := by linarith
  have hsurv_lower : ∀ v : UnbiasedState N M, v.val ∈ consensusSet N M o → ∀ t : ℝ, 0 ≤ t →
      Real.exp (-((M : ℝ) * (N : ℝ)) * t) ≤ μ.real {ω | ENNReal.ofReal t < P.hittingTime v θ ω} :=
    fun v hv t ht ↦ by
      have h_enn := P.markJumpClockMeasure_hittingTime_gt_of_excursion_avoid
        (unbiasedSet (consensusSet N M o)) (unbiasedSet (consensusSet N M o)) θ
        Set.Subset.rfl
        (Set.disjoint_left.mpr fun _ hx hy ↦
          (consensusSet_disjoint_otherConsensusSet N M o).notMem_of_mem_left
            (mem_unbiasedSet_iff.mp hx) (mem_unbiasedSet_iff.mp hy))
        (fun _ i ↦ i.2 = o) (fun _ i ↦ i.2 ≠ o)
        (fun s hs i hi ↦ by
          rw [mem_unbiasedSet_iff, unbiasedProcess_step, val_unbiasedStep, hi]
          exact unbiased_consensus_stay_mem hN hM (mem_unbiasedSet_iff.mp hs) i.1)
        (by positivity : 0 ≤ (M : ℝ) * (N : ℝ)) le_rfl
        (fun s hs ↦ by
          refine (Finset.sum_le_sum (g := fun _ : Fin N × Fin M ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq
            (by simp [Fintype.card_prod, Fintype.card_fin, mul_comm])
          split_ifs with hne
          · simp only [P, unbiasedProcess_rate]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ
              ((mem_consensusSet_iff.mp (mem_unbiasedSet_iff.mp hs)).2.2.2 i.1 i.2 hne))
          · exact zero_le_one)
        (fun s _ ↦ (Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ h.2 h.1).le)
        (K := 0) le_rfl zero_le_one (fun _ ↦ Set.univ)
        (fun _ _ _ h1 h2 ↦ absurd h1 h2) (fun _ _ _ h1 h2 ↦ absurd h1 h2)
        (fun _ _ _ h1 h2 ↦ absurd h1 h2) (fun _ _ _ h1 h2 ↦ absurd h1 h2)
        (fun s _ ↦ unbiased_ae_explosionTime_eq_top hM β s) (mem_unbiasedSet_iff.mpr hv) ht
      have hreal := ENNReal.toReal_mono (measure_ne_top μ _) h_enn
      simpa [μ, Measure.real, ENNReal.toReal_ofReal (Real.exp_nonneg _), add_zero, zero_mul]
        using hreal
  let G : ℝ → ℝ := fun t ↦ μ.real {ω | ENNReal.ofReal t < P.hittingTime u θ ω}
  have hG_nn : ∀ t ≥ 0, 0 ≤ G t := fun _ _ ↦ measureReal_nonneg
  have hG_anti : AntitoneOn G (Set.Ici 0) :=
    ProbabilityTheory.antitoneOn_meas_real_ofReal_lt μ (P.hittingTime u θ)
  have hG_geom : ∀ m : ℕ, G ((m : ℝ) * L_t) ≤ (1 - q_G / 2) ^ m := fun m ↦ by
    have h_enn := markJump_hittingTime_geom_of_unif P θ hLt.le hq_pos.le (by linarith)
      (unbiased_ae_explosionTime_eq_top hM β) hunif m u
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
    rwa [ENNReal.toReal_ofReal (pow_nonneg (by linarith) m)] at hreal
  have hTail : IntegrableOn G (Set.Ici 0) :=
    ProbabilityTheory.integrableOn_of_geometric_step_decay hLt hq1_nn hq1_lt
      hG_nn hG_anti hG_geom
  have htop : μ {ω | P.hittingTime u θ ω = ⊤} = 0 :=
    (unbiased_hittingTime_tail_tendsto_zero hN hM hβ o u).2
  have hInt : Integrable (fun ω ↦ (P.hittingTime u θ ω).toReal) μ :=
    ProbabilityTheory.integrable_toReal_of_integrableOn_tail
      (P.measurable_hittingTime u θ).aemeasurable htop hTail
  have hEq : ∫ ω, (P.hittingTime u θ ω).toReal ∂μ = ProbabilityTheory.meanSurvival G :=
    ProbabilityTheory.integral_toReal_eq_meanSurvival_tail htop hInt
  have hMean_le :=
    ProbabilityTheory.meanSurvival_le_of_geometric_step_decay hLt hq1_nn hq1_lt
      hG_nn hG_anti hG_geom
  have hIco_le : ∫ t in Set.Ico (0 : ℝ) 1, G t ≤ ∫ t in Set.Ici (0 : ℝ), G t :=
    setIntegral_mono_set hTail (ae_of_all _ fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall Set.Ico_subset_Ici_self)
  have hConst_le : Real.exp (-((M : ℝ) * (N : ℝ))) ≤ ∫ t in Set.Ico (0 : ℝ) 1, G t := by
    have hpt : ∀ t ∈ Set.Ico (0 : ℝ) 1, Real.exp (-((M : ℝ) * (N : ℝ))) ≤ G t := fun t ht ↦ by
      refine (Real.exp_le_exp.mpr ?_).trans (hsurv_lower u hu t ht.1)
      nlinarith [ht.2, show (0 : ℝ) ≤ (M : ℝ) * (N : ℝ) by positivity]
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
      (hTail.mono_set Set.Ico_subset_Ici_self) measurableSet_Ico hpt
    simpa [setIntegral_const, Measure.real, Real.volume_Ico, smul_eq_mul] using h1
  refine ⟨hInt, ?_, hEq ▸ hMean_le.trans_eq (by rw [sub_sub_cancel])⟩
  rw [hEq, ProbabilityTheory.meanSurvival_apply]
  exact hConst_le.trans hIco_le

/-- Proposition 12: abstract metastability transfer for the unbiased model from
the four basin exit assumptions at `β ≥ β₀`, with threshold `β₀` independent of `(K, θ_rate)`. -/
theorem prop_evamonm {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧
      ∀ {K θ_rate : ℝ}, 0 < K → 0 < θ_rate → ∃ K' : ℝ, 0 < K' ∧
        ∀ {β : ℝ}, β₀ ≤ β → ∀ (o : Fin M) {ε₁ ε₂ s₁ s₂ : ℝ},
          0 < s₁ → 0 < s₂ → 0 ≤ ε₁ → 0 ≤ ε₂ → ε₁ + ε₂ ≤ 1 / 2 →
          (∀ l : UnbiasedState N M, l.val ∈ ladderSet N M o →
            (markJumpClockMeasure (Fin N × Fin M)).real
              {ω | (unbiasedProcess N M hM β).hittingTime l
                (unbiasedSet (otherConsensusSet N M o)) ω ≤ ENNReal.ofReal s₁} ≤ ε₁) →
          (∀ u : UnbiasedState N M,
            (markJumpClockMeasure (Fin N × Fin M)).real
              {ω | ENNReal.ofReal s₂ < (unbiasedProcess N M hM β).hittingTime u
                (unbiasedSet (ladderSet N M o) ∪ unbiasedSet (otherConsensusSet N M o)) ω} ≤
              ε₂) →
          max (s₂ / cBeta N M hN hM β) ε₂ ≤ C * Real.exp (-δ * β) →
          (∀ u : UnbiasedState N M, u.val ∈ consensusSet N M o →
            (markJumpClockMeasure (Fin N × Fin M)).real
              {ω | (unbiasedProcess N M hM β).hittingTime u
                (unbiasedSet (otherConsensusSet N M o)) ω ≤ ENNReal.ofReal s₂} ≤
              K * Real.exp (-θ_rate * β)) →
          ∀ u : UnbiasedState N M, u.val ∈ consensusSet N M o →
            Integrable (fun ω ↦ ((unbiasedProcess N M hM β).hittingTime u
              (unbiasedSet (otherConsensusSet N M o)) ω).toReal)
              (markJumpClockMeasure (Fin N × Fin M)) ∧
            0 < (∫ ω, ((unbiasedProcess N M hM β).hittingTime u
              (unbiasedSet (otherConsensusSet N M o)) ω).toReal
              ∂markJumpClockMeasure (Fin N × Fin M)) ∧
            (⨆ t : {t : ℝ // 0 ≤ t}, |(markJumpClockMeasure (Fin N × Fin M)).real
              {ω | t.1 < ((unbiasedProcess N M hM β).hittingTime u
                (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
                (∫ ω', ((unbiasedProcess N M hM β).hittingTime u
                  (unbiasedSet (otherConsensusSet N M o)) ω').toReal
                  ∂markJumpClockMeasure (Fin N × Fin M))} - Real.exp (-t.1)| ≤
              K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ_rate * β)) ∧
            (∀ v : UnbiasedState N M, v.val ∈ consensusSet N M o →
              |(∫ ω, ((unbiasedProcess N M hM β).hittingTime u
                (unbiasedSet (otherConsensusSet N M o)) ω).toReal
                ∂markJumpClockMeasure (Fin N × Fin M)) /
                (∫ ω, ((unbiasedProcess N M hM β).hittingTime v
                  (unbiasedSet (otherConsensusSet N M o)) ω).toReal
                  ∂markJumpClockMeasure (Fin N × Fin M)) - 1| ≤
                K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ_rate * β)) := by
  refine ⟨1, le_rfl, fun {K θ_rate} hK hθ ↦ ?_⟩
  obtain ⟨β₁, hβ₁, K'₁, hK'₁, hsand⟩ :=
    markJump_basin_sandwich_evamonm (S := UnbiasedState N M) (ι := Fin N × Fin M) hC hδ hK hθ
  let ρ : ℝ := min (min (δ / 3) (1 / 2)) θ_rate
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by norm_num)) hθ
  let q₀ : ℝ := (1 / (1 + (M : ℝ) * (N : ℝ))) ^ N
  let q₁ : ℝ := Real.exp (-2 * β₁ * (((M : ℝ) + 1) * (N : ℝ))) / ((M : ℝ) * (N : ℝ))
  let q_G : ℝ := min 1 (q₀ * q₁ ^ N)
  let K_tot : ℕ := N + N
  let L_t : ℝ := (K_tot : ℝ) / (M : ℝ) * Real.log (2 * (K_tot : ℝ) / q_G)
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₁_pos : 0 < q₁ := by positivity
  have hqG_pos : 0 < q_G := lt_min zero_lt_one (mul_pos hq₀_pos (pow_pos hq₁_pos N))
  have hqG_le1 : q_G ≤ 1 := min_le_left _ _
  have hKtot_pos : (0 : ℝ) < K_tot := by
    have : 1 ≤ K_tot := by dsimp [K_tot]; omega
    exact Nat.cast_pos.mpr this
  have hLt_pos : 0 < L_t := mul_pos (div_pos hKtot_pos (by positivity)) <| Real.log_pos <|
    (one_lt_div hqG_pos).mpr (by
      have : (1 : ℝ) ≤ K_tot := by exact_mod_cast (by dsimp [K_tot]; omega : 1 ≤ K_tot)
      linarith)
  let R_max : ℝ := (L_t / (q_G / 2)) / Real.exp (-((M : ℝ) * (N : ℝ)))
  have hR_pos : 0 < R_max := div_pos (div_pos hLt_pos (half_pos hqG_pos)) (Real.exp_pos _)
  let K' : ℝ := max K'₁ (max 1 R_max * Real.exp (ρ * β₁))
  have hK' : 0 < K' := lt_of_lt_of_le hK'₁ (le_max_left _ _)
  refine ⟨K', hK', fun {β} hβ o {ε₁ ε₂ s₁ s₂} hs₁ hs₂ hε₁ hε₂ hε_sum h1 h2 h3 h4 u hu ↦ ?_⟩
  have hβ0 : 0 ≤ β := by linarith
  by_cases hβ_ge : β₁ ≤ β
  · have hl₀_mem : (canonLadder hM o).val ∈ ladderSet N M o :=
      mem_unbiasedSet_iff.mp (canonLadder_mem_ladderSet hM o)
    obtain ⟨hInt, hEpos, _, hsup, hratio⟩ := hsand hβ_ge (unbiasedProcess N M hM β)
      (unbiasedSet (ladderSet N M o)) (unbiasedSet (consensusSet N M o))
      (unbiasedSet (otherConsensusSet N M o)) (canonLadder hM o)
      (fun l hl t _ ↦ by
        simp only [Measure.real]; congr 1
        exact unbiasedProcess_ladder_hittingTime_gt_eq hM β (mem_unbiasedSet_iff.mp hl) hl₀_mem t)
      (unbiased_ae_explosionTime_eq_top hM β)
      (fun v ↦ (unbiased_hittingTime_tail_tendsto_zero hN hM hβ0 o v).2)
      hs₁ hs₂ (cBeta_pos hN hM β).le hε₁ hε₂ hε_sum (h1 (canonLadder hM o) hl₀_mem) h2
      (cBeta_spec_all hN hM hβ0 o hl₀_mem) h3 (fun v hv ↦ h4 v (mem_unbiasedSet_iff.mp hv))
      u (mem_unbiasedSet_iff.mpr hu)
    have hK₁_le : K'₁ ≤ K' := le_max_left _ _
    have hfac_nn : 0 ≤ β ^ 3 * Real.exp (-ρ * β) := by positivity
    refine ⟨hInt, hEpos, hsup.trans ?_, fun v hv ↦ (hratio v (mem_unbiasedSet_iff.mpr hv)).trans ?_⟩
    · calc K'₁ * β ^ 3 * Real.exp (-ρ * β)
          = K'₁ * (β ^ 3 * Real.exp (-ρ * β)) := by ring
        _ ≤ K' * (β ^ 3 * Real.exp (-ρ * β)) := mul_le_mul_of_nonneg_right hK₁_le hfac_nn
        _ = K' * β ^ 3 * Real.exp (-ρ * β) := by ring
    · calc K'₁ * β ^ 3 * Real.exp (-ρ * β)
          = K'₁ * (β ^ 3 * Real.exp (-ρ * β)) := by ring
        _ ≤ K' * (β ^ 3 * Real.exp (-ρ * β)) := mul_le_mul_of_nonneg_right hK₁_le hfac_nn
        _ = K' * β ^ 3 * Real.exp (-ρ * β) := by ring
  · have hβ_le : β ≤ β₁ := le_of_not_ge hβ_ge
    obtain ⟨hInt_u, hlow_u, hup_u⟩ :=
      unbiased_consensus_hittingTime_mean_bounds hN hM hβ0 hβ_le o u hu
    have hEu_pos : 0 < ∫ ω, ((unbiasedProcess N M hM β).hittingTime u
        (unbiasedSet (otherConsensusSet N M o)) ω).toReal
        ∂markJumpClockMeasure (Fin N × Fin M) :=
      lt_of_lt_of_le (Real.exp_pos _) hlow_u
    have hpoly : 1 ≤ β ^ 3 := one_le_pow₀ hβ
    have hexp_cmp : 1 ≤ Real.exp (ρ * β₁) * Real.exp (-ρ * β) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [hρ, hβ_le]
    have hscale : ∀ A : ℝ, 0 ≤ A → A ≤ max 1 R_max →
        A ≤ K' * β ^ 3 * Real.exp (-ρ * β) := fun A hA0 hA ↦ by
      have hK'_ge : max 1 R_max * Real.exp (ρ * β₁) ≤ K' := le_max_right _ _
      calc A
          ≤ max 1 R_max := hA
        _ ≤ max 1 R_max * (β ^ 3 * (Real.exp (ρ * β₁) * Real.exp (-ρ * β))) :=
            le_mul_of_one_le_right (by positivity)
              (one_le_mul_of_one_le_of_one_le hpoly hexp_cmp)
        _ = (max 1 R_max * Real.exp (ρ * β₁)) * β ^ 3 * Real.exp (-ρ * β) := by ring
        _ ≤ K' * β ^ 3 * Real.exp (-ρ * β) := by
            have hfac_nn : 0 ≤ β ^ 3 * Real.exp (-ρ * β) := by positivity
            calc (max 1 R_max * Real.exp (ρ * β₁)) * β ^ 3 * Real.exp (-ρ * β)
                = (max 1 R_max * Real.exp (ρ * β₁)) * (β ^ 3 * Real.exp (-ρ * β)) := by ring
              _ ≤ K' * (β ^ 3 * Real.exp (-ρ * β)) :=
                  mul_le_mul_of_nonneg_right hK'_ge hfac_nn
              _ = K' * β ^ 3 * Real.exp (-ρ * β) := by ring
    refine ⟨hInt_u, hEu_pos, ciSup_le fun ⟨t, ht⟩ ↦ ?_, fun v hv ↦ ?_⟩
    · let p : ℝ := (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | t < ((unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
            (∫ ω', ((unbiasedProcess N M hM β).hittingTime u
              (unbiasedSet (otherConsensusSet N M o)) ω').toReal
              ∂markJumpClockMeasure (Fin N × Fin M))}
      have h1_diff : |p - Real.exp (-t)| ≤ 1 := by
        have hm0 : 0 ≤ p := measureReal_nonneg
        have hm1 : p ≤ 1 := measureReal_le_one
        have he0 : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
        have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact hscale _ (abs_nonneg _) (h1_diff.trans (le_max_left _ _))
    · obtain ⟨_, hlow_v, _⟩ :=
        unbiased_consensus_hittingTime_mean_bounds hN hM hβ0 hβ_le o v hv
      have hEv_pos : 0 < ∫ ω, ((unbiasedProcess N M hM β).hittingTime v
          (unbiasedSet (otherConsensusSet N M o)) ω).toReal
          ∂markJumpClockMeasure (Fin N × Fin M) :=
        lt_of_lt_of_le (Real.exp_pos _) hlow_v
      have hdiv_nn : 0 ≤ (∫ ω, ((unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) /
          (∫ ω, ((unbiasedProcess N M hM β).hittingTime v
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) :=
        div_nonneg hEu_pos.le hEv_pos.le
      have hdiv_le : (∫ ω, ((unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) /
          (∫ ω, ((unbiasedProcess N M hM β).hittingTime v
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) ≤ R_max :=
        div_le_div₀ (by positivity) hup_u (Real.exp_pos _) hlow_v
      have hdiff : |(∫ ω, ((unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) /
          (∫ ω, ((unbiasedProcess N M hM β).hittingTime v
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) - 1| ≤ max 1 R_max :=
        abs_sub_le_iff.mpr ⟨by linarith [le_max_right (1 : ℝ) R_max],
          by linarith [le_max_left (1 : ℝ) R_max]⟩
      exact hscale _ (abs_nonneg _) hdiff

private theorem unbiased_nonzero_greedy_next_nonzero {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {s : Matrix (Fin N) (Fin M) ℝ} (hs : s ∈ unbiasedStateSpace N M) (hs0 : s ≠ 0)
    {a : Fin N} {p : Fin M} (hg : IsGreedyPair s (a, p)) :
    piOp a p s ≠ 0 ∧ 1 / ((M : ℝ) - 1) ≤ maxEntry s := by
  obtain ⟨a₀, ha₀⟩ := (minRowNorm_eq_zero_iff s).mp (mem_unbiasedStateSpace_iff.mp hs).2.1
  have hmax_pos : 0 < maxEntry s :=
    lt_of_lt_of_le (div_pos zero_lt_one (m_sub_one_pos_ueb hM))
      (unbiased_one_div_le_maxEntry_of_ne_zero hM hs hs0)
  have ha_ne : a ≠ a₀ := fun h ↦ by
    have hv := isGreedyPair_iff.mp hg; rw [h, ha₀ p] at hv; linarith
  have hpi_ne : piOp a p s ≠ 0 := fun h0 ↦ by
    have he := congrArg (fun m ↦ m a₀ p) h0
    simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ha_ne.symm, ite_true,
      ha₀ p, Matrix.zero_apply] at he; norm_num at he
  exact ⟨hpi_ne, unbiased_one_div_le_maxEntry_of_ne_zero hM hs hs0⟩

/-- Lemma 13 (`theo3lemm1`): uniform `2 * β` hitting-time tail bound for the total ladder set
`\mathcal{L}` in the unbiased process. -/
theorem theo3lemm1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) (u : UnbiasedState N M) :
    (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (2 * β) <
          (unbiasedProcess N M hM β).hittingTime u (unbiasedSet (totalLadderSet N M)) ω} ≤
      ((M : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2 *
        Real.exp (-β / (((M : ℝ) + 1) * (N : ℝ))) := by
  let P := unbiasedProcess N M hM β; let θ := unbiasedSet (totalLadderSet N M)
  let K : ℕ := (M + 1) * N
  have hK : 1 ≤ K := Nat.mul_pos (by omega) (by omega)
  have hMsub := m_sub_one_pos_ueb hM
  have hKpos : (0 : ℝ) < (((M : ℝ) + 1) * (N : ℝ)) := by positivity
  have hexp_mon : Real.exp (-β / ((M : ℝ) - 1)) ≤ Real.exp (-β / (((M : ℝ) + 1) * (N : ℝ))) :=
    Real.exp_le_exp.mpr <| by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hβ hMsub (by
        nlinarith only [show (1 : ℝ) ≤ N from by exact_mod_cast (by omega : 1 ≤ N),
          show (0 : ℝ) ≤ M from Nat.cast_nonneg M])
  have hnz : ∀ v : UnbiasedState N M, v ≠ unbiasedZero N M →
      markJumpClockMeasure (Fin N × Fin M) {ω | ENNReal.ofReal β < P.hittingTime v θ ω} ≤
        ENNReal.ofReal ((((M : ℝ) + 1) * (M : ℝ) * (N : ℝ) ^ 2 +
          ((M : ℝ) + 1) * (N : ℝ)) * Real.exp (-β / (((M : ℝ) + 1) * (N : ℝ)))) := by
    intro v hv; let F := ⋂ j ∈ Finset.range K, greedyEvent hM β v j
    have hhit : ∀ ω ∈ F, P.stateAtStep v ω K ∈ θ := fun ω hω ↦
      mem_unbiasedSet_iff.mpr (prop3 hN hM β v fun j hj ↦
        Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr hj))
    have hrate : ∀ ω ∈ F, ∀ j < K,
        Real.exp (β / ((M : ℝ) - 1)) ≤ P.totalRate (P.stateAtStep v ω j) := fun ω hω j hj ↦ by
      have hj_nz : ∀ m ≤ j, (P.stateAtStep v ω m).val ≠ 0 ∧
          1 / ((M : ℝ) - 1) ≤ maxEntry (P.stateAtStep v ω m).val := fun m ↦ by
        induction m with
        | zero =>
          intro _
          have hv0 : v.val ≠ 0 :=
            fun h ↦ hv (UnbiasedState.ext (by rw [val_unbiasedZero]; exact h))
          rw [P.stateAtStep_zero]
          exact ⟨hv0, unbiased_one_div_le_maxEntry_of_ne_zero hM v.mem hv0⟩
        | succ m ih =>
          intro hm; obtain ⟨hm_nz, _⟩ := ih (by omega)
          have hg := mem_greedyEvent_iff.mp (Set.mem_iInter₂.mp hω m
            (Finset.mem_range.mpr (by omega)))
          have hst_ne : (P.stateAtStep v ω (m + 1)).val ≠ 0 := by
            rw [unbiased_stateAtStep_succ_ueb]
            exact (unbiased_nonzero_greedy_next_nonzero hM (P.stateAtStep v ω m).mem hm_nz hg).1
          exact ⟨hst_ne, unbiased_one_div_le_maxEntry_of_ne_zero hM
            (P.stateAtStep v ω (m + 1)).mem hst_ne⟩
      obtain ⟨a₀, o₀, ha₀⟩ := exists_eq_maxEntry (P.stateAtStep v ω j).val
      rw [unbiasedProcess_totalRate]
      have h1 : Real.exp (β / ((M : ℝ) - 1)) ≤
          Real.exp (β * (P.stateAtStep v ω j).val a₀ o₀) := Real.exp_le_exp.mpr <| by
        rw [ha₀, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hj_nz j le_rfl).2 hβ
      exact h1.trans ((Finset.single_le_sum (f := fun a ↦ Real.exp (β *
          (P.stateAtStep v ω j).val a o₀)) (fun _ _ ↦ (Real.exp_pos _).le)
          (mem_univ a₀)).trans (Finset.single_le_sum (f := fun o ↦ ∑ a : Fin N, Real.exp (β *
          (P.stateAtStep v ω j).val a o)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          (Real.exp_pos _).le) (mem_univ o₀)))
    have hgt := P.markJumpClockMeasure_hittingTime_gt_of_prefix_totalRate_ge v θ hK hhit hβ hrate
    have hF_meas : MeasurableSet F := Finset.measurableSet_biInter _ fun j _ ↦ by
      rw [greedyEvent_def]; exact (P.isPrefixMeasurableSet_step_mark_pred v j
        (fun s i ↦ IsGreedyPair s.val i)).measurableSet
    have hFc : markJumpClockMeasure (Fin N × Fin M) Fᶜ ≤
        ENNReal.ofReal ((K : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1))) := by
      rw [measure_compl hF_meas (measure_ne_top _ _), measure_univ]
      have hsub := tsub_le_tsub_left
        ((ENNReal.ofReal_le_ofReal (remark_bernoulli hM β K)).trans (prop4 hM hβ v K)) 1
      by_cases h1 : 1 ≤ (K : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1))
      · refine hsub.trans ?_
        rw [ENNReal.ofReal_of_nonpos (by linarith), tsub_zero]
        exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1
      · refine hsub.trans ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hK_real : (K : ℝ) = ((M : ℝ) + 1) * (N : ℝ) := by dsimp [K]; push_cast; ring
    have hexp_ge1 : 1 ≤ Real.exp (β / ((M : ℝ) - 1)) := Real.one_le_exp (div_nonneg hβ hMsub.le)
    have hrate_term : (K : ℝ) * Real.exp (-Real.exp (β / ((M : ℝ) - 1)) * (β / (K : ℝ))) ≤
        ((M : ℝ) + 1) * (N : ℝ) * Real.exp (-β / (((M : ℝ) + 1) * (N : ℝ))) := by
      rw [hK_real]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKpos.le
      nlinarith [div_nonneg hβ hKpos.le, show -β / (((M : ℝ) + 1) * (N : ℝ)) =
        -(1 * (β / (((M : ℝ) + 1) * (N : ℝ)))) by ring]
    refine hgt.trans ((add_le_add hFc (ENNReal.ofReal_le_ofReal hrate_term)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfirst : (K : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1)) ≤
        ((M : ℝ) + 1) * (M : ℝ) * (N : ℝ) ^ 2 * Real.exp (-β / (((M : ℝ) + 1) * (N : ℝ))) := by
      rw [hK_real, show (((M : ℝ) + 1) * (N : ℝ)) * (M : ℝ) * (N : ℝ) =
        ((M : ℝ) + 1) * (M : ℝ) * (N : ℝ) ^ 2 by ring]; gcongr
    linarith only [hfirst]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcoeff_0 : 1 + ((M : ℝ) + 1) * (M : ℝ) * (N : ℝ) ^ 2 + ((M : ℝ) + 1) * (N : ℝ) ≤
      ((M : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2 := by
    have hprod1 : (1 : ℝ) ≤ ((M : ℝ) + 1) * (N : ℝ) := by
      nlinarith only [hN2, show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
    have hprod2 : (1 : ℝ) ≤ ((M : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1) := by
      nlinarith only [hN2, hprod1]
    linarith only [hprod2, show ((M : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2 -
      (1 + ((M : ℝ) + 1) * (M : ℝ) * (N : ℝ) ^ 2 + ((M : ℝ) + 1) * (N : ℝ)) =
      ((M : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1) - 1 by ring]
  have hle_enn : markJumpClockMeasure (Fin N × Fin M)
      {ω | ENNReal.ofReal (2 * β) < P.hittingTime u θ ω} ≤
      ENNReal.ofReal (((M : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2 *
        Real.exp (-β / (((M : ℝ) + 1) * (N : ℝ)))) := by
    by_cases hu0 : u = unbiasedZero N M
    · subst hu0
      have hnotin : unbiasedZero N M ∉ θ := fun hmem ↦ by
        rcases mem_totalLadderSet_iff.mp (mem_unbiasedSet_iff.mp hmem) with ⟨o, ho⟩
        exact (mem_consensusSet_iff.mp (ladderSet_subset_consensusSet hN hM o ho)).2.1
          (val_unbiasedZero N M)
      have hstep_nz : ∀ i : Fin N × Fin M, P.step i (unbiasedZero N M) ≠ unbiasedZero N M := by
        intro ⟨a, p⟩ h0; obtain ⟨b₀, hb₀⟩ := exists_ne_fin hN a
        have he := congrArg (fun x : UnbiasedState N M ↦ x.val b₀ p) h0
        simp only [P, unbiasedProcess_step, val_unbiasedStep, val_unbiasedZero, piOp_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hb₀, ite_true, Matrix.zero_apply, zero_add] at he
        norm_num at he
      have h1 := P.markJumpClockMeasure_hittingTime_gt_add_le_stepOne hnotin hβ hβ
        fun i ↦ hnz (P.step i (unbiasedZero N M)) (hstep_nz i)
      rw [show β + β = 2 * β by ring] at h1
      have htot0 : P.totalRate (unbiasedZero N M) = (M : ℝ) * (N : ℝ) := by
        rw [unbiasedProcess_totalRate]; simp [val_unbiasedZero]
      have hexp0 : Real.exp (-P.totalRate (unbiasedZero N M) * β) ≤
          Real.exp (-β / (((M : ℝ) + 1) * (N : ℝ))) := by
        rw [htot0]; refine Real.exp_le_exp.mpr ?_
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
        have h1_le : 1 / (((M : ℝ) + 1) * (N : ℝ)) ≤ (M : ℝ) * (N : ℝ) := by
          rw [div_le_iff₀ hKpos]
          nlinarith only [show (1 : ℝ) ≤ ((M : ℝ) + 1) * N by nlinarith only [hM1, hN1],
            show (1 : ℝ) ≤ (M : ℝ) * N by nlinarith only [hM1, hN1]]
        nlinarith only [hβ, h1_le, (show -β / (((M : ℝ) + 1) * (N : ℝ)) =
          -(1 / (((M : ℝ) + 1) * (N : ℝ))) * β by ring)]
      refine h1.trans ((add_le_add (ENNReal.ofReal_le_ofReal hexp0) le_rfl).trans ?_)
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        nlinarith only [hcoeff_0, Real.exp_nonneg (-β / (((M : ℝ) + 1) * (N : ℝ)))])
    · have hsub : {ω : JumpClockSpace (Fin N × Fin M) |
          ENNReal.ofReal (2 * β) < P.hittingTime u θ ω} ⊆
          {ω | ENNReal.ofReal β < P.hittingTime u θ ω} := fun ω hω ↦
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hω
      exact ((measure_mono hsub).trans (hnz u hu0)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith only [hcoeff_0]) (Real.exp_nonneg _)))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

end Papers.arxiv_2607_19651
