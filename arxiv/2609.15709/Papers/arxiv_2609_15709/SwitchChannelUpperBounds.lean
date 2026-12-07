module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "The Capacity of the
   Relay Channel", arXiv:2609.15709 (v2), https://arxiv.org/abs/2609.15709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15709.RelayRates

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coherent Switch Relay Channel and Single-Letter Rate Upper Bounds

Defines the finite deterministic discrete memoryless relay channel `coherentSwitchChannel k`,
establishes its zero-error block-Markov coding lower bound `Real.logb 2 k + 1 ≤ relayCapacity`,
and proves uniform single-letter upper bounds on all three claimed rates of Theorem 4
(`mainresult.tex:133-136`):
- `decodeForwardRate (coherentSwitchChannel k) ≤ Real.logb 2 k`,
- `coordinatedCFRate (coherentSwitchChannel k) ≤ 2`,
- `uncoordinatedCFRate (coherentSwitchChannel k) ≤ (5 / 2) / Real.log 2 + 1`.

## Main declarations

- `Papers.arxiv_2609_15709.coherentSwitchChannel`,
  `Papers.arxiv_2609_15709.coherentSwitchChannel_def`,
  `Papers.arxiv_2609_15709.coherentSwitchChannel_apply`,
  `Papers.arxiv_2609_15709.log_two_coh_add_one_le_relayCapacity`.
- `Papers.arxiv_2609_15709.forJointPMF_eq_product`,
  `Papers.arxiv_2609_15709.forJointPMF_condMutualInfo_yhat_yr_eq_zero`,
  `Papers.arxiv_2609_15709.pmfCondMutualInfo_coh_for_le_two`.
- `Papers.arxiv_2609_15709.decodeForwardRate_coh_le`,
  `Papers.arxiv_2609_15709.coordinatedCFRate_coh_le`,
  `Papers.arxiv_2609_15709.uncoordinatedCFRate_coh_le`.

## Source correspondence

Counterexample channel construction and single-letter rate bounds refuting Theorem 4
(`\label{theoremone}`, `mainresult.tex:133-136`) and testing `achievabilitytake2.tex:72`
(`forJointPMF_condMutualInfo_yhat_yr_eq_zero`) of `arXiv:2609.15709v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_15709

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory Real Set

private lemma log_two_pos_switch : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Coherent-relay switch channel and operational capacity lower bound -/

section SwitchChannelAndAchievability

/-- Deterministic discrete memoryless relay channel `W_coh(k)` on finite alphabets
`(Fin k × Fin k × Bool, Fin k, Fin k, Option (Fin k) × Bool)`:
given source input `(u_prev, u_curr, v)` and relay input `x_r`, the relay cleanly observes
`u_curr` while the destination observes `v` and either `some u_prev` (if `x_r = u_prev`) or `none`.
-/
@[expose] def coherentSwitchChannel (k : ℕ) :
    DiscreteRelayChannel (Fin k × Fin k × Bool) (Fin k) (Fin k) (Option (Fin k) × Bool) :=
  fun xs xr ↦ PMF.pure (xs.2.1, (if xs.1 = xr then some xs.1 else none, xs.2.2))

/-- Definitional unfolding of `coherentSwitchChannel`. -/
lemma coherentSwitchChannel_def (k : ℕ) :
    coherentSwitchChannel k = fun xs xr ↦
      PMF.pure (xs.2.1, (if xs.1 = xr then some xs.1 else none, xs.2.2)) := rfl

/-- Pointwise evaluation of `coherentSwitchChannel`. -/
@[simp, grind =]
theorem coherentSwitchChannel_apply (k : ℕ) (xs : Fin k × Fin k × Bool) (xr : Fin k) :
    coherentSwitchChannel k xs xr =
      PMF.pure (xs.2.1, (if xs.1 = xr then some xs.1 else none, xs.2.2)) := rfl

private noncomputable def cohMsgEquiv (k B : ℕ) :
    (Fin (B - 1) → Fin k) × (Fin B → Bool) ≃ Fin (k ^ (B - 1) * 2 ^ B) :=
  Fintype.equivFinOfCardEq (by simp)

private def cohRelayCode {k B : ℕ} (hk : 0 < k) (hB : 2 ≤ B) :
    RelayCode (Fin k × Fin k × Bool) (Fin k) (Fin k) (Option (Fin k) × Bool)
      B (k ^ (B - 1) * 2 ^ B) where
  encoder m i :=
    let uv := (cohMsgEquiv k B).symm m
    let u_prev : Fin k := if h0 : i.1 = 0 then ⟨0, hk⟩ else uv.1 ⟨i.1 - 1, by omega⟩
    let u_curr : Fin k := if hlast : i.1 + 1 < B then uv.1 ⟨i.1, by omega⟩ else ⟨0, hk⟩
    (u_prev, u_curr, uv.2 i)
  relayEncoder i hist :=
    if h0 : i.1 = 0 then ⟨0, hk⟩
    else hist ⟨i.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩
  decoder yd :=
    cohMsgEquiv k B
      (fun j : Fin (B - 1) ↦ (yd ⟨j.1 + 1, by omega⟩).1.getD ⟨0, hk⟩,
       fun i : Fin B ↦ (yd i).2)

private lemma relayMaxBlockError_cohRelayCode {k B : ℕ} (hk : 0 < k) (hB : 2 ≤ B) :
    relayMaxBlockError (coherentSwitchChannel k) (cohRelayCode hk hB) = 0 := by
  have hM : 0 < k ^ (B - 1) * 2 ^ B := by positivity
  refine le_antisymm ?_ (relayMaxBlockError_nonneg _ hM _)
  rw [relayMaxBlockError_le_iff _ hM]
  intro m
  let uv := (cohMsgEquiv k B).symm m
  let C := cohRelayCode hk hB
  let xr₀ : Fin B → Fin k := fun i ↦
    if h0 : i.1 = 0 then ⟨0, hk⟩ else uv.1 ⟨i.1 - 1, by omega⟩
  let yr₀ : Fin B → Fin k := fun i ↦
    if hlast : i.1 + 1 < B then uv.1 ⟨i.1, by omega⟩ else ⟨0, hk⟩
  let yd₀ : Fin B → Option (Fin k) × Bool := fun i ↦ (some (xr₀ i), uv.2 i)
  have henc : ∀ i : Fin B, C.encoder m i = (xr₀ i, yr₀ i, uv.2 i) := fun i ↦ rfl
  have hjoint1 : relayInducedJointPMF (coherentSwitchChannel k) B (C.encoder m) C.relayEncoder
      (xr₀, yr₀, yd₀) = 1 := by
    rw [relayInducedJointPMF_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hfr : xr₀ i =
        C.relayEncoder i (fun j : Fin i.1 ↦ yr₀ ⟨j.1, lt_trans j.2 i.isLt⟩) := by
      dsimp only [C, cohRelayCode, xr₀, yr₀]
      by_cases h0 : i.1 = 0
      · simp [h0]
      · have hi := i.isLt
        have hlt : i.1 - 1 + 1 < B := by omega
        simp [h0, hlt]
    rw [show (if xr₀ i = C.relayEncoder i (fun j : Fin i.1 ↦ yr₀ ⟨j.1, lt_trans j.2 i.isLt⟩)
        then coherentSwitchChannel k (C.encoder m i) (xr₀ i) (yr₀ i, yd₀ i) else 0) =
        coherentSwitchChannel k (C.encoder m i) (xr₀ i) (yr₀ i, yd₀ i) by simp [hfr]]
    rw [henc i, coherentSwitchChannel_apply, PMF.pure_apply]
    simp [yd₀]
  have hdest1 : relayDestChannel (coherentSwitchChannel k) B C.relayEncoder (C.encoder m) yd₀ =
      1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_
    rw [relayDestChannel_def, PMF.map_apply, tsum_fintype]
    exact le_trans (by simp [hjoint1])
      (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ (xr₀, yr₀, yd₀)))
  have hdec : C.decoder yd₀ = m := by
    dsimp only [C, cohRelayCode]
    have hfst : (fun j : Fin (B - 1) ↦ (yd₀ ⟨j.1 + 1, by omega⟩).1.getD ⟨0, hk⟩) = uv.1 := by
      ext j
      simp [yd₀, xr₀]
    have hsnd : (fun i : Fin B ↦ (yd₀ i).2) = uv.2 := by ext i; rfl
    rw [hfst, hsnd]
    exact (cohMsgEquiv k B).apply_symm_apply m
  have hcorr1 : 1 ≤ relayCorrectProb (coherentSwitchChannel k) C m := by
    rw [relayCorrectProb_def]
    calc (1 : ℝ) = (relayDestChannel (coherentSwitchChannel k) B
            C.relayEncoder (C.encoder m) yd₀).toReal := by simp [hdest1]
      _ = if C.decoder yd₀ = m
          then (relayDestChannel (coherentSwitchChannel k) B
            C.relayEncoder (C.encoder m) yd₀).toReal
          else 0 := by simp [hdec]
      _ ≤ ∑ yd : Fin B → Option (Fin k) × Bool,
            if C.decoder yd = m
            then (relayDestChannel (coherentSwitchChannel k) B
              C.relayEncoder (C.encoder m) yd).toReal
            else 0 := by
          refine Finset.single_le_sum
            (f := fun yd ↦ if C.decoder yd = m
              then (relayDestChannel (coherentSwitchChannel k) B
                C.relayEncoder (C.encoder m) yd).toReal
              else 0)
            (fun yd _ ↦ ?_) (Finset.mem_univ yd₀)
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  rw [relayCodeWordError_def]
  linarith

/-- Operational relay capacity of `coherentSwitchChannel k` is at least `Real.logb 2 k + 1` for
every `1 ≤ k`. -/
theorem log_two_coh_add_one_le_relayCapacity {k : ℕ} (hk : 1 ≤ k) :
    Real.logb 2 k + 1 ≤ relayCapacity (coherentSwitchChannel k) := by
  have hk0 : 0 < k := hk
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogk_nn : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) hk_real
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let R : ℝ := max 0 (Real.logb 2 k + 1 - ε / 2)
  have hR_ach : IsRelayAchievableRate (coherentSwitchChannel k) R := by
    have hR0 : 0 ≤ R := le_max_left 0 _
    obtain ⟨B₀, hB₀⟩ := exists_nat_gt (Real.logb 2 k / (ε / 2))
    let B : ℕ := max 2 (B₀ + 1)
    have hB2 : 2 ≤ B := le_max_left 2 _
    let M : ℕ → ℕ := fun n ↦ if n < B then (2 * k) ^ n else k ^ (n - 1) * 2 ^ n
    let C : ∀ n, RelayCode (Fin k × Fin k × Bool) (Fin k) (Fin k)
        (Option (Fin k) × Bool) n (M n) := fun n ↦
      if hnB : n < B then
        { encoder := fun _ _ ↦ (⟨0, hk0⟩, ⟨0, hk0⟩, false)
          relayEncoder := fun _ _ ↦ ⟨0, hk0⟩
          decoder := fun _ ↦ ⟨0, by simp only [M, hnB, ↓reduceIte]; positivity⟩ }
      else
        let h2n : 2 ≤ n := le_trans hB2 (le_of_not_gt hnB)
        let C₀ := cohRelayCode hk0 h2n
        { encoder := fun m ↦ C₀.encoder (Fin.cast (by simp only [M, hnB, ↓reduceIte]) m)
          relayEncoder := C₀.relayEncoder
          decoder := fun yd ↦ Fin.cast (by simp only [M, hnB, ↓reduceIte]) (C₀.decoder yd) }
    refine ⟨hR0, M, C, fun n hn1 ↦ ?_, ?_⟩
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      by_cases hnB : n < B
      · have hMn : M n = (2 * k) ^ n := by simp only [M, hnB, ↓reduceIte]
        have hMn_pos : 1 ≤ M n := by rw [hMn]; exact Nat.one_le_pow n (2 * k) (by omega)
        have hrate : R ≤ Real.logb 2 (M n) / (n : ℝ) := by
          have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
          have hlog_eq : Real.logb 2 (M n) = (n : ℝ) * (Real.logb 2 k + 1) := by
            rw [hMn, Nat.cast_pow, Real.logb_pow]
            push_cast
            rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
            ring
          rw [hlog_eq, mul_div_cancel_left₀ _ hn_pos.ne']
          refine max_le (by linarith) (by linarith)
        exact ⟨hMn_pos, hrate⟩
      · have h2n : 2 ≤ n := le_trans hB2 (le_of_not_gt hnB)
        have hMn : M n = k ^ (n - 1) * 2 ^ n := by simp only [M, hnB, ↓reduceIte]
        have hMn_pos : 1 ≤ M n := by
          rw [hMn]
          exact Nat.mul_pos (pow_pos hk0 _) (pow_pos (by norm_num) _)
        have hB_real : Real.logb 2 k / (ε / 2) < (n : ℝ) :=
          hB₀.trans (by exact_mod_cast (show B₀ < n by omega))
        have heps_n : Real.logb 2 k / (n : ℝ) < ε / 2 :=
          (div_lt_iff₀ hn_pos).mpr (by
            have h1 := (div_lt_iff₀ (half_pos hε)).mp hB_real
            linarith)
        have hlog_eq : Real.logb 2 (M n) = ((n - 1 : ℕ) : ℝ) * Real.logb 2 k + (n : ℝ) := by
          rw [hMn, Nat.cast_mul, Real.logb_mul (by positivity) (by positivity),
            Nat.cast_pow, Nat.cast_pow, Real.logb_pow, Real.logb_pow]
          norm_num
        have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn1, Nat.cast_one]
        have hdiv_eq : Real.logb 2 (M n) / (n : ℝ) =
            Real.logb 2 k + 1 - Real.logb 2 k / (n : ℝ) := by
          rw [hlog_eq, hn1_cast]
          field_simp
          ring
        have hrate : R ≤ Real.logb 2 (M n) / (n : ℝ) := by
          rw [hdiv_eq]
          refine max_le (by
            have hlt : Real.logb 2 k / (n : ℝ) ≤ Real.logb 2 k :=
              div_le_self hlogk_nn (by exact_mod_cast hn1)
            linarith) (by linarith)
        exact ⟨hMn_pos, hrate⟩
    · have hev0 : ∀ᶠ n : ℕ in Filter.atTop,
          relayMaxBlockError (coherentSwitchChannel k) (C n) = 0 := by
        filter_upwards [Filter.eventually_ge_atTop B] with n hn
        have hnB : ¬ n < B := not_lt_of_ge hn
        have h2n : 2 ≤ n := le_trans hB2 hn
        have hC_eq : ∀ m yd,
            (if (C n).decoder yd = m
              then (relayDestChannel (coherentSwitchChannel k) n
                (C n).relayEncoder ((C n).encoder m) yd).toReal
              else 0) =
            (if (cohRelayCode hk0 h2n).decoder yd =
                Fin.cast (by simp only [M, hnB, ↓reduceIte]) m
              then (relayDestChannel (coherentSwitchChannel k) n
                (cohRelayCode hk0 h2n).relayEncoder
                ((cohRelayCode hk0 h2n).encoder
                  (Fin.cast (by simp only [M, hnB, ↓reduceIte]) m)) yd).toReal
              else 0) := by
          intro m yd
          have hdec_eq : ((C n).decoder yd = m) ↔
              ((cohRelayCode hk0 h2n).decoder yd =
                Fin.cast (by simp only [M, hnB, ↓reduceIte]) m) := by
            dsimp only [C]
            rw [dite_eq_right fun h ↦ False.elim (hnB h)]
            exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
              fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hrel : (C n).relayEncoder = (cohRelayCode hk0 h2n).relayEncoder := by
            dsimp only [C]; rw [dite_eq_right fun h ↦ False.elim (hnB h)]
          have henc : (C n).encoder m =
              (cohRelayCode hk0 h2n).encoder
                (Fin.cast (by simp only [M, hnB, ↓reduceIte]) m) := by
            dsimp only [C]; rw [dite_eq_right fun h ↦ False.elim (hnB h)]
          simp only [hdec_eq, hrel, henc]
        have herr_le : relayMaxBlockError (coherentSwitchChannel k) (C n) ≤ 0 := by
          have hM_pos : 0 < M n := by
            simp only [M, hnB, ↓reduceIte]
            exact Nat.mul_pos (pow_pos hk0 _) (pow_pos (by norm_num) _)
          rw [relayMaxBlockError_le_iff _ hM_pos]
          intro m
          have hm₀ := (relayMaxBlockError_le_iff (coherentSwitchChannel k)
            (Nat.mul_pos (pow_pos hk0 _) (pow_pos (by norm_num) _))
            (cohRelayCode hk0 h2n)).mp
            (relayMaxBlockError_cohRelayCode hk0 h2n).le
            (Fin.cast (by simp only [M, hnB, ↓reduceIte]) m)
          rw [relayCodeWordError_def, relayCorrectProb_def] at hm₀ ⊢
          simp_rw [hC_eq m]
          exact hm₀
        exact le_antisymm herr_le
          (relayMaxBlockError_nonneg _
            (by simp only [M, hnB, ↓reduceIte]
                exact Nat.mul_pos (pow_pos hk0 _) (pow_pos (by norm_num) _)) _)
      exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
  have hcap_ge : R ≤ relayCapacity (coherentSwitchChannel k) := by
    rw [relayCapacity_def]
    exact le_csSup (bddAbove_isRelayAchievableRate _) hR_ach
  linarith [le_max_right (0 : ℝ) (Real.logb 2 k + 1 - ε / 2)]

end SwitchChannelAndAchievability

/-! ### Single-letter rate upper bounds on `coherentSwitchChannel` -/

section SingleLetterUpperBounds

/-- Under `forJointPMF`, `\hat{Y}_r` is conditionally independent of `(X_s, Y_r, Y_d)` given
`X_r` (`forJointPMF W P` factors as `P.inputPMF (xs, xr) * W xs xr (yr, yd) * P.compPrior xr yhat`).
-/
theorem forJointPMF_eq_product {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat] [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (xs : X_s) (xr : X_r) (yhat : Y_hat) (yr : Y_r) (yd : Y_d) :
    (forJointPMF W P (xs, xr, yhat, yr, yd)).toReal =
      (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd)).toReal *
        (P.compPrior xr yhat).toReal := by
  rw [forJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
  by_cases hxr : (∑ xs' : X_s, (P.inputPMF (xs', xr)).toReal) = 0
  · have hxs0 : (P.inputPMF (xs, xr)).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hxr xs
        (Finset.mem_univ xs)
    simp [hxs0]
  · set q : PMF Y_r := relayMarginalRelayChannel W P xr
    by_cases hq0 : (q yr).toReal = 0
    · have hnum0 : (∑ xs' : X_s, ∑ yd' : Y_d,
          (P.inputPMF (xs', xr)).toReal * (W xs' xr (yr, yd')).toReal) /
          (∑ xs' : X_s, (P.inputPMF (xs', xr)).toReal) = 0 := by
        simpa [q] using (relayMarginalRelayChannel_apply W P xr hxr yr).symm.trans hq0
      have hnum_zero : (∑ xs' : X_s, ∑ yd' : Y_d,
          (P.inputPMF (xs', xr)).toReal * (W xs' xr (yr, yd')).toReal) = 0 := by
        rcases div_eq_zero_iff.mp hnum0 with h | h
        · exact h
        · exact False.elim (hxr h)
      have hterm0 :
          ∑ yd' : Y_d, (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd')).toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity).mp hnum_zero xs (Finset.mem_univ xs)
      have hpair0 : (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd)).toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hterm0 yd
          (Finset.mem_univ yd)
      simp [hpair0]
    · have hden : (∑ yh : Y_hat, (P.compPrior xr yh).toReal * (q yr).toReal) = (q yr).toReal := by
        rw [← Finset.sum_mul, (P.compPrior xr).sum_toReal_eq_one, one_mul]
      have hden_ne : (∑ yh : Y_hat, (P.compPrior xr yh).toReal * (q yr).toReal) ≠ 0 := by
        rw [hden]; exact hq0
      rw [toReal_bayesPosterior_apply (P.compPrior xr) (fun _ ↦ q) yr hden_ne yhat, hden,
        mul_div_cancel_right₀ _ hq0]

/-- Under `forJointPMF`, `I_{\mathrm{for}}(\hat{Y}_r ; Y_r | X_r) = 0` identically for every
relay channel and compress-forward triple (`achievabilitytake2.tex:72`). -/
theorem forJointPMF_condMutualInfo_yhat_yr_eq_zero {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
      (fun z ↦ z.2.1) = 0 := by
  classical
  refine pmfCondMutualInfo_eq_zero_of_indep _ _ _ _ fun yh yr xr ↦ ?_
  let A : X_r → Y_r → ℝ := fun xr' yr' ↦
    ∑ xs' : X_s, ∑ yd' : Y_d, (P.inputPMF (xs', xr')).toReal * (W xs' xr' (yr', yd')).toReal
  let B : X_r → ℝ := fun xr' ↦ ∑ yr' : Y_r, A xr' yr'
  have h1 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
      if z.2.2.1 = yh ∧ z.2.2.2.1 = yr ∧ z.2.1 = xr
      then (forJointPMF W P z).toReal else 0) = (P.compPrior xr yh).toReal * A xr yr := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, _, h⟩ ↦ False.elim (hxr' h)) (by simp)]
    have hsum : (∑ xs : X_s, ∑ yh' : Y_hat, ∑ yr' : Y_r, ∑ yd : Y_d,
        if yh' = yh ∧ yr' = yr ∧ xr = xr
        then (forJointPMF W P (xs, xr, yh', yr', yd)).toReal else 0) =
        (P.compPrior xr yh).toReal * A xr yr := by
      simp only [and_true]
      trans ∑ xs : X_s, ∑ yd : Y_d, (forJointPMF W P (xs, xr, yh, yr, yd)).toReal
      · refine Finset.sum_congr rfl fun xs _ ↦ ?_
        rw [Finset.sum_eq_single yh (fun yh' _ hyh' ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦
            ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ False.elim (hyh' h)) (by simp)]
        rw [Finset.sum_eq_single yr (fun yr' _ hyr' ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ False.elim (hyr' h)) (by simp)]
        simp
      · simp_rw [forJointPMF_eq_product, ← Finset.sum_mul, mul_comm _ (P.compPrior xr yh).toReal]
        rfl
    simpa only [Finset.sum_comm (s := (Finset.univ : Finset X_s))
      (t := (Finset.univ : Finset Y_hat))] using hsum
  have h2 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
      if z.2.1 = xr then (forJointPMF W P z).toReal else 0) = B xr := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hxr' h)) (by simp)]
    simp only [↓reduceIte, forJointPMF_eq_product]
    have hsum_yh : ∀ xs : X_s, ∑ yh' : Y_hat, ∑ yr' : Y_r, ∑ yd' : Y_d,
        (P.inputPMF (xs, xr)).toReal * (W xs xr (yr', yd')).toReal *
          (P.compPrior xr yh').toReal =
        ∑ yr' : Y_r, ∑ yd' : Y_d,
          (P.inputPMF (xs, xr)).toReal * (W xs xr (yr', yd')).toReal := fun xs ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yr' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yd' _ ↦ ?_
      rw [← Finset.mul_sum, (P.compPrior xr).sum_toReal_eq_one, mul_one]
    simp_rw [hsum_yh]
    rw [Finset.sum_comm]
  have h3 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
      if z.2.2.1 = yh ∧ z.2.1 = xr then (forJointPMF W P z).toReal else 0) =
      (P.compPrior xr yh).toReal * B xr := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ False.elim (hxr' h)) (by simp)]
    trans ∑ xs : X_s, ∑ yr' : Y_r, ∑ yd' : Y_d, (forJointPMF W P (xs, xr, yh, yr', yd')).toReal
    · refine Finset.sum_congr rfl fun xs _ ↦ ?_
      rw [Finset.sum_eq_single yh (fun yh' _ hyh' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ False.elim (hyh' h)) (by simp)]
      simp
    · simp_rw [forJointPMF_eq_product, ← Finset.sum_mul, mul_comm _ (P.compPrior xr yh).toReal]
      congr 1
      rw [Finset.sum_comm]
  have h4 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
      if z.2.2.2.1 = yr ∧ z.2.1 = xr then (forJointPMF W P z).toReal else 0) = A xr yr := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ False.elim (hxr' h)) (by simp)]
    trans ∑ xs : X_s, ∑ yh' : Y_hat, ∑ yd' : Y_d,
        (forJointPMF W P (xs, xr, yh', yr, yd')).toReal
    · refine Finset.sum_congr rfl fun xs _ ↦ Finset.sum_congr rfl fun yh' _ ↦ ?_
      rw [Finset.sum_eq_single yr (fun yr' _ hyr' ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ False.elim (hyr' h)) (by simp)]
      simp
    · have hsum_yh : ∀ xs : X_s, ∑ yh' : Y_hat, ∑ yd' : Y_d,
          (forJointPMF W P (xs, xr, yh', yr, yd')).toReal =
          ∑ yd' : Y_d, (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd')).toReal := fun xs ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun yd' _ ↦ ?_
        simp_rw [forJointPMF_eq_product, ← Finset.mul_sum,
          (P.compPrior xr).sum_toReal_eq_one, mul_one]
      simp_rw [hsum_yh]
      rfl
  rw [h1, h2, h3, h4]
  ring

private lemma pmfCondMutualInfo_forJointPMF_xs_yhat_eq_zero {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1) (fun z ↦ z.2.2.1) (fun z ↦ z.2.1) = 0 := by
  classical
  refine pmfCondMutualInfo_eq_zero_of_indep _ _ _ _ fun xs yh xr ↦ ?_
  let B : X_r → ℝ := fun xr' ↦ ∑ xs' : X_s, (P.inputPMF (xs', xr')).toReal
  have h1 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
      if z.1 = xs ∧ z.2.2.1 = yh ∧ z.2.1 = xr
      then (forJointPMF W P z).toReal else 0) =
      (P.inputPMF (xs, xr)).toReal * (P.compPrior xr yh).toReal := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single xs (fun xs' _ hxs' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ False.elim (hxs' h)) (by simp)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, _, h⟩ ↦ False.elim (hxr' h)) (by simp)]
    rw [Finset.sum_eq_single yh (fun yh' _ hyh' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, h, _⟩ ↦ False.elim (hyh' h)) (by simp)]
    simp only [true_and, ↓reduceIte, forJointPMF_eq_product, ← Finset.sum_mul]
    have hW1 : (∑ yr' : Y_r, ∑ yd' : Y_d, (W xs xr (yr', yd')).toReal) = 1 := by
      simpa only [Fintype.sum_prod_type] using (W xs xr).sum_toReal_eq_one
    have hW : (∑ yr' : Y_r, ∑ yd' : Y_d,
        (P.inputPMF (xs, xr)).toReal * (W xs xr (yr', yd')).toReal) =
        (P.inputPMF (xs, xr)).toReal := by
      simp_rw [← Finset.mul_sum, hW1, mul_one]
    rw [hW]
  have h2 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
      if z.2.1 = xr then (forJointPMF W P z).toReal else 0) = B xr := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hxr' h)) (by simp)]
    simp only [↓reduceIte, forJointPMF_eq_product]
    refine Finset.sum_congr rfl fun xs' _ ↦ ?_
    rw [Finset.sum_comm]
    have hsum_in : ∀ yr' : Y_r, (∑ yh' : Y_hat, ∑ yd' : Y_d,
        (P.inputPMF (xs', xr)).toReal * (W xs' xr (yr', yd')).toReal *
          (P.compPrior xr yh').toReal) =
        ∑ yd' : Y_d, (P.inputPMF (xs', xr)).toReal * (W xs' xr (yr', yd')).toReal := fun yr' ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yd' _ ↦ ?_
      rw [← Finset.mul_sum, (P.compPrior xr).sum_toReal_eq_one, mul_one]
    simp_rw [hsum_in, ← Finset.mul_sum]
    have hW1 : (∑ yr' : Y_r, ∑ yd' : Y_d, (W xs' xr (yr', yd')).toReal) = 1 := by
      simpa only [Fintype.sum_prod_type] using (W xs' xr).sum_toReal_eq_one
    rw [hW1, mul_one]
  have h3 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
      if z.1 = xs ∧ z.2.1 = xr then (forJointPMF W P z).toReal else 0) =
      (P.inputPMF (xs, xr)).toReal := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single xs (fun xs' _ hxs' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ False.elim (hxs' h)) (by simp)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ False.elim (hxr' h)) (by simp)]
    simp only [and_self, ↓reduceIte, forJointPMF_eq_product]
    rw [Finset.sum_comm]
    have hsum_in : ∀ yr' : Y_r, (∑ yh' : Y_hat, ∑ yd' : Y_d,
        (P.inputPMF (xs, xr)).toReal * (W xs xr (yr', yd')).toReal *
          (P.compPrior xr yh').toReal) =
        ∑ yd' : Y_d, (P.inputPMF (xs, xr)).toReal * (W xs xr (yr', yd')).toReal := fun yr' ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yd' _ ↦ ?_
      rw [← Finset.mul_sum, (P.compPrior xr).sum_toReal_eq_one, mul_one]
    simp_rw [hsum_in, ← Finset.mul_sum]
    have hW1 : (∑ yr' : Y_r, ∑ yd' : Y_d, (W xs xr (yr', yd')).toReal) = 1 := by
      simpa only [Fintype.sum_prod_type] using (W xs xr).sum_toReal_eq_one
    rw [hW1, mul_one]
  have h4 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
      if z.2.2.1 = yh ∧ z.2.1 = xr then (forJointPMF W P z).toReal else 0) =
      (P.compPrior xr yh).toReal * B xr := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ False.elim (hxr' h)) (by simp)]
    trans ∑ xs' : X_s, ∑ yr' : Y_r, ∑ yd' : Y_d, (forJointPMF W P (xs', xr, yh, yr', yd')).toReal
    · refine Finset.sum_congr rfl fun xs' _ ↦ ?_
      rw [Finset.sum_eq_single yh (fun yh' _ hyh' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ False.elim (hyh' h)) (by simp)]
      simp
    · simp_rw [forJointPMF_eq_product, ← Finset.sum_mul, mul_comm _ (P.compPrior xr yh).toReal]
      congr 1
      refine Finset.sum_congr rfl fun xs' _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      have hW1 : (∑ yr' : Y_r, ∑ yd' : Y_d, (W xs' xr (yr', yd')).toReal) = 1 := by
        simpa only [Fintype.sum_prod_type] using (W xs' xr).sum_toReal_eq_one
      rw [hW1, mul_one]
  rw [h1, h2, h3, h4]
  ring

private lemma pmfCondMutualInfo_eq_zero_of_determined {Ω A B C : Type*}
    [Finite Ω] [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (A_rv : Ω → A) (U : Ω → B) (Z : Ω → C) (φ : C → B)
    (hdet : ∀ ω : Ω, (p ω).toReal ≠ 0 → U ω = φ (Z ω)) :
    pmfCondMutualInfo p A_rv U Z = 0 := by
  classical
  let _ := Fintype.ofFinite Ω
  refine pmfCondMutualInfo_eq_zero_of_indep p A_rv U Z fun a b c ↦ ?_
  by_cases hb : b = φ c
  · subst hb
    have hs1 : (∑ ω : Ω, if A_rv ω = a ∧ U ω = φ c ∧ Z ω = c then (p ω).toReal else 0) =
        ∑ ω : Ω, if A_rv ω = a ∧ Z ω = c then (p ω).toReal else 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hp0 : (p ω).toReal = 0
      · simp [hp0]
      · by_cases hzc : Z ω = c
        · simp [hdet ω hp0, hzc]
        · simp [hzc]
    have hs2 : (∑ ω : Ω, if U ω = φ c ∧ Z ω = c then (p ω).toReal else 0) =
        ∑ ω : Ω, if Z ω = c then (p ω).toReal else 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hp0 : (p ω).toReal = 0
      · simp [hp0]
      · by_cases hzc : Z ω = c
        · simp [hdet ω hp0, hzc]
        · simp [hzc]
    rw [hs1, hs2, mul_comm]
  · have hz1 : (∑ ω : Ω, if A_rv ω = a ∧ U ω = b ∧ Z ω = c then (p ω).toReal else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      split_ifs with h
      · by_contra hp0
        exact hb (h.2.1.symm.trans (hdet ω hp0 |>.trans (congrArg φ h.2.2)))
      · rfl
    have hz2 : (∑ ω : Ω, if U ω = b ∧ Z ω = c then (p ω).toReal else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      split_ifs with h
      · by_contra hp0
        exact hb (h.1.symm.trans (hdet ω hp0 |>.trans (congrArg φ h.2)))
      · rfl
    rw [hz1, hz2, zero_mul, mul_zero]

/-- On `coherentSwitchChannel k`, `I_{\mathrm{for}}(X_s ; \hat{Y}_r, Y_d | X_r) ≤ 2` for every
`CFScheme` (including non-independent inputs). -/
theorem pmfCondMutualInfo_coh_for_le_two {k : ℕ} [NeZero k] {Y_hat : Type*}
    [Fintype Y_hat] [Nonempty Y_hat]
    (P : CFScheme (Fin k × Fin k × Bool) (Fin k) (Fin k) Y_hat) :
    pmfCondMutualInfo (forJointPMF (coherentSwitchChannel k) P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) ≤ 2 := by
  let W := coherentSwitchChannel k
  let J := forJointPMF W P
  have hchain : pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) =
      pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.1) (fun z ↦ z.2.1) +
        pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.2.2) (fun z ↦ (z.2.2.1, z.2.1)) :=
    pmfCondMutualInfo_prod_right J _ _ _ _
  have h0 : pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.1) (fun z ↦ z.2.1) = 0 :=
    pmfCondMutualInfo_forJointPMF_xs_yhat_eq_zero W P
  rw [hchain, h0, zero_add]
  let B_rv : (Fin k × Fin k × Bool) × Fin k × Y_hat × Fin k × (Option (Fin k) × Bool) →
      Bool × Bool := fun z ↦ (decide (z.2.2.2.2.1 = some z.2.1), z.2.2.2.2.2)
  have hle_B : pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.2.2) (fun z ↦ (z.2.2.1, z.2.1)) ≤
      pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ (B_rv z, z.2.2.2.2)) (fun z ↦ (z.2.2.1, z.2.1)) :=
    by
    let φ := fun p : (Bool × Bool) × (Option (Fin k) × Bool) ↦ p.2
    change pmfCondMutualInfo J (fun z ↦ z.1) (φ ∘ fun z ↦ (B_rv z, z.2.2.2.2))
      (fun z ↦ (z.2.2.1, z.2.1)) ≤ _
    exact pmfCondMutualInfo_comp_right_le J (fun z ↦ z.1)
      (fun z ↦ (B_rv z, z.2.2.2.2)) φ (fun z ↦ (z.2.2.1, z.2.1))
  have hchainB :
      pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ (B_rv z, z.2.2.2.2)) (fun z ↦ (z.2.2.1, z.2.1)) =
        pmfCondMutualInfo J (fun z ↦ z.1) B_rv (fun z ↦ (z.2.2.1, z.2.1)) +
        pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.2.2)
          (fun z ↦ (B_rv z, (z.2.2.1, z.2.1))) :=
    pmfCondMutualInfo_prod_right J _ _ _ _
  have hdet0 : pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.2.2)
      (fun z ↦ (B_rv z, (z.2.2.1, z.2.1))) = 0 := by
    refine pmfCondMutualInfo_eq_zero_of_determined J _ _ _
      (fun c : (Bool × Bool) × (Y_hat × Fin k) ↦
        (if c.1.1 then some c.2.2 else none, c.1.2)) fun z hz ↦ ?_
    rw [forJointPMF_eq_product] at hz
    have hW_ne : (W z.1 z.2.1 (z.2.2.2.1, z.2.2.2.2)).toReal ≠ 0 := by
      intro hw; simp [hw] at hz
    have hW_pos : W z.1 z.2.1 (z.2.2.2.1, z.2.2.2.2) ≠ 0 := by
      intro hw; exact hW_ne (by simp [hw])
    dsimp only [W] at hW_pos
    rw [coherentSwitchChannel_apply, PMF.pure_apply] at hW_pos
    have heq : (z.2.2.2.1, z.2.2.2.2) =
        (z.1.2.1, (if z.1.1 = z.2.1 then some z.1.1 else none, z.1.2.2)) := by
      by_contra hne
      exact hW_pos (by simp [hne])
    have hyd : z.2.2.2.2 =
        (if z.1.1 = z.2.1 then some z.1.1 else none, z.1.2.2) := (Prod.mk.inj heq).2
    by_cases hxr : z.1.1 = z.2.1
    · simp [B_rv, hyd, hxr]
    · simp [B_rv, hyd, hxr]
  have hB_le : pmfCondMutualInfo J (fun z ↦ z.1) B_rv (fun z ↦ (z.2.2.1, z.2.1)) ≤ 2 := by
    rw [pmfCondMutualInfo_comm, pmfCondMutualInfo_eq_sub]
    have h1 := pmfCondEntropy_le_logb_card J B_rv (fun z ↦ (z.2.2.1, z.2.1))
    have h2 := pmfCondEntropy_nonneg J B_rv (fun z ↦ (z.1, (z.2.2.1, z.2.1)))
    have hcard : Real.logb 2 (Fintype.card (Bool × Bool) : ℝ) = 2 := by
      rw [Fintype.card_prod, Fintype.card_bool]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    linarith
  linarith

/-- Decode-forward rate of `coherentSwitchChannel k` is at most `Real.logb 2 k`. -/
theorem decodeForwardRate_coh_le {k : ℕ} [NeZero k] :
    decodeForwardRate (coherentSwitchChannel k) ≤ Real.logb 2 k := by
  rw [decodeForwardRate_def]
  set S := {r : ℝ | ∃ p : PMF ((Fin k × Fin k × Bool) × Fin k),
    r = min (pmfCondMutualInfo (relayJointPMF (coherentSwitchChannel k) p)
        (fun z ↦ z.1) (fun z ↦ z.2.2.1) (fun z ↦ z.2.1))
      (pmfPairMutualInfo (relayJointPMF (coherentSwitchChannel k) p)
        (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2))}
  rcases S.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Real.sSup_empty]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast NeZero.pos k)
  · refine csSup_le hne ?_
    rintro r ⟨p, rfl⟩
    refine (min_le_left _ _).trans ?_
    rw [pmfCondMutualInfo_comm, pmfCondMutualInfo_eq_sub]
    have h1 := pmfCondEntropy_le_logb_card (relayJointPMF (coherentSwitchChannel k) p)
      (fun z ↦ z.2.2.1) (fun z ↦ z.2.1)
    have h2 := pmfCondEntropy_nonneg (relayJointPMF (coherentSwitchChannel k) p)
      (fun z ↦ z.2.2.1) (fun z ↦ (z.1, z.2.1))
    simp only [Fintype.card_fin] at h1
    linarith

/-- Coordinated compress-forward rate of `coherentSwitchChannel k` is at most `2` bits. -/
theorem coordinatedCFRate_coh_le {k : ℕ} [NeZero k] :
    coordinatedCFRate (coherentSwitchChannel k) ≤ 2 := by
  rw [coordinatedCFRate_def]
  set S := {r : ℝ | ∃ P : CFScheme (Fin k × Fin k × Bool) (Fin k) (Fin k) (Fin k),
    CorFeasible (coherentSwitchChannel k) P ∧
    r = pmfCondMutualInfo (forJointPMF (coherentSwitchChannel k) P)
      (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)}
  rcases S.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Real.sSup_empty]; norm_num
  · refine csSup_le hne ?_
    rintro r ⟨P, _, rfl⟩
    exact pmfCondMutualInfo_coh_for_le_two P

private lemma negMulLog_le_exp_neg_one {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ Real.exp (-1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.exp_pos (-1) |>.le]
  · have ht_pos : 0 < 1 / (Real.exp 1 * x) := by positivity
    have hlog := Real.log_le_sub_one_of_pos ht_pos
    rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hx_pos.ne', Real.log_exp] at hlog
    have hlog' : -1 - Real.log x ≤ (Real.exp 1 * x)⁻¹ - 1 := by linarith
    have hmul : x * (-1 - Real.log x) ≤ x * ((Real.exp 1 * x)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog' hx_pos.le
    have hsimp : x * ((Real.exp 1 * x)⁻¹ - 1) = (Real.exp 1)⁻¹ - x := by
      field_simp
    rw [hsimp, ← Real.exp_neg] at hmul
    rw [Real.negMulLog_def]
    linarith

private lemma negMulLog_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ 2 * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
    rw [Real.log_inv, Real.log_sqrt hx_pos.le] at hlog
    have hlog' : -(2⁻¹ * Real.log x) ≤ (Real.sqrt x)⁻¹ - 1 := by linarith
    have hmul : 2 * x * (-(2⁻¹ * Real.log x)) ≤ 2 * x * ((Real.sqrt x)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog' (by positivity)
    have hlhs : 2 * x * (-(2⁻¹ * Real.log x)) = Real.negMulLog x := by
      rw [Real.negMulLog_def]; ring
    have hrhs : 2 * x * ((Real.sqrt x)⁻¹ - 1) = 2 * Real.sqrt x - 2 * x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      calc 2 * x * ((Real.sqrt x)⁻¹ - 1)
          = 2 * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ - 2 * x := by rw [hsq]; ring
        _ = 2 * Real.sqrt x - 2 * x := by field_simp
    linarith

private lemma sum_sqrt_mul_le_one {ι : Type*} [Fintype ι] (α β : ι → ℝ)
    (hα0 : ∀ i, 0 ≤ α i) (hβ0 : ∀ i, 0 ≤ β i)
    (hα1 : ∑ i : ι, α i = 1) (hβ1 : ∑ i : ι, β i = 1) :
    ∑ i : ι, Real.sqrt (α i * β i) ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : ι ↦ Real.sqrt (α i)) (fun i : ι ↦ Real.sqrt (β i))
  have hsq_eq : (∑ i : ι, Real.sqrt (α i) * Real.sqrt (β i)) =
      ∑ i : ι, Real.sqrt (α i * β i) :=
    Finset.sum_congr rfl fun i _ ↦ (Real.sqrt_mul (hα0 i) (β i)).symm
  have ha_sq : (∑ i : ι, Real.sqrt (α i) ^ 2) = 1 := by
    simpa [Real.sq_sqrt (hα0 _)] using hα1
  have hb_sq : (∑ i : ι, Real.sqrt (β i) ^ 2) = 1 := by
    simpa [Real.sq_sqrt (hβ0 _)] using hβ1
  rw [hsq_eq, ha_sq, hb_sq, mul_one] at hcs
  nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun i _ ↦
    Real.sqrt_nonneg (α i * β i)]

private lemma pmfCondMutualInfo_cf_markov_le {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (hind_lt : pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
        (fun z ↦ z.2.1) <
      pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2)) :
    pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
        (fun z ↦ z.2.1) ≤
      pmfCondEntropy (cfJointPMF W P) (fun z ↦ z.2.2.2.2) (fun _ ↦ ()) := by
  let J := cfJointPMF W P
  have hmarkov0 : pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ (z.1, z.2.2.2.2))
      (fun z ↦ (z.2.2.2.1, z.2.1)) = 0 := by
    classical
    refine pmfCondMutualInfo_eq_zero_of_indep J _ _ _ fun yh ⟨xs, yd⟩ ⟨yr, xr⟩ ↦ ?_
    let A : X_s → Y_d → ℝ := fun xs' yd' ↦
      (P.inputPMF (xs', xr)).toReal * (W xs' xr (yr, yd')).toReal
    let Kval : ℝ :=
      (bayesPosterior (P.compPrior xr) (fun yh' ↦ P.revComp yh' xr) yr yh).toReal
    let S : ℝ := ∑ xs' : X_s, ∑ yd' : Y_d, A xs' yd'
    have h1 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
        if z.2.2.1 = yh ∧ (z.1, z.2.2.2.2) = (xs, yd) ∧ (z.2.2.2.1, z.2.1) = (yr, xr)
        then (J z).toReal else 0) = A xs yd * Kval := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single xs (fun xs' _ hxs' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨_, hsd, _⟩ ↦ False.elim (hxs' (Prod.mk.inj hsd).1)) (by simp)]
      rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨_, _, hrx⟩ ↦ False.elim (hxr' (Prod.mk.inj hrx).2)) (by simp)]
      rw [Finset.sum_eq_single yh (fun yh' _ hyh' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ False.elim (hyh' h)) (by simp)]
      rw [Finset.sum_eq_single yr (fun yr' _ hyr' ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, _, hrx⟩ ↦ False.elim (hyr' (Prod.mk.inj hrx).1)) (by simp)]
      rw [Finset.sum_eq_single yd (fun yd' _ hyd' ↦
        ite_eq_right_iff.mpr fun ⟨_, hsd, _⟩ ↦ False.elim (hyd' (Prod.mk.inj hsd).2)) (by simp)]
      simp [J, cfJointPMF_apply, ENNReal.toReal_mul, A, Kval]
    have h2 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
        if (z.2.2.2.1, z.2.1) = (yr, xr) then (J z).toReal else 0) = S := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun hrx ↦ False.elim (hxr' (Prod.mk.inj hrx).2)) (by simp)]
      trans ∑ xs' : X_s, ∑ yh' : Y_hat, ∑ yd' : Y_d, (J (xs', xr, yh', yr, yd')).toReal
      · refine Finset.sum_congr rfl fun xs' _ ↦ Finset.sum_congr rfl fun yh' _ ↦ ?_
        rw [Finset.sum_eq_single yr (fun yr' _ hyr' ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun hrx ↦ False.elim (hyr' (Prod.mk.inj hrx).1)) (by simp)]
        simp
      · refine Finset.sum_congr rfl fun xs' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun yd' _ ↦ ?_
        simp_rw [J, cfJointPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
          (bayesPosterior (P.compPrior xr) (fun yh ↦ P.revComp yh xr) yr).sum_toReal_eq_one,
          mul_one]
        rfl
    have h3 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
        if z.2.2.1 = yh ∧ (z.2.2.2.1, z.2.1) = (yr, xr) then (J z).toReal else 0) = S * Kval := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨_, hrx⟩ ↦ False.elim (hxr' (Prod.mk.inj hrx).2)) (by simp)]
      trans ∑ xs' : X_s, ∑ yd' : Y_d, (J (xs', xr, yh, yr, yd')).toReal
      · refine Finset.sum_congr rfl fun xs' _ ↦ ?_
        rw [Finset.sum_eq_single yh (fun yh' _ hyh' ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦
            ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ False.elim (hyh' h)) (by simp)]
        rw [Finset.sum_eq_single yr (fun yr' _ hyr' ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨_, hrx⟩ ↦ False.elim (hyr' (Prod.mk.inj hrx).1)) (by simp)]
        simp
      · simp_rw [J, cfJointPMF_apply, ENNReal.toReal_mul, ← Finset.sum_mul]
        rfl
    have h4 : (∑ z : X_s × X_r × Y_hat × Y_r × Y_d,
        if (z.1, z.2.2.2.2) = (xs, yd) ∧ (z.2.2.2.1, z.2.1) = (yr, xr)
        then (J z).toReal else 0) = A xs yd := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single xs (fun xs' _ hxs' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨hsd, _⟩ ↦ False.elim (hxs' (Prod.mk.inj hsd).1)) (by simp)]
      rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨_, hrx⟩ ↦ False.elim (hxr' (Prod.mk.inj hrx).2)) (by simp)]
      trans ∑ yh' : Y_hat, (J (xs, xr, yh', yr, yd)).toReal
      · refine Finset.sum_congr rfl fun yh' _ ↦ ?_
        rw [Finset.sum_eq_single yr (fun yr' _ hyr' ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨_, hrx⟩ ↦ False.elim (hyr' (Prod.mk.inj hrx).1)) (by simp)]
        rw [Finset.sum_eq_single yd (fun yd' _ hyd' ↦
          ite_eq_right_iff.mpr fun ⟨hsd, _⟩ ↦ False.elim (hyd' (Prod.mk.inj hsd).2)) (by simp)]
        simp
      · simp_rw [J, cfJointPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
          (bayesPosterior (P.compPrior xr) (fun yh ↦ P.revComp yh xr) yr).sum_toReal_eq_one,
          mul_one]
        rfl
    rw [h1, h2, h3, h4]
    ring
  have hwayA : pmfCondMutualInfo J (fun z ↦ z.2.2.1)
      (fun z ↦ (z.2.2.2.1, (z.1, z.2.2.2.2))) (fun z ↦ z.2.1) =
      pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) := by
    rw [pmfCondMutualInfo_prod_right J, hmarkov0, add_zero]
  have hwayB : pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.2.2, z.2.1)) ≤
      pmfCondMutualInfo J (fun z ↦ z.2.2.1)
        (fun z ↦ (z.2.2.2.2, (z.1, z.2.2.2.1))) (fun z ↦ z.2.1) := by
    have h1 : pmfCondMutualInfo J (fun z ↦ z.2.2.1)
        (fun z ↦ (z.2.2.2.2, (z.1, z.2.2.2.1))) (fun z ↦ z.2.1) =
        pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.1) +
        pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ (z.1, z.2.2.2.1))
          (fun z ↦ (z.2.2.2.2, z.2.1)) :=
      pmfCondMutualInfo_prod_right J _ _ _ _
    have h2 : pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ (z.1, z.2.2.2.1))
          (fun z ↦ (z.2.2.2.2, z.2.1)) =
        pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ z.1) (fun z ↦ (z.2.2.2.2, z.2.1)) +
        pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
          (fun z ↦ (z.1, (z.2.2.2.2, z.2.1))) :=
      pmfCondMutualInfo_prod_right J _ _ _ _
    have hnn1 := pmfCondMutualInfo_nonneg J (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.1)
    have hnn2 := pmfCondMutualInfo_nonneg J (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
      (fun z ↦ (z.1, (z.2.2.2.2, z.2.1)))
    linarith
  have hreidx_triple :
      pmfCondMutualInfo J (fun z ↦ z.2.2.1)
          (fun z ↦ (z.2.2.2.2, (z.1, z.2.2.2.1))) (fun z ↦ z.2.1) =
        pmfCondMutualInfo J (fun z ↦ z.2.2.1)
          (fun z ↦ (z.2.2.2.1, (z.1, z.2.2.2.2))) (fun z ↦ z.2.1) := by
    let φ1 : (Y_r × (X_s × Y_d)) → (Y_d × (X_s × Y_r)) :=
      fun x ↦ (x.2.2, (x.2.1, x.1))
    let φ2 : (Y_d × (X_s × Y_r)) → (Y_r × (X_s × Y_d)) :=
      fun x ↦ (x.2.2, (x.2.1, x.1))
    have ha := pmfCondMutualInfo_comp_right_le J (fun z ↦ z.2.2.1)
      (fun z ↦ (z.2.2.2.1, (z.1, z.2.2.2.2))) φ1 (fun z ↦ z.2.1)
    have hb := pmfCondMutualInfo_comp_right_le J (fun z ↦ z.2.2.1)
      (fun z ↦ (z.2.2.2.2, (z.1, z.2.2.2.1))) φ2 (fun z ↦ z.2.1)
    change pmfCondMutualInfo J (fun z ↦ z.2.2.1)
      (fun z ↦ (z.2.2.2.2, (z.1, z.2.2.2.1))) (fun z ↦ z.2.1) ≤ _ at ha
    change pmfCondMutualInfo J (fun z ↦ z.2.2.1)
      (fun z ↦ (z.2.2.2.1, (z.1, z.2.2.2.2))) (fun z ↦ z.2.1) ≤ _ at hb
    exact le_antisymm ha hb
  have hswap_obj : pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
      (fun z ↦ z.2.1) =
      pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ (z.2.2.2.2, z.2.2.1)) (fun z ↦ z.2.1) := by
    have ha := pmfCondMutualInfo_comp_right_le J (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) Prod.swap (fun z ↦ z.2.1)
    have hb := pmfCondMutualInfo_comp_right_le J (fun z ↦ z.1)
      (fun z ↦ (z.2.2.2.2, z.2.2.1)) Prod.swap (fun z ↦ z.2.1)
    exact le_antisymm hb ha
  have hchain_obj : pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ (z.2.2.2.2, z.2.2.1))
      (fun z ↦ z.2.1) =
      pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.1) +
      pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.1) (fun z ↦ (z.2.2.2.2, z.2.1)) :=
    pmfCondMutualInfo_prod_right J _ _ _ _
  have hmid : pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.1) (fun z ↦ (z.2.2.2.2, z.2.1)) ≤
      pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) := by
    rw [pmfCondMutualInfo_comm]
    linarith
  have hsum_pair :
      pmfPairMutualInfo J (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2) +
        pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.1) =
      pmfPairMutualInfo J (fun z ↦ (z.2.1, z.1)) (fun z ↦ z.2.2.2.2) :=
    (pmfPairMutualInfo_prod_left J (fun z ↦ z.2.1) (fun z ↦ z.1) (fun z ↦ z.2.2.2.2)).symm
  have hpair_le : pmfPairMutualInfo J (fun z ↦ (z.2.1, z.1)) (fun z ↦ z.2.2.2.2) ≤
      pmfCondEntropy J (fun z ↦ z.2.2.2.2) (fun _ ↦ ()) := by
    rw [pmfPairMutualInfo_comm, pmfPairMutualInfo_def, pmfCondMutualInfo_eq_sub]
    linarith [pmfCondEntropy_nonneg J (fun z ↦ z.2.2.2.2) (fun z ↦ ((z.2.1, z.1), ()))]
  linarith

private lemma pmfCondEntropy_const_le_shannon_prod {Ω A B : Type*}
    [Fintype A] [Fintype B]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) :
    pmfCondEntropy p (fun ω ↦ (U ω, V ω)) (fun _ ↦ ()) ≤
      (pmfShannonEntropyReal (p.map U) + pmfShannonEntropyReal (p.map V)) / Real.log 2 := by
  rw [pmfCondEntropy_def, condEntropyRVBits_unit_right, add_div, ← entropyRVBits_def,
    ← entropyRVBits_def]
  exact entropyRVBits_prod_le_add p U V

private lemma pmfShannonEntropyReal_coh_ind_fst_le {k : ℕ} {Y_hat : Type*}
    [Fintype Y_hat] [Nonempty Y_hat]
    (P : CFScheme (Fin k × Fin k × Bool) (Fin k) (Fin k) Y_hat) (hind : IsIndScheme P) :
    pmfShannonEntropyReal
        ((cfJointPMF (coherentSwitchChannel k) P).map fun z ↦ z.2.2.2.2.1) ≤ 5 / 2 := by
  classical
  let W := coherentSwitchChannel k
  let J := cfJointPMF W P
  let q₁ : PMF (Option (Fin k)) := J.map fun z ↦ z.2.2.2.2.1
  rw [pmfShannonEntropyReal_def, Fintype.sum_option]
  have hnone : Real.negMulLog (q₁ none).toReal ≤ 1 / 2 := by
    have h1 := negMulLog_le_exp_neg_one (ENNReal.toReal_nonneg (a := q₁ none))
    have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp2.le
    exact h1.trans hinv
  let pS := P.inputPMF.map Prod.fst
  let pR := P.inputPMF.map Prod.snd
  let α : Fin k → ℝ := fun i ↦
    ∑ u_curr : Fin k, ∑ v : Bool, (pS (i, u_curr, v)).toReal
  let β : Fin k → ℝ := fun i ↦ (pR i).toReal
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hβ0 : ∀ i, 0 ≤ β i := fun i ↦ ENNReal.toReal_nonneg
  have hα1 : ∑ i : Fin k, α i = 1 := by
    rw [← pS.sum_toReal_eq_one, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hβ1 : ∑ i : Fin k, β i = 1 := pR.sum_toReal_eq_one
  have hsome_eq : ∀ i : Fin k, (q₁ (some i)).toReal = α i * β i := fun i ↦ by
    have hPMF_eq : ∀ xs xr,
        (P.inputPMF (xs, xr)).toReal = (pS xs).toReal * (pR xr).toReal := by
      intro xs xr
      have hPMF_enn : P.inputPMF (xs, xr) = pS xs * pR xr := by
        have hfac := congrArg (fun q : PMF ((Fin k × Fin k × Bool) × Fin k) ↦ q (xs, xr)) hind
        rw [hfac, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single xs]
        · congr 1
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single xr]
          · simp [pR]
          · intro xr' _ hxr'; simp [hxr'.symm]
          · intro hx; exact False.elim (hx (Finset.mem_univ _))
        · intro xs' _ hxs'
          have hz : (PMF.map (fun xr' ↦ (xs', xr')) pR) (xs, xr) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun xr' _ ↦ ?_
            split_ifs with h
            · exact False.elim (hxs' (Prod.mk.inj h).1.symm)
            · rfl
          rw [hz, mul_zero]
        · intro hx; exact False.elim (hx (Finset.mem_univ _))
      rw [hPMF_enn, ENNReal.toReal_mul]
    let e₅ : ((Fin k × Fin k × Bool) × Fin k × Fin k × (Option (Fin k) × Bool)) × Y_hat ≃
        (Fin k × Fin k × Bool) × Fin k × Y_hat × Fin k × (Option (Fin k) × Bool) :=
      ⟨fun ⟨⟨xs, xr, yr, yd⟩, yh⟩ ↦ (xs, xr, yh, yr, yd),
       fun ⟨xs, xr, yh, yr, yd⟩ ↦ (⟨xs, xr, yr, yd⟩, yh),
       fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩
    have hq_sum : (q₁ (some i)).toReal =
        ∑ z : (Fin k × Fin k × Bool) × Fin k × Fin k × (Option (Fin k) × Bool),
          if z.2.2.2.1 = some i then
            (P.inputPMF (z.1, z.2.1)).toReal * (W z.1 z.2.1 (z.2.2.1, z.2.2.2)).toReal
          else 0 := by
      simp only [q₁, J, PMF.map_apply, tsum_fintype]
      rw [ENNReal.toReal_sum fun _ _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
      rw [← e₅.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ⟨xs, xr, yr, yd⟩ _ ↦ ?_
      by_cases hyd : yd.1 = some i
      · simp only [e₅, Equiv.coe_fn_mk, hyd.symm, ↓reduceIte, cfJointPMF_apply,
          ENNReal.toReal_mul]
        rw [← Finset.mul_sum,
          (bayesPosterior (P.compPrior xr) (fun yh' ↦ P.revComp yh' xr) yr).sum_toReal_eq_one,
          mul_one]
      · simp [e₅, Ne.symm hyd, hyd]
    rw [hq_sum, Fintype.sum_prod_type]
    have hinner : ∀ (xs : Fin k × Fin k × Bool) (xr : Fin k),
        (∑ x : Fin k × (Option (Fin k) × Bool),
          if x.2.1 = some i then
            (P.inputPMF (xs, xr)).toReal * (W xs xr (x.1, x.2)).toReal
          else 0) =
        if xs.1 = i ∧ xr = i then (pS xs).toReal * (pR xr).toReal else 0 := fun xs xr ↦ by
      let p₀ : Fin k × (Option (Fin k) × Bool) :=
        (xs.2.1, (if xs.1 = xr then some xs.1 else none, xs.2.2))
      rw [Finset.sum_eq_single p₀]
      · by_cases h1 : xs.1 = i <;> by_cases h2 : xr = i
        · subst h1 h2
          simp [W, p₀, hPMF_eq]
        · have hne : p₀.2.1 ≠ some i := by
            dsimp only [p₀]
            split_ifs with heq
            · exact fun hs ↦ h2 (heq.symm.trans (Option.some.inj hs))
            · simp
          simp [hne, h2]
        · have hne : p₀.2.1 ≠ some i := by
            dsimp only [p₀]
            split_ifs with heq
            · exact fun hs ↦ h1 (Option.some.inj hs)
            · simp
          simp [hne, h1]
        · have hne : p₀.2.1 ≠ some i := by
            dsimp only [p₀]
            split_ifs with heq
            · exact fun hs ↦ h1 (Option.some.inj hs)
            · simp
          simp [hne, h1]
      · intro yrd _ hyrd
        split_ifs with h
        · have hW0 : (W xs xr (yrd.1, yrd.2)).toReal = 0 := by
            have hne : (yrd.1, yrd.2) ≠ p₀ := fun h' ↦ hyrd (by simpa using h')
            dsimp only [W, p₀] at hne ⊢
            rw [coherentSwitchChannel_apply, PMF.pure_apply]
            simp [hne]
          rw [hW0, mul_zero]
        · rfl
      · intro hp₀; exact False.elim (hp₀ (Finset.mem_univ _))
    have hprod_xs : ∀ xs : Fin k × Fin k × Bool,
        (∑ x : Fin k × Fin k × (Option (Fin k) × Bool),
          if x.2.2.1 = some i then
            (P.inputPMF (xs, x.1)).toReal * (W xs x.1 (x.2.1, x.2.2)).toReal
          else 0) =
        ∑ xr : Fin k, if xs.1 = i ∧ xr = i then (pS xs).toReal * (pR xr).toReal else 0 :=
      fun xs ↦ by rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun xr _ ↦ hinner xs xr
    simp_rw [hprod_xs]
    let e_xs : (Fin k × (Fin k × Bool)) ≃ (Fin k × Fin k × Bool) :=
      ⟨fun ⟨a, b, c⟩ ↦ (a, b, c), fun ⟨a, b, c⟩ ↦ (a, b, c), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e_xs.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.sum_congr rfl fun uv _ ↦ Finset.sum_eq_single i
        (fun xr _ hxr ↦ by simp [hxr]) (by simp)]
      simp only [α, β, e_xs, Equiv.coe_fn_mk, Fintype.sum_prod_type, Finset.sum_mul,
        and_self, ↓reduceIte]
    · intro up _ hup
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [e_xs, hup]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have hsum_le : (∑ i : Fin k, Real.negMulLog (q₁ (some i)).toReal) ≤ 2 := by
    calc (∑ i : Fin k, Real.negMulLog (q₁ (some i)).toReal)
        = ∑ i : Fin k, Real.negMulLog (α i * β i) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hsome_eq i]
      _ ≤ ∑ i : Fin k, 2 * Real.sqrt (α i * β i) :=
          Finset.sum_le_sum fun i _ ↦ negMulLog_le_two_mul_sqrt (mul_nonneg (hα0 i) (hβ0 i))
      _ = 2 * ∑ i : Fin k, Real.sqrt (α i * β i) := by rw [Finset.mul_sum]
      _ ≤ 2 * 1 :=
          mul_le_mul_of_nonneg_left (sum_sqrt_mul_le_one α β hα0 hβ0 hα1 hβ1) (by norm_num)
      _ = 2 := mul_one 2
  linarith

private lemma indFeasible_coh_obj_le {k : ℕ} [NeZero k] {Y_hat : Type*}
    [Fintype Y_hat] [Nonempty Y_hat]
    (P : CFScheme (Fin k × Fin k × Bool) (Fin k) (Fin k) Y_hat)
    (hP : IndFeasible (coherentSwitchChannel k) P) :
    pmfCondMutualInfo (cfJointPMF (coherentSwitchChannel k) P)
        (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) ≤
      (5 / 2) / Real.log 2 + 1 := by
  have h1 := pmfCondMutualInfo_cf_markov_le (coherentSwitchChannel k) P hP.2.2
  have h2 := pmfCondEntropy_const_le_shannon_prod (cfJointPMF (coherentSwitchChannel k) P)
    (fun z ↦ z.2.2.2.2.1) (fun z ↦ z.2.2.2.2.2)
  have h3 := pmfShannonEntropyReal_coh_ind_fst_le P hP.1
  have h4 : pmfShannonEntropyReal
      ((cfJointPMF (coherentSwitchChannel k) P).map fun z ↦ z.2.2.2.2.2) ≤ Real.log 2 := by
    simpa [Fintype.card_bool] using
      pmfShannonEntropyReal_le_log_card
        ((cfJointPMF (coherentSwitchChannel k) P).map fun z ↦ z.2.2.2.2.2)
  have hdiv : (pmfShannonEntropyReal
        ((cfJointPMF (coherentSwitchChannel k) P).map fun z ↦ z.2.2.2.2.1) +
      pmfShannonEntropyReal
        ((cfJointPMF (coherentSwitchChannel k) P).map fun z ↦ z.2.2.2.2.2)) / Real.log 2 ≤
      (5 / 2) / Real.log 2 + 1 := by
    rw [div_le_iff₀ log_two_pos_switch, add_mul, div_mul_cancel₀ _ log_two_pos_switch.ne',
      one_mul]
    linarith
  exact h1.trans (h2.trans hdiv)

/-- Uncoordinated compress-forward rate of `coherentSwitchChannel k` is at most
`(5 / 2) / Real.log 2 + 1` (which is strictly less than `5` bits). -/
theorem uncoordinatedCFRate_coh_le {k : ℕ} [NeZero k] :
    uncoordinatedCFRate (coherentSwitchChannel k) ≤ (5 / 2) / Real.log 2 + 1 := by
  rw [uncoordinatedCFRate_def]
  set S := {r : ℝ | ∃ P : CFScheme (Fin k × Fin k × Bool) (Fin k) (Fin k) (Fin k),
    IndFeasible (coherentSwitchChannel k) P ∧
    r = pmfCondMutualInfo (cfJointPMF (coherentSwitchChannel k) P)
      (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)}
  rcases S.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Real.sSup_empty]
    have hlog := log_two_pos_switch.le
    positivity
  · refine csSup_le hne ?_
    rintro r ⟨P, hP, rfl⟩
    exact indFeasible_coh_obj_le P hP

end SingleLetterUpperBounds

end Papers.arxiv_2609_15709

end
