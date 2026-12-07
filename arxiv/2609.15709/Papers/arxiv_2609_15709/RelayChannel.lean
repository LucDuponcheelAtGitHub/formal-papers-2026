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

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Memoryless Relay Channels, Causal Block Codes, and Compress-Forward Triples

Discrete memoryless relay channels `(X_s × X_r, W(y_r, y_d | x_s, x_r), Y_r × Y_d)`, causal
relay encoders `f_r : ∀ i : Fin n, (Fin i → Y_r) → X_r`, induced multi-letter channel laws,
operational relay capacity `relayCapacity`, compress-forward distribution triples `CFScheme`,
literal versus Bayes-repaired compression channels, and counterexamples to literal eqs. (15),
(20), (22), and (107).

## Main declarations

- `Papers.arxiv_2609_15709.DiscreteRelayChannel`,
  `Papers.arxiv_2609_15709.CausalRelayEncoder`,
  `Papers.arxiv_2609_15709.relayInducedJointPMF`,
  `Papers.arxiv_2609_15709.relayInducedJointPMF_apply`,
  `Papers.arxiv_2609_15709.relayDestChannel`,
  `Papers.arxiv_2609_15709.relayRelayChannel`, `Papers.arxiv_2609_15709.RelayCode`,
  `Papers.arxiv_2609_15709.IsRelayAchievableRate`, `Papers.arxiv_2609_15709.relayCapacity`,
  `Papers.arxiv_2609_15709.bddAbove_isRelayAchievableRate`.
- `Papers.arxiv_2609_15709.CFScheme`,
  `Papers.arxiv_2609_15709.forReverseCompressionRaw`,
  `Papers.arxiv_2609_15709.forForwardCompressionRaw`,
  `Papers.arxiv_2609_15709.cfForwardCompressionRaw`,
  `Papers.arxiv_2609_15709.exists_forReverseCompressionRaw_sum_ne_one`,
  `Papers.arxiv_2609_15709.exists_forForwardCompressionRaw_sum_ne_one`,
  `Papers.arxiv_2609_15709.exists_cfForwardCompressionRaw_sum_ne_one`.
- `Papers.arxiv_2609_15709.IsIndScheme`,
  `Papers.arxiv_2609_15709.relayMarginalRelayChannel`,
  `Papers.arxiv_2609_15709.IsCorScheme`,
  `Papers.arxiv_2609_15709.exists_corFeasibleLiteral_not_correlated`,
  `Papers.arxiv_2609_15709.bayesPosterior`,
  `Papers.arxiv_2609_15709.toReal_bayesPosterior_apply`,
  `Papers.arxiv_2609_15709.cfJointPMF`, `Papers.arxiv_2609_15709.forJointPMF`.

## Source correspondence

Formalizes Section 4 (`therelaychannel.tex` and eqs. (8)–(46) of
`mainresult.tex`) of `arXiv:2609.15709v2`.

## Formalization notes

- In `mainresult.tex` eq. (15), the normalization denominator
  of `p_{\mathrm{for}}(y_r | \hat{y}_r, x_r)` sums over `(x_s, \hat{y}_r, y_d)` instead of
  `(x_s, y_r, y_d)`, so it evaluates to `p_{\mathrm{cf}}(\hat{y}_r | x_r)` and does not sum to
  `1` over `y_r` (`exists_forReverseCompressionRaw_sum_ne_one`).
- In `mainresult.tex` eqs. (20) and (22), the denominators sum over `(x_s, x_r, y_r)` instead of
  `(x_s, \hat{y}_r)` and sum over the free variable `x_r`, so the outputs do not sum to `1` over
  `\hat{y}_r` (`exists_forForwardCompressionRaw_sum_ne_one`,
  `exists_cfForwardCompressionRaw_sum_ne_one`).
- In `mainresult.tex` eq. (107), membership in
  `\mathcal{P}_{\mathrm{ind}}` is required in place of `\mathcal{P}_{\mathrm{cor}}`
  (`exists_corFeasibleLiteral_not_correlated`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15709

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory Real Set

/-! ### Discrete memoryless relay channels and causal block codes -/

section RelayModel

variable {X_s X_r Y_r Y_d : Type*}

/-- Discrete memoryless relay channel `W : X_s → X_r → PMF (Y_r × Y_d)` mapping source symbol
`x_s` and relay symbol `x_r` to a joint distribution over relay observation `Y_r` and destination
observation `Y_d`. -/
abbrev DiscreteRelayChannel (X_s X_r Y_r Y_d : Type*) : Type _ :=
  X_s → X_r → PMF (Y_r × Y_d)

/-- Strictly causal length-`n` relay encoder `f_r`, where at time `i : Fin n` the relay chooses
`x_r^{(i)} : X_r` as a function of past relay observations `Fin i → Y_r`. -/
abbrev CausalRelayEncoder (X_r Y_r : Type*) (n : ℕ) : Type _ :=
  ∀ i : Fin n, (Fin i → Y_r) → X_r

/-- Joint length-`n` distribution over `(Fin n → X_r) × (Fin n → Y_r) × (Fin n → Y_d)` induced
by a source sequence `x_s : Fin n → X_s` and causal relay encoder `f_r` across channel `W`. -/
def relayInducedJointPMF (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    ∀ (n : ℕ), (Fin n → X_s) → CausalRelayEncoder X_r Y_r n →
      PMF ((Fin n → X_r) × (Fin n → Y_r) × (Fin n → Y_d))
  | 0, _, _ => PMF.pure (Fin.elim0, Fin.elim0, Fin.elim0)
  | n + 1, x_s, f_r =>
    let x_s_pre : Fin n → X_s := fun i ↦ x_s i.castSucc
    let f_r_pre : CausalRelayEncoder X_r Y_r n := fun i y_pre ↦ f_r i.castSucc y_pre
    (relayInducedJointPMF W n x_s_pre f_r_pre).bind fun z ↦
      let xr_last := f_r (Fin.last n) z.2.1
      (W (x_s (Fin.last n)) xr_last).map fun y_last ↦
        (Fin.snoc z.1 xr_last, Fin.snoc z.2.1 y_last.1, Fin.snoc z.2.2 y_last.2)

/-- Zero-length base equation for `relayInducedJointPMF`. -/
@[simp]
lemma relayInducedJointPMF_zero (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (x_s : Fin 0 → X_s)
    (f_r : CausalRelayEncoder X_r Y_r 0) :
    relayInducedJointPMF W 0 x_s f_r = PMF.pure (Fin.elim0, Fin.elim0, Fin.elim0) := rfl

/-- Successor step equation for `relayInducedJointPMF`. -/
lemma relayInducedJointPMF_succ (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (n : ℕ)
    (x_s : Fin (n + 1) → X_s) (f_r : CausalRelayEncoder X_r Y_r (n + 1)) :
    relayInducedJointPMF W (n + 1) x_s f_r =
      (relayInducedJointPMF W n (fun i ↦ x_s i.castSucc) (fun i y ↦ f_r i.castSucc y)).bind
        fun z ↦
          let xr_last := f_r (Fin.last n) z.2.1
          (W (x_s (Fin.last n)) xr_last).map fun y_last ↦
            (Fin.snoc z.1 xr_last, Fin.snoc z.2.1 y_last.1, Fin.snoc z.2.2 y_last.2) := rfl

/-- Pointwise evaluation of `relayInducedJointPMF W n x_s f_r` as the causal product over
`i : Fin n`. -/
@[simp, grind =]
theorem relayInducedJointPMF_apply [DecidableEq X_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (n : ℕ) (x_s : Fin n → X_s)
    (f_r : CausalRelayEncoder X_r Y_r n) (xr : Fin n → X_r) (yr : Fin n → Y_r)
    (yd : Fin n → Y_d) :
    relayInducedJointPMF W n x_s f_r (xr, yr, yd) =
      ∏ i : Fin n,
        if xr i = f_r i (fun j : Fin i.1 ↦ yr ⟨j.1, lt_trans j.2 i.isLt⟩)
        then W (x_s i) (xr i) (yr i, yd i) else 0 := by
  induction n with
  | zero =>
    have hxr : xr = Fin.elim0 := Subsingleton.elim _ _
    have hyr : yr = Fin.elim0 := Subsingleton.elim _ _
    have hyd : yd = Fin.elim0 := Subsingleton.elim _ _
    subst hxr hyr hyd
    simp
  | succ m ih =>
    rw [relayInducedJointPMF_succ, PMF.bind_apply, Fin.prod_univ_castSucc]
    let xr_pre : Fin m → X_r := fun i ↦ xr i.castSucc
    let yr_pre : Fin m → Y_r := fun i ↦ yr i.castSucc
    let yd_pre : Fin m → Y_d := fun i ↦ yd i.castSucc
    have hsingle : ∀ z : (Fin m → X_r) × (Fin m → Y_r) × (Fin m → Y_d),
        z ≠ (xr_pre, yr_pre, yd_pre) →
        relayInducedJointPMF W m (fun i ↦ x_s i.castSucc) (fun i y ↦ f_r i.castSucc y) z *
          ((W (x_s (Fin.last m)) (f_r (Fin.last m) z.2.1)).map fun y_last ↦
            (Fin.snoc z.1 (f_r (Fin.last m) z.2.1), Fin.snoc z.2.1 y_last.1,
              Fin.snoc z.2.2 y_last.2)) (xr, yr, yd) = 0 := by
      rintro ⟨z1, z2, z3⟩ hne
      have hmap0 : ((W (x_s (Fin.last m)) (f_r (Fin.last m) z2)).map fun y_last ↦
          (Fin.snoc z1 (f_r (Fin.last m) z2), Fin.snoc z2 y_last.1,
            Fin.snoc z3 y_last.2)) (xr, yr, yd) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        rintro ⟨y1, y2⟩
        simp only [ite_eq_right_iff, Prod.mk.injEq]
        rintro ⟨hsn1, hsn2, hsn3⟩
        exfalso
        apply hne
        refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
        · simpa [xr_pre] using (congrFun hsn1 i.castSucc).symm
        · simpa [yr_pre] using (congrFun hsn2 i.castSucc).symm
        · simpa [yd_pre] using (congrFun hsn3 i.castSucc).symm
      rw [hmap0, mul_zero]
    rw [tsum_eq_single (xr_pre, yr_pre, yd_pre) hsingle]
    rw [ih (fun i ↦ x_s i.castSucc) (fun i y ↦ f_r i.castSucc y) xr_pre yr_pre yd_pre]
    have hpre_prod :
        (∏ i : Fin m,
          if xr_pre i = f_r i.castSucc (fun j : Fin i.1 ↦ yr_pre ⟨j.1, lt_trans j.2 i.isLt⟩)
          then W (x_s i.castSucc) (xr_pre i) (yr_pre i, yd_pre i) else 0) =
        ∏ i : Fin m,
          if xr i.castSucc = f_r i.castSucc (fun j : Fin i.castSucc.1 ↦
              yr ⟨j.1, lt_trans j.2 i.castSucc.isLt⟩)
          then W (x_s i.castSucc) (xr i.castSucc) (yr i.castSucc, yd i.castSucc) else 0 := rfl
    rw [hpre_prod]
    congr 1
    rw [PMF.map_apply]
    by_cases hlast : xr (Fin.last m) = f_r (Fin.last m) yr_pre
    · rw [tsum_eq_single (yr (Fin.last m), yd (Fin.last m))]
      · have hsn_xr : Fin.snoc xr_pre (f_r (Fin.last m) yr_pre) = xr := by
          ext i
          cases i using Fin.lastCases with
          | cast j => simp [xr_pre]
          | last => simp [hlast]
        have hsn_yr : Fin.snoc yr_pre (yr (Fin.last m)) = yr := by
          ext i
          cases i using Fin.lastCases with
          | cast j => simp [yr_pre]
          | last => simp
        have hsn_yd : Fin.snoc yd_pre (yd (Fin.last m)) = yd := by
          ext i
          cases i using Fin.lastCases with
          | cast j => simp [yd_pre]
          | last => simp
        rw [hsn_xr, hsn_yr, hsn_yd]
        split_ifs with h1 h2
        · rw [← hlast]
        · exact False.elim (h2 hlast)
        · exact False.elim (h1 rfl)
        · exact False.elim (h1 rfl)
      · rintro ⟨y1, y2⟩ hy_ne
        simp only [ite_eq_right_iff, Prod.mk.injEq]
        rintro ⟨_, hsn2, hsn3⟩
        exfalso
        apply hy_ne
        refine Prod.ext ?_ ?_
        · simpa using (congrFun hsn2 (Fin.last m)).symm
        · simpa using (congrFun hsn3 (Fin.last m)).symm
    · rw [tsum_eq_zero_iff.mpr]
      · split_ifs with hcond
        · exact False.elim (hlast hcond)
        · rfl
      · rintro ⟨y1, y2⟩
        simp only [ite_eq_right_iff, Prod.mk.injEq]
        rintro ⟨hsn1, _, _⟩
        exact False.elim (hlast (by simpa using congrFun hsn1 (Fin.last m)))

/-- Effective destination channel `\mu_{Y_d | x_s^{(n)}}` induced by relay channel `W` and
causal relay encoder `f_r`. -/
def relayDestChannel (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (n : ℕ)
    (f_r : CausalRelayEncoder X_r Y_r n) : DiscreteChannel (Fin n → X_s) (Fin n → Y_d) :=
  fun x_s ↦ (relayInducedJointPMF W n x_s f_r).map fun z ↦ z.2.2

/-- Definitional unfolding of `relayDestChannel`. -/
lemma relayDestChannel_def (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (n : ℕ)
    (f_r : CausalRelayEncoder X_r Y_r n) :
    relayDestChannel W n f_r =
      fun x_s ↦ (relayInducedJointPMF W n x_s f_r).map fun z ↦ z.2.2 := rfl

/-- Effective relay observation channel `\mu_{Y_r | x_s^{(n)}}` induced by `W` and `f_r`. -/
def relayRelayChannel (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (n : ℕ)
    (f_r : CausalRelayEncoder X_r Y_r n) : DiscreteChannel (Fin n → X_s) (Fin n → Y_r) :=
  fun x_s ↦ (relayInducedJointPMF W n x_s f_r).map fun z ↦ z.2.1

/-- Definitional unfolding of `relayRelayChannel`. -/
lemma relayRelayChannel_def (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (n : ℕ)
    (f_r : CausalRelayEncoder X_r Y_r n) :
    relayRelayChannel W n f_r =
      fun x_s ↦ (relayInducedJointPMF W n x_s f_r).map fun z ↦ z.2.1 := rfl

/-- Deterministic `(n, M)` relay block code `(f_s, f_r, g_d)` with source encoder `encoder`,
strictly causal relay encoder `relayEncoder`, and destination decoder `decoder`. -/
@[ext]
structure RelayCode (X_s X_r Y_r Y_d : Type*) (n M : ℕ) where
  /-- Source block encoder mapping message `m : Fin M` to a length-`n` source codeword. -/
  encoder : Fin M → (Fin n → X_s)
  /-- Strictly causal length-`n` relay encoder mapping past observations to relay symbols. -/
  relayEncoder : CausalRelayEncoder X_r Y_r n
  /-- Destination decoder mapping received length-`n` destination sequences to messages. -/
  decoder : (Fin n → Y_d) → Fin M

/-- Correct decoding probability `\mu_{Y_d | x_s(m)}(A_m)` for
message `m : Fin M` under relay code `C`. -/
def relayCorrectProb [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ}
    (C : RelayCode X_s X_r Y_r Y_d n M) (m : Fin M) : ℝ :=
  ∑ yd : Fin n → Y_d,
    if C.decoder yd = m then (relayDestChannel W n C.relayEncoder (C.encoder m) yd).toReal else 0

/-- Definitional unfolding of `relayCorrectProb`. -/
lemma relayCorrectProb_def [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ}
    (C : RelayCode X_s X_r Y_r Y_d n M) (m : Fin M) :
    relayCorrectProb W C m = ∑ yd : Fin n → Y_d,
      if C.decoder yd = m
      then (relayDestChannel W n C.relayEncoder (C.encoder m) yd).toReal
      else 0 :=
  rfl

/-- Codeword decoding error probability `1 - relayCorrectProb W C m`. -/
def relayCodeWordError [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ}
    (C : RelayCode X_s X_r Y_r Y_d n M) (m : Fin M) : ℝ :=
  1 - relayCorrectProb W C m

/-- Definitional unfolding of `relayCodeWordError`. -/
lemma relayCodeWordError_def [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ}
    (C : RelayCode X_s X_r Y_r Y_d n M) (m : Fin M) :
    relayCodeWordError W C m = 1 - relayCorrectProb W C m := rfl

/-- `0 ≤ relayCodeWordError W C m`. -/
theorem relayCodeWordError_nonneg [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ}
    (C : RelayCode X_s X_r Y_r Y_d n M) (m : Fin M) : 0 ≤ relayCodeWordError W C m := by
  rw [relayCodeWordError_def, relayCorrectProb_def, sub_nonneg]
  refine (Finset.sum_le_sum fun yd _ ↦ ?_).trans_eq
    (relayDestChannel W n C.relayEncoder (C.encoder m)).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- `relayCodeWordError W C m ≤ 1`. -/
theorem relayCodeWordError_le_one [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ}
    (C : RelayCode X_s X_r Y_r Y_d n M) (m : Fin M) : relayCodeWordError W C m ≤ 1 := by
  rw [relayCodeWordError_def, relayCorrectProb_def]
  have hnn : 0 ≤ ∑ yd : Fin n → Y_d,
      if C.decoder yd = m then (relayDestChannel W n C.relayEncoder (C.encoder m) yd).toReal
      else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  linarith

/-- Worst-case decoding error probability `max_{m ∈ Fin M} relayCodeWordError W C m`. -/
def relayMaxBlockError [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ}
    (C : RelayCode X_s X_r Y_r Y_d n M) : ℝ :=
  sSup (Set.range fun m : Fin M ↦ relayCodeWordError W C m)

/-- Definitional unfolding of `relayMaxBlockError`. -/
lemma relayMaxBlockError_def [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ}
    (C : RelayCode X_s X_r Y_r Y_d n M) :
    relayMaxBlockError W C = sSup (Set.range fun m : Fin M ↦ relayCodeWordError W C m) := rfl

private lemma bddAbove_range_relayCodeWordError [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ} (C : RelayCode X_s X_r Y_r Y_d n M) :
    BddAbove (Set.range fun m : Fin M ↦ relayCodeWordError W C m) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact relayCodeWordError_le_one W C m⟩

/-- Pointwise bound `relayCodeWordError W C m ≤ relayMaxBlockError W C`. -/
theorem relayCodeWordError_le_relayMaxBlockError [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) {n M : ℕ} (C : RelayCode X_s X_r Y_r Y_d n M)
    (m : Fin M) : relayCodeWordError W C m ≤ relayMaxBlockError W C :=
  le_csSup (bddAbove_range_relayCodeWordError W C) ⟨m, rfl⟩

/-- Nonnegativity of `relayMaxBlockError` when `0 < M`. -/
theorem relayMaxBlockError_nonneg [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d)
    {n M : ℕ} (hM : 0 < M) (C : RelayCode X_s X_r Y_r Y_d n M) :
    0 ≤ relayMaxBlockError W C :=
  (relayCodeWordError_nonneg W C ⟨0, hM⟩).trans
    (relayCodeWordError_le_relayMaxBlockError W C ⟨0, hM⟩)

/-- Upper-bound characterization of `relayMaxBlockError` when `0 < M`. -/
theorem relayMaxBlockError_le_iff [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d)
    {n M : ℕ} (hM : 0 < M) (C : RelayCode X_s X_r Y_r Y_d n M) {ε : ℝ} :
    relayMaxBlockError W C ≤ ε ↔ ∀ m : Fin M, relayCodeWordError W C m ≤ ε := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [relayMaxBlockError_def, csSup_le_iff (bddAbove_range_relayCodeWordError W C)
    (Set.range_nonempty _), Set.forall_mem_range]

/-- Achievability of rate `R ≥ 0` on discrete memoryless relay channel `W` with vanishing
worst-case decoding error. -/
def IsRelayAchievableRate [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (R : ℝ) :
    Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, RelayCode X_s X_r Y_r Y_d n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ relayMaxBlockError W (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsRelayAchievableRate`. -/
lemma isRelayAchievableRate_def [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (R : ℝ) :
    IsRelayAchievableRate W R =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, RelayCode X_s X_r Y_r Y_d n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
          Filter.Tendsto (fun n ↦ relayMaxBlockError W (C n)) Filter.atTop (nhds 0)) := rfl

/-- Zero rate `0` is always achievable on any relay channel with nonempty alphabets. -/
theorem isRelayAchievableRate_zero [Nonempty X_s] [Nonempty X_r] [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) : IsRelayAchievableRate W 0 := by
  obtain ⟨xs₀⟩ := ‹Nonempty X_s›
  obtain ⟨xr₀⟩ := ‹Nonempty X_r›
  let C : ∀ n, RelayCode X_s X_r Y_r Y_d n 1 := fun n ↦
    { encoder := fun _ _ ↦ xs₀
      relayEncoder := fun _ _ ↦ xr₀
      decoder := fun _ ↦ 0 }
  refine ⟨le_rfl, fun _ ↦ 1, C, fun n _ ↦ ⟨le_rfl, by simp⟩, ?_⟩
  have herr0 : ∀ n, relayMaxBlockError W (C n) = 0 := fun n ↦ by
    refine le_antisymm ?_ (relayMaxBlockError_nonneg W Nat.one_pos (C n))
    rw [relayMaxBlockError_le_iff W Nat.one_pos (C n)]
    intro m
    rw [relayCodeWordError_def, relayCorrectProb_def]
    have hsub : ∀ yd : Fin n → Y_d, (C n).decoder yd = m := fun yd ↦ Subsingleton.elim _ m
    have hsum1 : (∑ yd : Fin n → Y_d,
        if (C n).decoder yd = m
        then (relayDestChannel W n (C n).relayEncoder ((C n).encoder m) yd).toReal
        else 0) = 1 := by
      calc (∑ yd : Fin n → Y_d,
            if (C n).decoder yd = m
            then (relayDestChannel W n (C n).relayEncoder ((C n).encoder m) yd).toReal
            else 0)
          = ∑ yd : Fin n → Y_d,
              (relayDestChannel W n (C n).relayEncoder ((C n).encoder m) yd).toReal := by
            refine Finset.sum_congr rfl fun yd _ ↦ ?_
            split_ifs with h
            · rfl
            · exact False.elim (h (hsub yd))
        _ = 1 := (relayDestChannel W n (C n).relayEncoder ((C n).encoder m)).sum_toReal_eq_one
    linarith
  simp_rw [herr0]
  exact tendsto_const_nhds

/-- Operational capacity `C(W) = \sup \{R \ge 0 \mid R \text{ achievable}\}` of discrete memoryless
relay channel `W`. -/
def relayCapacity [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) : ℝ :=
  sSup {R : ℝ | IsRelayAchievableRate W R}

/-- Definitional unfolding of `relayCapacity`. -/
lemma relayCapacity_def [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    relayCapacity W = sSup {R : ℝ | IsRelayAchievableRate W R} := rfl

/-- Operational achievable relay rates are bounded above by `Real.logb 2 (Fintype.card Y_d)`. -/
theorem bddAbove_isRelayAchievableRate [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    BddAbove {R : ℝ | IsRelayAchievableRate W R} := by
  refine ⟨max 0 (Real.logb 2 (Fintype.card Y_d)), fun R hR ↦ ?_⟩
  obtain ⟨hR0, M, C, hM, herr⟩ := hR
  have hev : ∃ n, 1 ≤ n ∧ relayMaxBlockError W (C n) < 1 :=
    ((herr.eventually (gt_mem_nhds one_pos)).and (Filter.eventually_ge_atTop 1)).exists.elim
      fun n ⟨h1, h2⟩ ↦ ⟨n, h2, h1⟩
  obtain ⟨n, hn1, hn_err⟩ := hev
  obtain ⟨hMn_pos, hR_le⟩ := hM n hn1
  have hsurj : Function.Surjective (C n).decoder := by
    intro m
    have hm_lt : relayCodeWordError W (C n) m < 1 :=
      (relayCodeWordError_le_relayMaxBlockError W (C n) m).trans_lt hn_err
    have hm_pos : 0 < relayCorrectProb W (C n) m := by
      rw [relayCodeWordError_def] at hm_lt
      linarith
    rw [relayCorrectProb_def] at hm_pos
    by_contra hne
    push Not at hne
    have hzero : (∑ yd : Fin n → Y_d,
        if (C n).decoder yd = m
        then (relayDestChannel W n (C n).relayEncoder ((C n).encoder m) yd).toReal
        else 0) = 0 :=
      Finset.sum_eq_zero fun yd _ ↦ by simp [hne yd]
    linarith
  have hcard_le : M n ≤ Fintype.card Y_d ^ n := by
    have h1 := Fintype.card_le_of_surjective (C n).decoder hsurj
    simpa [Fintype.card_fin, Fintype.card_fun] using h1
  have hYd_pos : 0 < Fintype.card Y_d := by
    by_contra h0
    have hc0 : Fintype.card Y_d = 0 := Nat.eq_zero_of_not_pos h0
    have hn_ne : n ≠ 0 := by omega
    rw [hc0, zero_pow hn_ne] at hcard_le
    omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hMn_real_pos : (0 : ℝ) < M n := Nat.cast_pos.mpr hMn_pos
  have hYd_real_pos : (0 : ℝ) < Fintype.card Y_d := Nat.cast_pos.mpr hYd_pos
  have hlog : Real.logb 2 (M n) ≤ Real.logb 2 ((Fintype.card Y_d : ℝ) ^ n) := by
    rw [Real.logb, Real.logb]
    refine div_le_div_of_nonneg_right
      (Real.log_le_log hMn_real_pos (by exact_mod_cast hcard_le))
      (Real.log_pos (by norm_num)).le
  have hpow : Real.logb 2 ((Fintype.card Y_d : ℝ) ^ n) =
      (n : ℝ) * Real.logb 2 (Fintype.card Y_d) := by
    rw [Real.logb, Real.logb, Real.log_pow, mul_div_assoc]
  rw [hpow] at hlog
  have hdiv : Real.logb 2 (M n) / (n : ℝ) ≤ Real.logb 2 (Fintype.card Y_d) :=
    (div_le_iff₀ hn_pos).mpr (by simpa [mul_comm] using hlog)
  exact (hR_le.trans hdiv).trans (le_max_right _ _)

end RelayModel

/-! ### Compress-forward triples, literal formula counterexamples, and Bayes-repaired laws -/

section CompressForwardAndCounterexamples

variable {X_s X_r Y_r Y_d Y_hat A B : Type*}

/-- Compress-forward distribution triple
`\mathcal{P}_{\mathrm{cf}} = (p_{\mathrm{cf}}(x_s, x_r), p_{\mathrm{cf}}(y_r | \hat{y}_r, x_r),
p_{\mathrm{cf}}(\hat{y}_r | x_r))`. -/
@[ext]
structure CFScheme (X_s X_r Y_r Y_hat : Type*) where
  /-- Joint input distribution `p_{\mathrm{cf}}(x_s, x_r)` over `X_s × X_r`. -/
  inputPMF : PMF (X_s × X_r)
  /-- Reverse compression channel `p_{\mathrm{cf}}(y_r | \hat{y}_r, x_r)`. -/
  revComp : Y_hat → X_r → PMF Y_r
  /-- Conditional compression prior `p_{\mathrm{cf}}(\hat{y}_r | x_r)`. -/
  compPrior : X_r → PMF Y_hat

/-- Literal formula of `mainresult.tex` eq. (15) for
`p_{\mathrm{for}}(y_r | \hat{y}_r, x_r)` whose denominator sums over `(x_s, \hat{y}_r, y_d)`
instead of `(x_s, y_r, y_d)`. -/
def forReverseCompressionRaw [Fintype X_s] [Fintype Y_d] [Fintype Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (yr : Y_r) (yhat : Y_hat) (xr : X_r) : ℝ :=
  (∑ xs : X_s, ∑ yd : Y_d,
    (P.inputPMF (xs, xr)).toReal * (P.compPrior xr yhat).toReal * (W xs xr (yr, yd)).toReal) /
  (∑ xs : X_s, ∑ yhat' : Y_hat, ∑ yd : Y_d,
    (P.inputPMF (xs, xr)).toReal * (P.compPrior xr yhat').toReal * (W xs xr (yr, yd)).toReal)

/-- Literal formula of `mainresult.tex` eq. (20) for
`p_{\mathrm{for}}(\hat{y}_r | y_r, x_r)` whose denominator sums over `(x_s, x_r, y_r)` instead of
`(x_s, \hat{y}_r)`. -/
def forForwardCompressionRaw [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Fintype Y_hat] (W : DiscreteRelayChannel X_s X_r Y_r Y_d)
    (P : CFScheme X_s X_r Y_r Y_hat) (yhat : Y_hat) (yr : Y_r) (_xr : X_r) : ℝ :=
  (∑ xs : X_s, ∑ xr' : X_r,
    forReverseCompressionRaw W P yr yhat xr' * (P.compPrior xr' yhat).toReal *
      (P.inputPMF (xs, xr')).toReal) /
  (∑ xs : X_s, ∑ xr' : X_r, ∑ yr' : Y_r,
    forReverseCompressionRaw W P yr' yhat xr' * (P.compPrior xr' yhat).toReal *
      (P.inputPMF (xs, xr')).toReal)

/-- Literal formula of `mainresult.tex` eq. (22) for
`p_{\mathrm{cf}}(\hat{y}_r | y_r, x_r)` whose denominator sums over `(x_s, x_r, y_r)` instead of
`(x_s, \hat{y}_r)`. -/
def cfForwardCompressionRaw [Fintype X_s] [Fintype X_r] [Fintype Y_r]
    (P : CFScheme X_s X_r Y_r Y_hat) (yhat : Y_hat) (yr : Y_r) (_xr : X_r) : ℝ :=
  (∑ xs : X_s, ∑ xr' : X_r,
    (P.revComp yhat xr' yr).toReal * (P.compPrior xr' yhat).toReal *
      (P.inputPMF (xs, xr')).toReal) /
  (∑ xs : X_s, ∑ xr' : X_r, ∑ yr' : Y_r,
    (P.revComp yhat xr' yr').toReal * (P.compPrior xr' yhat).toReal *
      (P.inputPMF (xs, xr')).toReal)

/-- **Counterexample (eq. 15)**: under `mainresult.tex` eq. (15),
`\sum_{y_r} p_{\mathrm{for}}^{\mathrm{raw}}(y_r | \hat{y}_r, x_r)` fails to sum to `1` on binary
alphabets because the denominator sums over `\hat{y}_r` rather than `y_r`. -/
theorem exists_forReverseCompressionRaw_sum_ne_one :
    ∃ (W : DiscreteRelayChannel Bool Bool Bool Bool) (P : CFScheme Bool Bool Bool Bool)
      (yhat : Bool) (xr : Bool),
      (∑ yr : Bool, forReverseCompressionRaw W P yr yhat xr) ≠ 1 := by
  let W : DiscreteRelayChannel Bool Bool Bool Bool := fun _ _ ↦ PMF.uniformFintype (Bool × Bool)
  let prior : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then (1 / 3 : ℝ) else 2 / 3))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  let P : CFScheme Bool Bool Bool Bool :=
    { inputPMF := PMF.uniformFintype (Bool × Bool)
      revComp := fun _ _ ↦ PMF.uniformFintype Bool
      compPrior := fun _ ↦ prior }
  refine ⟨W, P, true, true, ?_⟩
  have hprior_t : (prior true).toReal = 1 / 3 := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]
    simp
  have hprior_f : (prior false).toReal = 2 / 3 := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]
    simp
  have hunif4 : ∀ z : Bool × Bool, (PMF.uniformFintype (Bool × Bool) z).toReal = 1 / 4 := by
    intro z
    rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool, ENNReal.toReal_inv]
    norm_num
  have hval : ∀ yr : Bool, forReverseCompressionRaw W P yr true true = 1 / 3 := fun yr ↦ by
    dsimp only [forReverseCompressionRaw]
    simp only [Fintype.sum_bool, P, W, hunif4, hprior_t, hprior_f]
    norm_num
  simp [hval]
  norm_num

/-- **Counterexample (eq. 20)**: under `mainresult.tex` eq. (20),
`\sum_{\hat{y}_r} p_{\mathrm{for}}^{\mathrm{raw}}(\hat{y}_r | y_r, x_r)` fails to sum to `1`
because `p_{\mathrm{for}}^{\mathrm{raw}}(\cdot | \hat{y}_r, x_r)` is constant in `y_r` on product
uniform channels, making each ratio `1 / 3` instead of normalizing over `\hat{y}_r`. -/
theorem exists_forForwardCompressionRaw_sum_ne_one :
    ∃ (W : DiscreteRelayChannel Bool Bool (Fin 3) Bool)
      (P : CFScheme Bool Bool (Fin 3) Bool) (yr : Fin 3) (xr : Bool),
      (∑ yhat : Bool, forForwardCompressionRaw W P yhat yr xr) ≠ 1 := by
  let W : DiscreteRelayChannel Bool Bool (Fin 3) Bool :=
    fun _ _ ↦ PMF.uniformFintype (Fin 3 × Bool)
  let P : CFScheme Bool Bool (Fin 3) Bool :=
    { inputPMF := PMF.uniformFintype (Bool × Bool)
      revComp := fun _ _ ↦ PMF.uniformFintype (Fin 3)
      compPrior := fun _ ↦ PMF.uniformFintype Bool }
  refine ⟨W, P, 0, true, ?_⟩
  have hunif2 : ∀ b : Bool, (PMF.uniformFintype Bool b).toReal = 1 / 2 := fun b ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
    norm_num
  have hunif4 : ∀ z : Bool × Bool, (PMF.uniformFintype (Bool × Bool) z).toReal = 1 / 4 := fun z ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool, ENNReal.toReal_inv]
    norm_num
  have hunif6 : ∀ z : Fin 3 × Bool, (PMF.uniformFintype (Fin 3 × Bool) z).toReal = 1 / 6 :=
    fun z ↦ by
      rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        ENNReal.toReal_inv]
      norm_num
  have hraw : ∀ (yr : Fin 3) (yhat xr : Bool),
      forReverseCompressionRaw W P yr yhat xr = 1 / 2 := fun yr yhat xr ↦ by
    dsimp only [forReverseCompressionRaw]
    simp only [Fintype.sum_bool, P, W, hunif4, hunif2, hunif6]
    norm_num
  have hval : ∀ yhat : Bool, forForwardCompressionRaw W P yhat 0 true = 1 / 3 := fun yhat ↦ by
    dsimp only [forForwardCompressionRaw]
    simp only [Fintype.sum_bool, Fin.sum_univ_three, P, hraw, hunif2, hunif4]
    norm_num
  simp [hval]
  norm_num

/-- **Counterexample (eq. 22)**: under `mainresult.tex` eq. (22), the raw sum
`\sum_{\hat{y}_r} p_{\mathrm{cf}}^{\mathrm{raw}}(\hat{y}_r | y_r, x_r)` fails to equal `1` on
binary alphabets because its denominator sums over `(x_s, x_r, y_r)` instead of `(x_s, \hat{y}_r)`.
-/
theorem exists_cfForwardCompressionRaw_sum_ne_one :
    ∃ (P : CFScheme Bool Bool Bool Bool) (yr : Bool) (xr : Bool),
      (∑ yhat : Bool, cfForwardCompressionRaw P yhat yr xr) ≠ 1 := by
  let rev : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then (1 / 4 : ℝ) else 3 / 4))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  let P : CFScheme Bool Bool Bool Bool :=
    { inputPMF := PMF.uniformFintype (Bool × Bool)
      revComp := fun _ _ ↦ rev
      compPrior := fun _ ↦ PMF.uniformFintype Bool }
  refine ⟨P, true, true, ?_⟩
  have hrev_t : (rev true).toReal = 1 / 4 := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]
    simp
  have hrev_f : (rev false).toReal = 3 / 4 := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]
    simp
  have hunif2 : ∀ b : Bool, (PMF.uniformFintype Bool b).toReal = 1 / 2 := fun b ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
    norm_num
  have hunif4 : ∀ z : Bool × Bool, (PMF.uniformFintype (Bool × Bool) z).toReal = 1 / 4 := fun z ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool, ENNReal.toReal_inv]
    norm_num
  have hval : ∀ yhat : Bool, cfForwardCompressionRaw P yhat true true = 1 / 4 := fun yhat ↦ by
    dsimp only [cfForwardCompressionRaw]
    simp only [Fintype.sum_bool, P, hrev_t, hrev_f, hunif2, hunif4]
    norm_num
  simp [hval]
  norm_num

/-- Independent input distribution predicate `\mathcal{P}_{\mathrm{ind}}`:
`p_{\mathrm{cf}}(x_s, x_r) = p_{\mathrm{cf}}(x_s) p_{\mathrm{cf}}(x_r)`. -/
def IsIndScheme (P : CFScheme X_s X_r Y_r Y_hat) : Prop :=
  P.inputPMF = (P.inputPMF.map Prod.fst).bind fun xs ↦
    (P.inputPMF.map Prod.snd).map fun xr ↦ (xs, xr)

/-- Definitional unfolding of `IsIndScheme`. -/
lemma isIndScheme_def (P : CFScheme X_s X_r Y_r Y_hat) :
    IsIndScheme P = (P.inputPMF = (P.inputPMF.map Prod.fst).bind fun xs ↦
      (P.inputPMF.map Prod.snd).map fun xr ↦ (xs, xr)) := rfl

/-- Bayes-repaired marginal conditional relay channel `p_{\mathrm{for}}(y_r | x_r)` obtained by
marginalizing `W(y_r, y_d | x_s, x_r) p_{\mathrm{cf}}(x_s, x_r)` over `(x_s, y_d)` and
conditioning on `x_r`. -/
def relayMarginalRelayChannel {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Nonempty Y_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (xr : X_r) : PMF Y_r :=
  let den : ℝ := ∑ yr : Y_r, ∑ xs : X_s, ∑ yd : Y_d,
    (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd)).toReal
  if hden : den = 0 then PMF.uniformFintype Y_r
  else PMF.ofFintype (fun yr : Y_r ↦ ENNReal.ofReal
    ((∑ xs : X_s, ∑ yd : Y_d, (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd)).toReal) / den))
    (by
      have hden_pos : 0 < den := lt_of_le_of_ne
        (Finset.sum_nonneg fun yr _ ↦ Finset.sum_nonneg fun xs _ ↦ Finset.sum_nonneg fun yd _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Ne.symm hden)
      rw [← ENNReal.ofReal_sum_of_nonneg fun yr _ ↦ by positivity, ← Finset.sum_div,
        div_self hden_pos.ne', ENNReal.ofReal_one])

/-- Pointwise formula for `relayMarginalRelayChannel` whenever `p_{\mathrm{cf}}(x_r) > 0`. -/
theorem relayMarginalRelayChannel_apply {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Nonempty Y_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) (xr : X_r)
    (hxr : (∑ xs : X_s, (P.inputPMF (xs, xr)).toReal) ≠ 0) (yr : Y_r) :
    (relayMarginalRelayChannel W P xr yr).toReal =
      (∑ xs : X_s, ∑ yd : Y_d, (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd)).toReal) /
        (∑ xs : X_s, (P.inputPMF (xs, xr)).toReal) := by
  have hden_eq : (∑ yr' : Y_r, ∑ xs : X_s, ∑ yd : Y_d,
      (P.inputPMF (xs, xr)).toReal * (W xs xr (yr', yd)).toReal) =
      ∑ xs : X_s, (P.inputPMF (xs, xr)).toReal := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    have hW1 : (∑ yr' : Y_r, ∑ yd : Y_d, (W xs xr (yr', yd)).toReal) = 1 := by
      simpa only [Fintype.sum_prod_type] using (W xs xr).sum_toReal_eq_one
    rw [hW1, mul_one]
  have hden_ne : (∑ yr' : Y_r, ∑ xs : X_s, ∑ yd : Y_d,
      (P.inputPMF (xs, xr)).toReal * (W xs xr (yr', yd)).toReal) ≠ 0 := hden_eq ▸ hxr
  have hnum_nn : 0 ≤ (∑ xs : X_s, ∑ yd : Y_d,
      (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd)).toReal) /
      (∑ yr' : Y_r, ∑ xs : X_s, ∑ yd : Y_d,
        (P.inputPMF (xs, xr)).toReal * (W xs xr (yr', yd)).toReal) := by positivity
  dsimp only [relayMarginalRelayChannel]
  split_ifs with hden
  · exact False.elim (hden_ne hden)
  · rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal hnum_nn, hden_eq]

/-- Correlated alignment predicate `\mathcal{P}_{\mathrm{cor}}`: for every `(x_r, \hat{y}_r)`
with `p_{\mathrm{cf}}(\hat{y}_r | x_r) > 0`, `p_{\mathrm{cf}}(\cdot | \hat{y}_r, x_r) =
p_{\mathrm{for}}(\cdot | x_r)`. -/
def IsCorScheme [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Nonempty Y_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) : Prop :=
  ∀ (xr : X_r) (yhat : Y_hat), P.compPrior xr yhat ≠ 0 →
    P.revComp yhat xr = relayMarginalRelayChannel W P xr

/-- Definitional unfolding of `IsCorScheme`. -/
lemma isCorScheme_def [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Nonempty Y_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    IsCorScheme W P = (∀ (xr : X_r) (yhat : Y_hat), P.compPrior xr yhat ≠ 0 →
      P.revComp yhat xr = relayMarginalRelayChannel W P xr) := rfl

/-- **Counterexample (eq. 107)**: under the literal membership condition
`P ∈ \mathcal{P}_{\mathrm{ind}}` in `mainresult.tex` eq. (107), every member of the literal
correlated-feasible set has
independent inputs `X_s \perp X_r`, whereas there exists a genuinely correlated scheme (`inputPMF`
with `X_s = X_r`) satisfying `IsCorScheme` that is excluded by `IsIndScheme`. -/
theorem exists_corFeasibleLiteral_not_correlated :
    ∃ (W : DiscreteRelayChannel Bool Bool Bool Bool) (P : CFScheme Bool Bool Bool Bool),
      IsCorScheme W P ∧ ¬ IsIndScheme P := by
  let W : DiscreteRelayChannel Bool Bool Bool Bool := fun _ _ ↦ PMF.uniformFintype (Bool × Bool)
  let diagInput : PMF (Bool × Bool) := PMF.ofFintype
    (fun z : Bool × Bool ↦ if z.1 = z.2 then (1 / 2 : ℝ≥0∞) else 0)
    (by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, add_zero, zero_add, one_div]
      exact ENNReal.inv_two_add_inv_two)
  let P : CFScheme Bool Bool Bool Bool :=
    { inputPMF := diagInput
      revComp := fun _ _ ↦ PMF.uniformFintype Bool
      compPrior := fun _ ↦ PMF.uniformFintype Bool }
  refine ⟨W, P, ?_, ?_⟩
  · intro xr yhat _
    ext yr
    have hxr : (∑ xs : Bool, (P.inputPMF (xs, xr)).toReal) = 1 / 2 := by
      cases xr <;> simp [P, diagInput, PMF.ofFintype_apply]
    have hxr_ne : (∑ xs : Bool, (P.inputPMF (xs, xr)).toReal) ≠ 0 := by rw [hxr]; norm_num
    apply (ENNReal.toReal_eq_toReal_iff' ((P.revComp yhat xr).apply_ne_top yr)
      ((relayMarginalRelayChannel W P xr).apply_ne_top yr)).mp
    rw [relayMarginalRelayChannel_apply W P xr hxr_ne yr]
    simp only [P, W, PMF.uniformFintype_apply, Fintype.card_bool, Fintype.card_prod,
      ENNReal.toReal_inv]
    cases xr <;> simp [diagInput, PMF.ofFintype_apply] <;> norm_num
  · intro hind
    rw [isIndScheme_def] at hind
    have htf := congrArg (fun q : PMF (Bool × Bool) ↦ (q (true, false)).toReal) hind
    have hlhs : (P.inputPMF (true, false)).toReal = 0 := by
      simp [P, diagInput, PMF.ofFintype_apply]
    have hrhs : (((P.inputPMF.map Prod.fst).bind fun xs ↦
        (P.inputPMF.map Prod.snd).map fun xr ↦ (xs, xr)) (true, false)).toReal = 1 / 4 := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
        simp [P, diagInput, PMF.ofFintype_apply]
        norm_num
      · intro a _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [hlhs, hrhs] at htf
    norm_num at htf

/-- Bayes inversion of a prior `p : PMF A` and forward kernel `K : A → PMF B` yielding the
posterior `B → PMF A` (defaulting to uniform on zero-mass `b`). -/
def bayesPosterior [Fintype A] [Nonempty A] (p : PMF A) (K : A → PMF B) (b : B) : PMF A :=
  let den : ℝ := ∑ a : A, (p a).toReal * (K a b).toReal
  if hden : den = 0 then PMF.uniformFintype A
  else PMF.ofFintype (fun a : A ↦ ENNReal.ofReal (((p a).toReal * (K a b).toReal) / den)) (by
    have hden_pos : 0 < den := lt_of_le_of_ne
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Ne.symm hden)
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity, ← Finset.sum_div,
      div_self hden_pos.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `bayesPosterior`. -/
lemma bayesPosterior_def [Fintype A] [Nonempty A] (p : PMF A) (K : A → PMF B) (b : B) :
    bayesPosterior p K b =
      let den : ℝ := ∑ a : A, (p a).toReal * (K a b).toReal
      if hden : den = 0 then PMF.uniformFintype A
      else PMF.ofFintype
        (fun a : A ↦ ENNReal.ofReal (((p a).toReal * (K a b).toReal) / den)) (by
          have hden_pos : 0 < den := lt_of_le_of_ne
            (Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Ne.symm hden)
          rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity, ← Finset.sum_div,
            div_self hden_pos.ne', ENNReal.ofReal_one]) := rfl

/-- Pointwise real value of `bayesPosterior` when the normalizing denominator is nonzero. -/
theorem toReal_bayesPosterior_apply [Fintype A] [Nonempty A] (p : PMF A) (K : A → PMF B)
    (b : B) (hden : (∑ a : A, (p a).toReal * (K a b).toReal) ≠ 0) (a : A) :
    (bayesPosterior p K b a).toReal =
      ((p a).toReal * (K a b).toReal) / ∑ a' : A, (p a').toReal * (K a' b).toReal := by
  dsimp only [bayesPosterior]
  rw [dite_eq_right fun h ↦ False.elim (hden h), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (by positivity)]

/-- Joint 5-tuple PMF `(X_s, X_r, Y_hat, Y_r, Y_d)` under `p_{\mathrm{cf}}` where `Y_hat` given
`(Y_r, X_r)` uses `bayesPosterior (P.compPrior xr) (fun yhat ↦ P.revComp yhat xr) yr`
(Bayes-repaired version of eqs. (22) and (29)). -/
def cfJointPMF [Fintype Y_hat] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    PMF (X_s × X_r × Y_hat × Y_r × Y_d) :=
  P.inputPMF.bind fun ⟨xs, xr⟩ ↦
    (W xs xr).bind fun ⟨yr, yd⟩ ↦
      (bayesPosterior (P.compPrior xr) (fun yhat ↦ P.revComp yhat xr) yr).map fun yhat ↦
        (xs, xr, yhat, yr, yd)

/-- Definitional unfolding of `cfJointPMF`. -/
lemma cfJointPMF_def [Fintype Y_hat] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    cfJointPMF W P = P.inputPMF.bind fun ⟨xs, xr⟩ ↦
      (W xs xr).bind fun ⟨yr, yd⟩ ↦
        (bayesPosterior (P.compPrior xr) (fun yhat ↦ P.revComp yhat xr) yr).map fun yhat ↦
          (xs, xr, yhat, yr, yd) := rfl

/-- Pointwise evaluation of `cfJointPMF`. -/
@[simp, grind =]
theorem cfJointPMF_apply [Fintype Y_hat] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (xs : X_s) (xr : X_r) (yhat : Y_hat) (yr : Y_r) (yd : Y_d) :
    cfJointPMF W P (xs, xr, yhat, yr, yd) =
      P.inputPMF (xs, xr) * W xs xr (yr, yd) *
        bayesPosterior (P.compPrior xr) (fun yh ↦ P.revComp yh xr) yr yhat := by
  classical
  rw [cfJointPMF, PMF.bind_apply, tsum_eq_single (xs, xr)]
  · rw [PMF.bind_apply, tsum_eq_single (yr, yd)]
    · rw [PMF.map_apply, tsum_eq_single yhat]
      · simp [mul_assoc]
      · intro yh' hyh'; simp [hyh'.symm]
    · rintro ⟨yr', yd'⟩ hy'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      rintro yh'
      simp only [ite_eq_right_iff, Prod.mk.injEq]
      rintro ⟨_, _, _, rfl, rfl⟩
      exact False.elim (hy' rfl)
  · rintro ⟨xs', xr'⟩ hx'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro ⟨yr', yd'⟩
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro yh'
    simp only [ite_eq_right_iff, Prod.mk.injEq]
    rintro ⟨rfl, rfl, _, _, _⟩
    exact False.elim (hx' rfl)

/-- Joint 5-tuple PMF `(X_s, X_r, Y_hat, Y_r, Y_d)` under `p_{\mathrm{for}}` where `Y_hat` given
`(Y_r, X_r)` uses `bayesPosterior (P.compPrior xr) (fun _ ↦ relayMarginalRelayChannel W P xr) yr`
(Bayes-repaired version of eqs. (20) and (27)). -/
def forJointPMF [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    PMF (X_s × X_r × Y_hat × Y_r × Y_d) :=
  P.inputPMF.bind fun ⟨xs, xr⟩ ↦
    (W xs xr).bind fun ⟨yr, yd⟩ ↦
      (bayesPosterior (P.compPrior xr) (fun _ ↦ relayMarginalRelayChannel W P xr) yr).map
        fun yhat ↦ (xs, xr, yhat, yr, yd)

/-- Definitional unfolding of `forJointPMF`. -/
lemma forJointPMF_def [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    forJointPMF W P = P.inputPMF.bind fun ⟨xs, xr⟩ ↦
      (W xs xr).bind fun ⟨yr, yd⟩ ↦
        (bayesPosterior (P.compPrior xr) (fun _ ↦ relayMarginalRelayChannel W P xr) yr).map
          fun yhat ↦ (xs, xr, yhat, yr, yd) := rfl

/-- Pointwise evaluation of `forJointPMF`. -/
@[simp, grind =]
theorem forJointPMF_apply [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (xs : X_s) (xr : X_r) (yhat : Y_hat) (yr : Y_r) (yd : Y_d) :
    forJointPMF W P (xs, xr, yhat, yr, yd) =
      P.inputPMF (xs, xr) * W xs xr (yr, yd) *
        bayesPosterior (P.compPrior xr) (fun _ ↦ relayMarginalRelayChannel W P xr) yr yhat := by
  classical
  rw [forJointPMF, PMF.bind_apply, tsum_eq_single (xs, xr)]
  · rw [PMF.bind_apply, tsum_eq_single (yr, yd)]
    · rw [PMF.map_apply, tsum_eq_single yhat]
      · simp [mul_assoc]
      · intro yh' hyh'; simp [hyh'.symm]
    · rintro ⟨yr', yd'⟩ hy'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      rintro yh'
      simp only [ite_eq_right_iff, Prod.mk.injEq]
      rintro ⟨_, _, _, rfl, rfl⟩
      exact False.elim (hy' rfl)
  · rintro ⟨xs', xr'⟩ hx'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro ⟨yr', yd'⟩
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro yh'
    simp only [ite_eq_right_iff, Prod.mk.injEq]
    rintro ⟨rfl, rfl, _, _, _⟩
    exact False.elim (hx' rfl)

end CompressForwardAndCounterexamples

end Papers.arxiv_2609_15709

end
