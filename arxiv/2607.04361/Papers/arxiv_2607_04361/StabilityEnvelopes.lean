module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.Constants

/-!
# Class-$\mathcal{KL}$ Stability Envelopes for Truncated Volterra Feedback

This module formalizes the recursive class-$\mathcal{KL}$ stability envelopes used in the
asymptotic stability proofs (Section 9 Steps 4–5 and Section 10 Step 4) for the truncated
Volterra feedback controller in both the spatial sup-norm and the $L^2(0, 1)$ norm.

## Main declarations

* Sup-norm envelope (Section 9 Steps 4–5): `phiMap`, `alphaMap`, `sigmaIterate`, `sigmaPrev`,
  `klEnvelope`, `phiMap_lt_self`, `isClassKL_klEnvelope`, `le_klEnvelope_of_seq_bound`,
  `le_klEnvelope_of_tail_recursion`, `le_klEnvelope_of_step_bounds`, `epsN_geometric_decay`.
* $L^2$ envelope (Section 10 Step 4): `phi2Map`, `q2Ratio`, `alpha2Map`, `sigma2Iterate`,
  `sigma2Prev`, `klEnvelope2`, `q2Ratio_lt_one`, `phi2Map_le_q2Ratio_mul`, `phi2Map_lt_self`,
  `isClassKL_klEnvelope2`, `le_klEnvelope2_of_seq_bound`, `le_klEnvelope2_of_tail_recursion`,
  `le_klEnvelope2_of_step_bounds`.

## Source correspondence

Formalizes the class-$\mathcal{KL}$ stability envelope constructions of `arXiv:2607.04361v1`:
* Section 9 (`sec:mainproof`), Steps 4–5 (`eq:Phidef`–`eq:KL_assembled`): `phiMap`, `alphaMap`,
  `sigmaIterate`, `sigmaPrev`, `klEnvelope`, `isClassKL_klEnvelope`,
  `le_klEnvelope_of_step_bounds`, `epsN_geometric_decay`.
* Section 10 (`sec:L2`), Step 4 (`eq:Phi2def`–`eq:alpha2def`): `phi2Map`, `q2Ratio`, `alpha2Map`,
  `sigma2Iterate`, `sigma2Prev`, `klEnvelope2`, `isClassKL_klEnvelope2`,
  `le_klEnvelope2_of_step_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04361

/-! ### Section 1: Sequence interpolation and shared envelope engine -/

private theorem isClassK_convex_comb {a θ : ℝ} {f g : ℝ → ℝ} (hf : IsClassK a f)
    (hg : IsClassK a g) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsClassK a (fun s ↦ (1 - θ) * f s + θ * g s) := by
  rw [isClassK_iff] at hf hg ⊢
  refine ⟨(continuousOn_const.mul hf.1).add (continuousOn_const.mul hg.1), ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hlt
    have hf_lt := hf.2.1 hs₁ hs₂ hlt; have hg_lt := hg.2.1 hs₁ hs₂ hlt
    rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · simpa using hf_lt
    · have h1 := mul_le_mul_of_nonneg_left hf_lt.le (sub_nonneg.mpr hθ1)
      have h2 := mul_lt_mul_of_pos_left hg_lt hθ_pos
      linarith
  · simp [hf.2.2, hg.2.2]

private theorem isClassK_nonneg_of_mem {a : ℝ} {f : ℝ → ℝ} (hf : IsClassK a f)
    {s : ℝ} (hs : s ∈ Set.Ico 0 a) : 0 ≤ f s := by
  rw [isClassK_iff] at hf
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · exact hf.2.2.ge
  · have hlt := hf.2.1 ⟨le_rfl, lt_of_le_of_lt hs.1 hs.2⟩ hs hs_pos
    rw [hf.2.2] at hlt; exact hlt.le

/-- Piecewise-linear time interpolation `seqInterp` of a pointwise strictly decreasing sequence
of class-$\mathcal{K}$ functions converging to `0` is of class $\mathcal{KL}$. -/
theorem isClassKL_seqInterp {a : ℝ} {f : ℕ → ℝ → ℝ} (hfK : ∀ k, IsClassK a (f k))
    (hf_anti : ∀ s ∈ Set.Ioo 0 a, ∀ k, f (k + 1) s < f k s)
    (hf_lim : ∀ s ∈ Set.Ioo 0 a, Filter.Tendsto (fun k ↦ f k s) Filter.atTop (nhds 0)) :
    IsClassKL a (fun s t ↦ seqInterp (fun k ↦ f k s) t) := by
  rw [isClassKL_iff]
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · set k := ⌊t⌋₊
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht
    have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hcomb := isClassK_convex_comb (hfK k) (hfK (k + 1)) (sub_nonneg.mpr hk_le) (by linarith)
    have hEq : (fun s ↦ seqInterp (fun j ↦ f j s) t) =
        fun s ↦ (1 - (t - (k : ℝ))) * f k s + (t - (k : ℝ)) * f (k + 1) s :=
      funext fun s ↦ seqInterp_eq_on_Icc (fun j ↦ f j s) k ⟨hk_le, ht_lt.le⟩
    rwa [hEq]
  · exact ⟨continuousOn_seqInterp _, strictAntiOn_seqInterp (hf_anti s hs),
      tendsto_seqInterp_atTop_zero (fun k ↦ isClassK_nonneg_of_mem (hfK k) ⟨hs.1.le, hs.2⟩)
        (fun k ↦ (hf_anti s hs k).le) (hf_lim s hs)⟩

private def EnvelopeProps (a r0 : ℝ) (α Φ : ℝ → ℝ) (σ σPrev : ℕ → ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Ico 0 a, ∀ k, σ k s ∈ Set.Ico 0 r0) ∧ (∀ k, IsClassK a (σ k)) ∧
    (∀ s ∈ Set.Ioo 0 a, StrictAnti (fun k ↦ σ k s)) ∧
    (∀ s ∈ Set.Ico 0 a, Filter.Tendsto (fun k ↦ σ k s) Filter.atTop (nhds 0)) ∧
    IsClassKL a (fun s t ↦ seqInterp (fun k ↦ σPrev k s) t) ∧
    (∀ s ∈ Set.Ico 0 a, ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) →
      σ k s ≤ seqInterp (fun j ↦ σPrev j s) t) ∧
    (∀ s ∈ Set.Ico 0 a, ∀ Y : ℕ → ℝ, (∀ k, 0 ≤ Y k) → Y 0 ≤ α s →
      (∀ k, Y (k + 1) ≤ Φ (Y k)) → ∀ k, Y k ≤ σ k s)

private theorem envelope_core {a r0 rMax q : ℝ} {α Φ : ℝ → ℝ} {σ σPrev : ℕ → ℝ → ℝ}
    (hr0_pos : 0 < r0) (hr0_lt : r0 < rMax) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hα_cont : ContinuousOn α (Set.Ico 0 a)) (hα_mono : StrictMonoOn α (Set.Ico 0 a))
    (hα_zero : α 0 = 0) (hα_lt : ∀ s < a, α s < r0)
    (hΦ_cont : ContinuousOn Φ (Set.Ico 0 rMax)) (hΦ_mono : StrictMonoOn Φ (Set.Ico 0 rMax))
    (hΦ_zero : Φ 0 = 0) (hΦ_le : ∀ r ∈ Set.Icc 0 r0, Φ r ≤ q * r)
    (hσ0 : σ 0 = α) (hσs : ∀ k, σ (k + 1) = fun s ↦ Φ (σ k s))
    (hp0 : ∀ s, σPrev 0 s = 2 * σ 0 s) (hps : ∀ k s, σPrev (k + 1) s = σ k s) :
    EnvelopeProps a r0 α Φ σ σPrev := by
  have hαK : IsClassK a α := (isClassK_iff a α).mpr ⟨hα_cont, hα_mono, hα_zero⟩
  have hΦK : IsClassK rMax Φ := (isClassK_iff rMax Φ).mpr ⟨hΦ_cont, hΦ_mono, hΦ_zero⟩
  have hΦ_r0 : Φ r0 < r0 :=
    lt_of_le_of_lt (hΦ_le r0 ⟨hr0_pos.le, le_rfl⟩) (mul_lt_of_lt_one_left hr0_pos hq1)
  have hmem : ∀ s ∈ Set.Ico 0 a, ∀ k, σ k s ∈ Set.Ico 0 r0 := fun s hs k ↦ by
    induction k with
    | zero => rw [hσ0]; exact ⟨isClassK_nonneg_of_mem hαK hs, hα_lt s hs.2⟩
    | succ k ih =>
        have hk : σ k s ∈ Set.Ico 0 rMax := ⟨ih.1, lt_trans ih.2 hr0_lt⟩
        rw [congrFun (hσs k) s]
        exact ⟨isClassK_nonneg_of_mem hΦK hk,
          lt_trans (hΦ_mono hk ⟨hr0_pos.le, hr0_lt⟩ ih.2) hΦ_r0⟩
  have hpos : ∀ s ∈ Set.Ioo 0 a, ∀ k, 0 < σ k s := fun s hs k ↦ by
    induction k with
    | zero => rw [hσ0, ← hα_zero]; exact hα_mono ⟨le_rfl, lt_trans hs.1 hs.2⟩ ⟨hs.1.le, hs.2⟩ hs.1
    | succ k ih =>
        have hk : σ k s ∈ Set.Ico 0 rMax :=
          ⟨ih.le, lt_trans (hmem s ⟨hs.1.le, hs.2⟩ k).2 hr0_lt⟩
        rw [congrFun (hσs k) s, ← hΦ_zero]; exact hΦ_mono ⟨le_rfl, lt_trans hr0_pos hr0_lt⟩ hk ih
  have hsucc_lt : ∀ s ∈ Set.Ioo 0 a, ∀ k, σ (k + 1) s < σ k s := fun s hs k ↦ by
    have hk := hmem s ⟨hs.1.le, hs.2⟩ k; rw [congrFun (hσs k) s]
    exact lt_of_le_of_lt (hΦ_le _ ⟨hk.1, hk.2.le⟩) (mul_lt_of_lt_one_left (hpos s hs k) hq1)
  have hzero : ∀ k, σ k 0 = 0 := fun k ↦ by
    induction k with
    | zero => rw [hσ0, hα_zero]
    | succ k ih => rw [congrFun (hσs k) 0, ih, hΦ_zero]
  have hσK : ∀ k, IsClassK a (σ k) := fun k ↦ by
    rw [isClassK_iff]; refine ⟨?_, ?_, hzero k⟩
    · induction k with
      | zero => rwa [hσ0]
      | succ k ih =>
          rw [hσs k]
          exact hΦ_cont.comp ih fun s hs ↦
            ⟨(hmem s hs k).1, lt_trans (hmem s hs k).2 hr0_lt⟩
    · induction k with
      | zero => rwa [hσ0]
      | succ k ih =>
          intro s₁ hs₁ s₂ hs₂ hlt; rw [congrFun (hσs k) s₁, congrFun (hσs k) s₂]
          exact hΦ_mono ⟨(hmem s₁ hs₁ k).1, lt_trans (hmem s₁ hs₁ k).2 hr0_lt⟩
            ⟨(hmem s₂ hs₂ k).1, lt_trans (hmem s₂ hs₂ k).2 hr0_lt⟩ (ih hs₁ hs₂ hlt)
  have hlim : ∀ s ∈ Set.Ico 0 a, Filter.Tendsto (fun k ↦ σ k s) Filter.atTop (nhds 0) :=
    fun s hs ↦ by
      have hbound : ∀ k, σ k s ≤ q ^ k * α s := fun k ↦ by
        induction k with
        | zero => simp [hσ0]
        | succ k ih =>
            calc σ (k + 1) s = Φ (σ k s) := congrFun (hσs k) s
              _ ≤ q * σ k s := hΦ_le _ ⟨(hmem s hs k).1, (hmem s hs k).2.le⟩
              _ ≤ q * (q ^ k * α s) := mul_le_mul_of_nonneg_left ih hq0
              _ = q ^ (k + 1) * α s := by rw [pow_succ']; ring
      have hlimq : Filter.Tendsto (fun k : ℕ ↦ q ^ k * α s) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (α s)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimq
        (fun k ↦ (hmem s hs k).1) hbound
  have hp_K : ∀ k, IsClassK a (σPrev k) := fun k ↦ by
    cases k with
    | zero =>
        have h0 := hσK 0; rw [isClassK_iff] at h0 ⊢
        have hEq : σPrev 0 = fun s ↦ 2 * σ 0 s := funext hp0
        rw [hEq]
        refine ⟨continuousOn_const.mul h0.1,
          fun s₁ hs₁ s₂ hs₂ hlt ↦ mul_lt_mul_of_pos_left (h0.2.1 hs₁ hs₂ hlt) zero_lt_two, ?_⟩
        simp [h0.2.2]
    | succ k => have hEq : σPrev (k + 1) = σ k := funext (hps k); rw [hEq]; exact hσK k
  have hp_anti : ∀ s ∈ Set.Ioo 0 a, ∀ k, σPrev (k + 1) s < σPrev k s := fun s hs k ↦ by
    cases k with
    | zero => rw [hps, hp0]; linarith [hpos s hs 0]
    | succ k => rw [hps, hps]; exact hsucc_lt s hs k
  have hp_le : ∀ s ∈ Set.Ico 0 a, ∀ k, σPrev (k + 1) s ≤ σPrev k s := fun s hs k ↦ by
    cases k with
    | zero => rw [hps, hp0]; linarith [(hmem s hs 0).1]
    | succ k =>
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp [hps, hzero]
        · rw [hps, hps]; exact (hsucc_lt s ⟨hs_pos, hs.2⟩ k).le
  have hp_lim : ∀ s ∈ Set.Ioo 0 a, Filter.Tendsto (fun k ↦ σPrev k s) Filter.atTop (nhds 0) :=
    fun s hs ↦ by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      simpa [hps] using hlim s ⟨hs.1.le, hs.2⟩
  refine ⟨hmem, hσK, fun s hs ↦ strictAnti_nat_of_succ_lt (hsucc_lt s hs), hlim,
    isClassKL_seqInterp hp_K hp_anti hp_lim, ?_, ?_⟩
  · intro s hs k t ht
    rw [seqInterp_eq_on_Icc _ k ht, hps]
    have hstep := hp_le s hs k; rw [hps] at hstep
    have ht0 : 0 ≤ t - (k : ℝ) := sub_nonneg.mpr ht.1
    have ht1 : 0 ≤ 1 - (t - (k : ℝ)) := by linarith [ht.2]
    nlinarith
  · intro s hs Y hY0 hYbase hYstep k
    induction k with
    | zero => rwa [congrFun hσ0 s]
    | succ k ih =>
        have hk_lt : σ k s < rMax := lt_trans (hmem s hs k).2 hr0_lt
        rw [congrFun (hσs k) s]
        exact le_trans (hYstep k)
          (hΦ_mono.monotoneOn ⟨hY0 k, lt_of_le_of_lt ih hk_lt⟩ ⟨(hmem s hs k).1, hk_lt⟩ ih)

private theorem sSup_tail_props {r0 : ℝ} {Φ ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ t ≥ 0, 0 ≤ ρ t) (hρ_le : ∀ t ≥ 0, ρ t ≤ r0)
    (hρ_step : ∀ (k : ℕ) (t : ℝ), (k : ℝ) + 1 ≤ t → ρ t ≤ Φ (sSup (ρ '' Set.Ici (k : ℝ)))) :
    let Y : ℕ → ℝ := fun k ↦ sSup (ρ '' Set.Ici (k : ℝ))
    (∀ k, 0 ≤ Y k) ∧ Y 0 ≤ r0 ∧ (∀ k, Y (k + 1) ≤ Φ (Y k)) ∧
      (∀ (k : ℕ) (t : ℝ), (k : ℝ) ≤ t → ρ t ≤ Y k) := by
  intro Y
  have hbdd : ∀ k : ℕ, BddAbove (ρ '' Set.Ici (k : ℝ)) := fun k ↦
    ⟨r0, fun y ⟨t, ht, hy⟩ ↦ hy ▸ hρ_le t (le_trans (Nat.cast_nonneg k) ht)⟩
  have hne : ∀ k : ℕ, (ρ '' Set.Ici (k : ℝ)).Nonempty :=
    fun k ↦ ⟨ρ (k : ℝ), (k : ℝ), le_rfl, rfl⟩
  refine ⟨fun k ↦ le_trans (hρ_nonneg (k : ℝ) (Nat.cast_nonneg k))
      (le_csSup (hbdd k) ⟨(k : ℝ), le_rfl, rfl⟩), ?_, ?_,
    fun k t ht ↦ le_csSup (hbdd k) ⟨t, ht, rfl⟩⟩
  · refine csSup_le (hne 0) fun y ⟨t, ht, hy⟩ ↦ hy ▸ hρ_le t (by simpa using ht)
  · intro k
    refine csSup_le (hne (k + 1)) fun y ⟨t, ht, hy⟩ ↦ hy ▸ hρ_step k t ?_
    simpa [Nat.cast_add, Nat.cast_one] using ht

/-! ### Section 2: Sup-norm class-$\mathcal{KL}$ stability envelope (Section 9, Steps 4–5) -/

/-- The sup-norm contraction map `Φ(r) := lipTInv r0 * epsN N r` on `[0, 1 / C_K)`. -/
noncomputable def phiMap (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 r : ℝ) : ℝ :=
  lipTInv D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r

/-- Definitional unfolding of `phiMap` as a function of `r`. -/
theorem phiMap_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) : phiMap D_K C_K Upsilon_K N r0 =
    fun r ↦ lipTInv D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r := by rfl

/-- Evaluation formula for `phiMap`. -/
@[simp] theorem phiMap_apply (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 r : ℝ) :
    phiMap D_K C_K Upsilon_K N r0 r =
      lipTInv D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r := by rfl

/-- The sup-norm initial linear gain `α(s) := ((1 + lipK r0) / (1 - lipK r0)) * s`. -/
noncomputable def alphaMap (D_K C_K Upsilon_K r0 s : ℝ) : ℝ :=
  ((1 + lipK D_K C_K Upsilon_K r0) / (1 - lipK D_K C_K Upsilon_K r0)) * s

/-- Definitional unfolding of `alphaMap` as a function of `s`. -/
theorem alphaMap_def (D_K C_K Upsilon_K r0 : ℝ) : alphaMap D_K C_K Upsilon_K r0 =
    fun s ↦ ((1 + lipK D_K C_K Upsilon_K r0) / (1 - lipK D_K C_K Upsilon_K r0)) * s := by rfl

/-- Evaluation formula for `alphaMap`. -/
@[simp] theorem alphaMap_apply (D_K C_K Upsilon_K r0 s : ℝ) : alphaMap D_K C_K Upsilon_K r0 s =
    ((1 + lipK D_K C_K Upsilon_K r0) / (1 - lipK D_K C_K Upsilon_K r0)) * s := by rfl

/-- Algebraic identity relating `lipTInv`, `1 + lipK`, and `alphaMap`. -/
theorem lipTInv_mul_one_add_lipK_mul (D_K C_K Upsilon_K r0 s : ℝ) :
    lipTInv D_K C_K Upsilon_K r0 * ((1 + lipK D_K C_K Upsilon_K r0) * s) =
      alphaMap D_K C_K Upsilon_K r0 s := by rw [alphaMap_apply, lipTInv_def]; ring

/-- Iterated sup-norm majorants `σ_k(s)` defined by `σ_0 := α` and `σ_{k+1} := Φ ∘ σ_k`. -/
noncomputable def sigmaIterate (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) : ℕ → ℝ → ℝ
  | 0 => alphaMap D_K C_K Upsilon_K r0
  | k + 1 => fun s ↦ phiMap D_K C_K Upsilon_K N r0 (sigmaIterate D_K C_K Upsilon_K N r0 k s)

/-- Base case `k = 0` for `sigmaIterate`. -/
theorem sigmaIterate_zero (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s : ℝ) :
    sigmaIterate D_K C_K Upsilon_K N r0 0 s = alphaMap D_K C_K Upsilon_K r0 s := by rfl

/-- Inductive step `k + 1` for `sigmaIterate`. -/
theorem sigmaIterate_succ (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) (k : ℕ) (s : ℝ) :
    sigmaIterate D_K C_K Upsilon_K N r0 (k + 1) s =
      phiMap D_K C_K Upsilon_K N r0 (sigmaIterate D_K C_K Upsilon_K N r0 k s) := by rfl

/-- `sigmaIterate` vanishes at `s = 0` for every index `k`. -/
@[simp] theorem sigmaIterate_at_zero (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) (k : ℕ) :
    sigmaIterate D_K C_K Upsilon_K N r0 k 0 = 0 := by
  induction k with | zero => simp [sigmaIterate_zero] | succ k ih => simp [sigmaIterate_succ, ih]

/-- Shifted sequence `σ_{k-1}(s)` for `k ≥ 0` with `σ_{-1}(s) := 2 * σ_0(s)`. -/
noncomputable def sigmaPrev (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s ↦ 2 * sigmaIterate D_K C_K Upsilon_K N r0 0 s
  | k + 1 => sigmaIterate D_K C_K Upsilon_K N r0 k

/-- Base case `k = 0` for `sigmaPrev`, corresponding to `σ_{-1}(s) = 2 * σ_0(s)`. -/
theorem sigmaPrev_zero (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s : ℝ) :
    sigmaPrev D_K C_K Upsilon_K N r0 0 s = 2 * sigmaIterate D_K C_K Upsilon_K N r0 0 s := by rfl

/-- Shifted step `k + 1` for `sigmaPrev`, equal to `σ_k(s)`. -/
theorem sigmaPrev_succ (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) (k : ℕ) (s : ℝ) :
    sigmaPrev D_K C_K Upsilon_K N r0 (k + 1) s = sigmaIterate D_K C_K Upsilon_K N r0 k s := by rfl

/-- Sup-norm class-$\mathcal{KL}$ envelope `β(s, t)` formed by piecewise-linear interpolation of
`sigmaPrev` on `[0, ∞)`. -/
noncomputable def klEnvelope (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s t : ℝ) : ℝ :=
  seqInterp (fun k ↦ sigmaPrev D_K C_K Upsilon_K N r0 k s) t

/-- Definitional unfolding of `klEnvelope`. -/
theorem klEnvelope_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) :
    klEnvelope D_K C_K Upsilon_K N r0 =
      fun s t ↦ seqInterp (fun k ↦ sigmaPrev D_K C_K Upsilon_K N r0 k s) t := by rfl

/-- Evaluation formula for `klEnvelope`. -/
@[simp] theorem klEnvelope_apply (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s t : ℝ) :
    klEnvelope D_K C_K Upsilon_K N r0 s t =
      seqInterp (fun k ↦ sigmaPrev D_K C_K Upsilon_K N r0 k s) t := by rfl

/-- Linear contraction bound `phiMap r ≤ (phiMap r0 / r0) * r` for `r ∈ [0, r0]`. -/
theorem phiMap_le_ratio_mul {D_K C_K Upsilon_K r0 r : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) (hr : r ∈ Set.Icc 0 r0) :
    phiMap D_K C_K Upsilon_K N r0 r ≤ (phiMap D_K C_K Upsilon_K N r0 r0 / r0) * r := by
  have heps := epsN_le_div_mul (Upsilon_K := Upsilon_K) hD hC hN
    ⟨hr0.1, lt_trans hr0.2 (rStar_lt_inv_CK hD hC)⟩ hr
  calc phiMap D_K C_K Upsilon_K N r0 r
      = lipTInv D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r := phiMap_apply ..
    _ ≤ lipTInv D_K C_K Upsilon_K r0 * ((epsN D_K C_K Upsilon_K N r0 / r0) * r) :=
        mul_le_mul_of_nonneg_left heps (lipTInv_pos hD hC hr0).le
    _ = (phiMap D_K C_K Upsilon_K N r0 r0 / r0) * r := by rw [phiMap_apply]; ring

/-- Strict sub-identity property `phiMap r < r` on `(0, r0]` under `epsN r0 < rhoW r0`. -/
theorem phiMap_lt_self {D_K C_K Upsilon_K r0 r : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0)
    (hr : r ∈ Set.Ioc 0 r0) : phiMap D_K C_K Upsilon_K N r0 r < r := by
  have hphi_r0 : phiMap D_K C_K Upsilon_K N r0 r0 < r0 := by
    calc phiMap D_K C_K Upsilon_K N r0 r0
        = lipTInv D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r0 := phiMap_apply ..
      _ < lipTInv D_K C_K Upsilon_K r0 * rhoW D_K C_K Upsilon_K r0 :=
          mul_lt_mul_of_pos_left hresid (lipTInv_pos hD hC hr0)
      _ = r0 := lipTInv_mul_rhoW hD hC hr0
  exact lt_of_le_of_lt (phiMap_le_ratio_mul hD hC hN hr0 ⟨hr.1.le, hr.2⟩)
    (mul_lt_of_lt_one_left hr.1 ((div_lt_one hr0.1).mpr hphi_r0))

/-- Nonnegativity of `alphaMap s` for `s ≥ 0`. -/
theorem alphaMap_nonneg {D_K C_K Upsilon_K r0 s : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) (hs : 0 ≤ s) :
    0 ≤ alphaMap D_K C_K Upsilon_K r0 s := by
  have hpos := lipK_pos hD hC hr0; rw [alphaMap_apply]
  exact mul_nonneg (div_pos (by linarith) (sub_pos.mpr (lipK_lt_one hD hC hr0))).le hs

/-- Bound `alphaMap s < r0` for `s < rhoU0 r0`. -/
theorem alphaMap_lt_r0 {D_K C_K Upsilon_K r0 s : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) (hs : s < rhoU0 D_K C_K Upsilon_K r0) :
    alphaMap D_K C_K Upsilon_K r0 s < r0 := by
  have hpos := lipK_pos hD hC hr0
  have hadd : 1 + lipK D_K C_K Upsilon_K r0 ≠ 0 := by linarith
  have hsub : 1 - lipK D_K C_K Upsilon_K r0 ≠ 0 := (sub_pos.mpr (lipK_lt_one hD hC hr0)).ne'
  have hcoeff : 0 < (1 + lipK D_K C_K Upsilon_K r0) / (1 - lipK D_K C_K Upsilon_K r0) :=
    div_pos (by linarith) (sub_pos.mpr (lipK_lt_one hD hC hr0))
  have hmul : alphaMap D_K C_K Upsilon_K r0 (rhoU0 D_K C_K Upsilon_K r0) = r0 := by
    rw [alphaMap_apply, rhoU0_def]; field_simp [hadd, hsub]
  calc alphaMap D_K C_K Upsilon_K r0 s
      < alphaMap D_K C_K Upsilon_K r0 (rhoU0 D_K C_K Upsilon_K r0) := by
        rw [alphaMap_apply, alphaMap_apply]; exact mul_lt_mul_of_pos_left hs hcoeff
    _ = r0 := hmul

private theorem sup_core {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0) :
    EnvelopeProps (rhoU0 D_K C_K Upsilon_K r0) r0 (alphaMap D_K C_K Upsilon_K r0)
      (phiMap D_K C_K Upsilon_K N r0) (sigmaIterate D_K C_K Upsilon_K N r0)
      (sigmaPrev D_K C_K Upsilon_K N r0) := by
  have hlip_pos := lipK_pos hD hC hr0
  have hcoeff : 0 < (1 + lipK D_K C_K Upsilon_K r0) / (1 - lipK D_K C_K Upsilon_K r0) :=
    div_pos (by linarith) (sub_pos.mpr (lipK_lt_one hD hC hr0))
  have hr0_lt : r0 < 1 / C_K := lt_trans hr0.2 (rStar_lt_inv_CK hD hC)
  have hphi_nonneg : 0 ≤ phiMap D_K C_K Upsilon_K N r0 r0 := by
    rw [phiMap_apply]
    exact mul_nonneg (lipTInv_pos hD hC hr0).le (epsN_nonneg hD hC ⟨hr0.1.le, hr0_lt⟩)
  exact envelope_core hr0.1 hr0_lt (div_nonneg hphi_nonneg hr0.1.le)
    ((div_lt_one hr0.1).mpr (phiMap_lt_self hD hC hN hr0 hresid ⟨hr0.1, le_rfl⟩))
    (by rw [alphaMap_def]; exact (continuous_const.mul continuous_id).continuousOn)
    (fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt hcoeff) (by simp)
    (fun _ hs ↦ alphaMap_lt_r0 hD hC hr0 hs)
    (by rw [phiMap_def]; exact continuousOn_const.mul (continuousOn_epsN hC N))
    (fun _ hr₁ _ hr₂ hlt ↦
      mul_lt_mul_of_pos_left (strictMonoOn_epsN hD hC hN hr₁ hr₂ hlt) (lipTInv_pos hD hC hr0))
    (by simp) (fun _ hr ↦ phiMap_le_ratio_mul hD hC hN hr0 hr)
    (funext (sigmaIterate_zero D_K C_K Upsilon_K N r0))
    (fun k ↦ funext (sigmaIterate_succ D_K C_K Upsilon_K N r0 k))
    (sigmaPrev_zero D_K C_K Upsilon_K N r0) (sigmaPrev_succ D_K C_K Upsilon_K N r0)

/-- Invariance of `[0, r0)` under `sigmaIterate` for `s ∈ [0, rhoU0 r0)`. -/
theorem sigmaIterate_lt_r0 {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU0 D_K C_K Upsilon_K r0)) (k : ℕ) :
    sigmaIterate D_K C_K Upsilon_K N r0 k s < r0 := ((sup_core hD hC hN hr0 hresid).1 s hs k).2

/-- Each iterate `σ_k` is of class $\mathcal{K}$ on `[0, rhoU0 r0)`. -/
theorem isClassK_sigmaIterate {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0) (k : ℕ) :
    IsClassK (rhoU0 D_K C_K Upsilon_K r0) (sigmaIterate D_K C_K Upsilon_K N r0 k) :=
  (sup_core hD hC hN hr0 hresid).2.1 k

/-- Continuity of `s ↦ σ_k(s)` on `[0, rhoU0 r0)`. -/
theorem sigmaIterate_continuousOn {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0) (k : ℕ) :
    ContinuousOn (sigmaIterate D_K C_K Upsilon_K N r0 k) (Set.Ico 0 (rhoU0 D_K C_K Upsilon_K r0)) :=
  ((isClassK_iff ..).mp (isClassK_sigmaIterate hD hC hN hr0 hresid k)).1

/-- Strict monotonicity of `s ↦ σ_k(s)` on `[0, rhoU0 r0)`. -/
theorem sigmaIterate_strictMonoOn {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0) (k : ℕ) :
    StrictMonoOn (sigmaIterate D_K C_K Upsilon_K N r0 k) (Set.Ico 0 (rhoU0 D_K C_K Upsilon_K r0)) :=
  ((isClassK_iff ..).mp (isClassK_sigmaIterate hD hC hN hr0 hresid k)).2.1

/-- Strict antitone property of `k ↦ σ_k(s)` for `s ∈ (0, rhoU0 r0)`. -/
theorem sigmaIterate_strictAnti {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ioo 0 (rhoU0 D_K C_K Upsilon_K r0)) :
    StrictAnti (fun k ↦ sigmaIterate D_K C_K Upsilon_K N r0 k s) :=
  (sup_core hD hC hN hr0 hresid).2.2.1 s hs

/-- Convergence `σ_k(s) → 0` as `k → ∞` for `s ∈ [0, rhoU0 r0)`. -/
theorem tendsto_sigmaIterate_atTop_zero {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU0 D_K C_K Upsilon_K r0)) :
    Filter.Tendsto (fun k ↦ sigmaIterate D_K C_K Upsilon_K N r0 k s) Filter.atTop (nhds 0) :=
  (sup_core hD hC hN hr0 hresid).2.2.2.1 s hs

/-- The sup-norm envelope `klEnvelope` is of class $\mathcal{KL}$ on `[0, rhoU0 r0) × [0, ∞)`. -/
theorem isClassKL_klEnvelope {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0) :
    IsClassKL (rhoU0 D_K C_K Upsilon_K r0) (klEnvelope D_K C_K Upsilon_K N r0) :=
  (sup_core hD hC hN hr0 hresid).2.2.2.2.1

/-- If `ρ t ≤ σ_k(s)` on each `[k, k + 1]`, then `ρ t ≤ klEnvelope s t` for all `t ≥ 0`. -/
theorem le_klEnvelope_of_seq_bound {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU0 D_K C_K Upsilon_K r0)) {ρ : ℝ → ℝ}
    (hρ : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) →
      ρ t ≤ sigmaIterate D_K C_K Upsilon_K N r0 k s) :
    ∀ t ≥ 0, ρ t ≤ klEnvelope D_K C_K Upsilon_K N r0 s t := fun t ht ↦
  let hk : t ∈ Set.Icc (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) := ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  le_trans (hρ ⌊t⌋₊ t hk) ((sup_core hD hC hN hr0 hresid).2.2.2.2.2.1 s hs ⌊t⌋₊ t hk)

/-- Tail-recursion envelope bound: any `ρ` majorized on `[k, ∞)` by `Y_k` satisfying
`0 ≤ Y_k`, `Y_0 ≤ α(s)`, and `Y_{k+1} ≤ Φ(Y_k)` obeys `ρ t ≤ klEnvelope s t` for all `t ≥ 0`. -/
theorem le_klEnvelope_of_tail_recursion {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU0 D_K C_K Upsilon_K r0)) {Y : ℕ → ℝ} (hY_nonneg : ∀ k, 0 ≤ Y k)
    (hY0 : Y 0 ≤ alphaMap D_K C_K Upsilon_K r0 s)
    (hY_step : ∀ k, Y (k + 1) ≤ phiMap D_K C_K Upsilon_K N r0 (Y k))
    {ρ : ℝ → ℝ} (hρ : ∀ (k : ℕ) (t : ℝ), (k : ℝ) ≤ t → ρ t ≤ Y k) :
    ∀ t ≥ 0, ρ t ≤ klEnvelope D_K C_K Upsilon_K N r0 s t :=
  le_klEnvelope_of_seq_bound hD hC hN hr0 hresid hs fun k t ht ↦ le_trans (hρ k t ht.1)
    ((sup_core hD hC hN hr0 hresid).2.2.2.2.2.2 s hs Y hY_nonneg hY0 hY_step k)

/-- Elimination of the `Φ(y)` branch in `y ≤ max a (Φ y)` for `0 ≤ a` and `y ≤ r0`. -/
theorem le_of_le_max_phiMap {D_K C_K Upsilon_K r0 a y : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0) (ha : 0 ≤ a)
    (hyr0 : y ≤ r0) (hmax : y ≤ max a (phiMap D_K C_K Upsilon_K N r0 y)) : y ≤ a := by
  by_contra hlt; have hay : a < y := lt_of_not_ge hlt
  exact not_le_of_gt (max_lt hay (phiMap_lt_self hD hC hN hr0 hresid
    ⟨lt_of_le_of_lt ha hay, hyr0⟩)) hmax

/-- Supremum step-bounds criterion: if `0 ≤ ρ t ≤ r0` on `[0, ∞)` and `ρ` satisfies the global
`max` bound and sliding-window tail bounds in terms of `sSup (ρ '' Set.Ici (k : ℝ))`, then
`ρ t ≤ klEnvelope s t` for all `t ≥ 0`. -/
theorem le_klEnvelope_of_step_bounds {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K))
    (hresid : epsN D_K C_K Upsilon_K N r0 < rhoW D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU0 D_K C_K Upsilon_K r0)) {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ t ≥ 0, 0 ≤ ρ t) (hρ_le : ∀ t ≥ 0, ρ t ≤ r0)
    (hρ_zero : ∀ t ≥ 0, ρ t ≤ max (alphaMap D_K C_K Upsilon_K r0 s)
      (phiMap D_K C_K Upsilon_K N r0 (sSup (ρ '' Set.Ici (0 : ℝ)))))
    (hρ_step : ∀ (k : ℕ) (t : ℝ), (k : ℝ) + 1 ≤ t →
      ρ t ≤ phiMap D_K C_K Upsilon_K N r0 (sSup (ρ '' Set.Ici (k : ℝ)))) :
    ∀ t ≥ 0, ρ t ≤ klEnvelope D_K C_K Upsilon_K N r0 s t := by
  have ⟨hY0, hYr0, hYstep, hρY⟩ := sSup_tail_props hρ_nonneg hρ_le hρ_step
  have hY0_max : sSup (ρ '' Set.Ici ((0 : ℕ) : ℝ)) ≤ max (alphaMap D_K C_K Upsilon_K r0 s)
      (phiMap D_K C_K Upsilon_K N r0 (sSup (ρ '' Set.Ici ((0 : ℕ) : ℝ)))) :=
    csSup_le ⟨ρ 0, 0, by simp, rfl⟩ fun y ⟨t, ht, hy⟩ ↦ by
      simpa [← hy] using hρ_zero t (by simpa using ht)
  exact le_klEnvelope_of_tail_recursion hD hC hN hr0 hresid hs hY0
    (le_of_le_max_phiMap hD hC hN hr0 hresid (alphaMap_nonneg hD hC hr0 hs.1) hYr0 hY0_max)
    hYstep hρY

/-- Explicit geometric decay factorization of `epsN` in `N`. -/
theorem epsN_geometric_decay (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) :
    epsN D_K C_K Upsilon_K N r0 =
      ((D_K * Real.exp Upsilon_K / C_K) * ((C_K * r0) / (1 - C_K * r0))) *
        (C_K * r0) ^ N := by rw [epsN_def, pow_succ]; ring

/-- The geometric decay base `C_K * r0` satisfies `0 < C_K * r0 < 1` for `r0 ∈ (0, rStar)`. -/
theorem epsN_geometric_decay_ratio {D_K C_K Upsilon_K r0 : ℝ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K)) : 0 < C_K * r0 ∧ C_K * r0 < 1 :=
  ⟨mul_pos hC hr0.1, mul_lt_one_of_lt_rStar hD hC hr0.2⟩

/-! ### Section 3: $L^2$ class-$\mathcal{KL}$ stability envelope (Section 10, Step 4) -/

/-- The $L^2$ contraction map `Φ₂(r) := 2 * lipTInv2 r0 * epsN N r`. -/
noncomputable def phi2Map (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 r : ℝ) : ℝ :=
  2 * lipTInv2 D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r

/-- Definitional unfolding of `phi2Map` as a function of `r`. -/
theorem phi2Map_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) :
    phi2Map D_K C_K Upsilon_K N r0 =
      fun r ↦ 2 * lipTInv2 D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r := by rfl

/-- Evaluation formula for `phi2Map`. -/
@[simp]
theorem phi2Map_apply (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 r : ℝ) :
    phi2Map D_K C_K Upsilon_K N r0 r =
      2 * lipTInv2 D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r := by rfl

/-- The $L^2$ contraction ratio `q₂ := 2 * epsN N r0 / rhoW2 r0`. -/
noncomputable def q2Ratio (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) : ℝ :=
  2 * epsN D_K C_K Upsilon_K N r0 / rhoW2 D_K C_K Upsilon_K r0

/-- Definitional unfolding of `q2Ratio`. -/
theorem q2Ratio_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) :
    q2Ratio D_K C_K Upsilon_K N r0 =
      2 * epsN D_K C_K Upsilon_K N r0 / rhoW2 D_K C_K Upsilon_K r0 := by rfl

/-- The $L^2$ initial linear gain `α₂(s) := ((1 + lipK2 r0) / ((1 - lipK2 r0) * (1 - q₂))) * s`. -/
noncomputable def alpha2Map (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s : ℝ) : ℝ :=
  ((1 + lipK2 D_K C_K Upsilon_K r0) /
    ((1 - lipK2 D_K C_K Upsilon_K r0) * (1 - q2Ratio D_K C_K Upsilon_K N r0))) * s

/-- Definitional unfolding of `alpha2Map` as a function of `s`. -/
theorem alpha2Map_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) :
    alpha2Map D_K C_K Upsilon_K N r0 = fun s ↦ ((1 + lipK2 D_K C_K Upsilon_K r0) /
      ((1 - lipK2 D_K C_K Upsilon_K r0) * (1 - q2Ratio D_K C_K Upsilon_K N r0))) * s := by rfl

/-- Evaluation formula for `alpha2Map`. -/
@[simp]
theorem alpha2Map_apply (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s : ℝ) :
    alpha2Map D_K C_K Upsilon_K N r0 s = ((1 + lipK2 D_K C_K Upsilon_K r0) /
      ((1 - lipK2 D_K C_K Upsilon_K r0) * (1 - q2Ratio D_K C_K Upsilon_K N r0))) * s := by rfl

/-- Algebraic identity relating `lipTInv2`, `1 + lipK2`, `1 - q2Ratio`, and `alpha2Map`. -/
theorem lipTInv2_mul_one_add_lipK2_mul_div (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s : ℝ) :
    (lipTInv2 D_K C_K Upsilon_K r0 * ((1 + lipK2 D_K C_K Upsilon_K r0) * s)) /
        (1 - q2Ratio D_K C_K Upsilon_K N r0) =
      alpha2Map D_K C_K Upsilon_K N r0 s := by
  rw [alpha2Map_apply, lipTInv2_def, one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring

/-- Iterated $L^2$ majorants `σ^{(2)}_k(s)` defined by `σ^{(2)}_0 := α₂` and
`σ^{(2)}_{k+1} := Φ₂ ∘ σ^{(2)}_k`. -/
noncomputable def sigma2Iterate (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) : ℕ → ℝ → ℝ
  | 0 => alpha2Map D_K C_K Upsilon_K N r0
  | k + 1 => fun s ↦ phi2Map D_K C_K Upsilon_K N r0 (sigma2Iterate D_K C_K Upsilon_K N r0 k s)

/-- Base case `k = 0` for `sigma2Iterate`. -/
theorem sigma2Iterate_zero (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s : ℝ) :
    sigma2Iterate D_K C_K Upsilon_K N r0 0 s = alpha2Map D_K C_K Upsilon_K N r0 s := by rfl

/-- Inductive step `k + 1` for `sigma2Iterate`. -/
theorem sigma2Iterate_succ (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) (k : ℕ) (s : ℝ) :
    sigma2Iterate D_K C_K Upsilon_K N r0 (k + 1) s =
      phi2Map D_K C_K Upsilon_K N r0 (sigma2Iterate D_K C_K Upsilon_K N r0 k s) := by rfl

/-- `sigma2Iterate` vanishes at `s = 0` for every index `k`. -/
@[simp]
theorem sigma2Iterate_at_zero (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) (k : ℕ) :
    sigma2Iterate D_K C_K Upsilon_K N r0 k 0 = 0 := by
  induction k with
  | zero => simp [sigma2Iterate_zero]
  | succ k ih => simp [sigma2Iterate_succ, ih]

/-- Shifted $L^2$ sequence `σ^{(2)}_{k-1}(s)` for `k ≥ 0` with
`σ^{(2)}_{-1}(s) := 2 * σ^{(2)}_0(s)`. -/
noncomputable def sigma2Prev (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s ↦ 2 * sigma2Iterate D_K C_K Upsilon_K N r0 0 s
  | k + 1 => sigma2Iterate D_K C_K Upsilon_K N r0 k

/-- Base case `k = 0` for `sigma2Prev`. -/
theorem sigma2Prev_zero (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s : ℝ) :
    sigma2Prev D_K C_K Upsilon_K N r0 0 s = 2 * sigma2Iterate D_K C_K Upsilon_K N r0 0 s := by rfl

/-- Shifted step `k + 1` for `sigma2Prev`. -/
theorem sigma2Prev_succ (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) (k : ℕ) (s : ℝ) :
    sigma2Prev D_K C_K Upsilon_K N r0 (k + 1) s = sigma2Iterate D_K C_K Upsilon_K N r0 k s := by rfl

/-- $L^2$ class-$\mathcal{KL}$ envelope `β₂(s, t)` formed by piecewise-linear interpolation of
`sigma2Prev` on `[0, ∞)`. -/
noncomputable def klEnvelope2 (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s t : ℝ) : ℝ :=
  seqInterp (fun k ↦ sigma2Prev D_K C_K Upsilon_K N r0 k s) t

/-- Definitional unfolding of `klEnvelope2`. -/
theorem klEnvelope2_def (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 : ℝ) :
    klEnvelope2 D_K C_K Upsilon_K N r0 =
      fun s t ↦ seqInterp (fun k ↦ sigma2Prev D_K C_K Upsilon_K N r0 k s) t := by rfl

/-- Evaluation formula for `klEnvelope2`. -/
@[simp]
theorem klEnvelope2_apply (D_K C_K Upsilon_K : ℝ) (N : ℕ) (r0 s t : ℝ) :
    klEnvelope2 D_K C_K Upsilon_K N r0 s t =
      seqInterp (fun k ↦ sigma2Prev D_K C_K Upsilon_K N r0 k s) t := by rfl

private theorem r2Star_lt_inv_CK {D_K C_K Upsilon_K : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) :
    r2Star D_K C_K Upsilon_K < 1 / C_K :=
  lt_of_le_of_lt (r2Star_le_rStar hD hC) (rStar_lt_inv_CK hD hC)

/-- Nonnegativity of `q2Ratio` for `r0 ∈ (0, r2Star)`. -/
theorem q2Ratio_nonneg {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) : 0 ≤ q2Ratio D_K C_K Upsilon_K N r0 := by
  rw [q2Ratio_def]
  exact div_nonneg (mul_nonneg zero_le_two
    (epsN_nonneg hD hC ⟨hr0.1.le, lt_trans hr0.2 (r2Star_lt_inv_CK hD hC)⟩))
    (rhoW2_pos hD hC hr0).le

/-- Under `2 * epsN r0 < rhoW2 r0`, the contraction ratio satisfies `q2Ratio < 1`. -/
theorem q2Ratio_lt_one {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0) :
    q2Ratio D_K C_K Upsilon_K N r0 < 1 := by
  rw [q2Ratio_def]; exact (div_lt_one (rhoW2_pos hD hC hr0)).mpr hresid

/-- Linear contraction bound `phi2Map r ≤ q2Ratio * r` for `r ∈ [0, r0]` and `N ≥ 1`. -/
theorem phi2Map_le_q2Ratio_mul {D_K C_K Upsilon_K r0 r : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K)) (hr : r ∈ Set.Icc 0 r0) :
    phi2Map D_K C_K Upsilon_K N r0 r ≤ q2Ratio D_K C_K Upsilon_K N r0 * r := by
  have heps := epsN_le_div_mul (Upsilon_K := Upsilon_K) hD hC hN
    ⟨hr0.1, lt_trans hr0.2 (r2Star_lt_inv_CK hD hC)⟩ hr
  have hsub : 1 - lipK2 D_K C_K Upsilon_K r0 ≠ 0 := (sub_pos.mpr (lipK2_lt_one hD hC hr0)).ne'
  calc phi2Map D_K C_K Upsilon_K N r0 r
      = 2 * lipTInv2 D_K C_K Upsilon_K r0 * epsN D_K C_K Upsilon_K N r := phi2Map_apply ..
    _ ≤ 2 * lipTInv2 D_K C_K Upsilon_K r0 * ((epsN D_K C_K Upsilon_K N r0 / r0) * r) :=
        mul_le_mul_of_nonneg_left heps (mul_nonneg zero_le_two (lipTInv2_pos hD hC hr0).le)
    _ = q2Ratio D_K C_K Upsilon_K N r0 * r := by
        rw [q2Ratio_def, lipTInv2_def, rhoW2_def]; field_simp [hsub, hr0.1.ne']

/-- Strict sub-identity property `phi2Map r < r` on `(0, r0]` under `2 * epsN r0 < rhoW2 r0`. -/
theorem phi2Map_lt_self {D_K C_K Upsilon_K r0 r : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hr : r ∈ Set.Ioc 0 r0) : phi2Map D_K C_K Upsilon_K N r0 r < r :=
  lt_of_le_of_lt (phi2Map_le_q2Ratio_mul hD hC hN hr0 ⟨hr.1.le, hr.2⟩)
    (mul_lt_of_lt_one_left hr.1 (q2Ratio_lt_one hD hC hr0 hresid))

/-- Exact identity `alpha2Map (rhoU02 r0) = r0`. -/
theorem alpha2Map_mul_rhoU02 {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0) :
    alpha2Map D_K C_K Upsilon_K N r0 (rhoU02 D_K C_K Upsilon_K N r0) = r0 := by
  have hpos := lipK2_pos hD hC hr0
  have hadd : 1 + lipK2 D_K C_K Upsilon_K r0 ≠ 0 := by linarith
  have hsub : 1 - lipK2 D_K C_K Upsilon_K r0 ≠ 0 := (sub_pos.mpr (lipK2_lt_one hD hC hr0)).ne'
  rw [rhoW2_def] at hresid
  have hdiff : (1 - lipK2 D_K C_K Upsilon_K r0) * r0 - 2 * epsN D_K C_K Upsilon_K N r0 ≠ 0 := by
    linarith
  rw [alpha2Map_apply, rhoU02_def, q2Ratio_def, rhoW2_def]
  field_simp [hr0.1.ne', hadd, hsub, hdiff]

/-- Bound `alpha2Map s < r0` for `s < rhoU02 N r0`. -/
theorem alpha2Map_lt_r0 {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hs : s < rhoU02 D_K C_K Upsilon_K N r0) : alpha2Map D_K C_K Upsilon_K N r0 s < r0 := by
  have hpos := lipK2_pos hD hC hr0
  have hcoeff : 0 < (1 + lipK2 D_K C_K Upsilon_K r0) /
      ((1 - lipK2 D_K C_K Upsilon_K r0) * (1 - q2Ratio D_K C_K Upsilon_K N r0)) := div_pos
    (by linarith) (mul_pos (sub_pos.mpr (lipK2_lt_one hD hC hr0))
      (sub_pos.mpr (q2Ratio_lt_one hD hC hr0 hresid)))
  calc alpha2Map D_K C_K Upsilon_K N r0 s
      < alpha2Map D_K C_K Upsilon_K N r0 (rhoU02 D_K C_K Upsilon_K N r0) := by
        rw [alpha2Map_apply, alpha2Map_apply]; exact mul_lt_mul_of_pos_left hs hcoeff
    _ = r0 := alpha2Map_mul_rhoU02 hD hC hr0 hresid

private theorem l2_core {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0) :
    EnvelopeProps (rhoU02 D_K C_K Upsilon_K N r0) r0 (alpha2Map D_K C_K Upsilon_K N r0)
      (phi2Map D_K C_K Upsilon_K N r0) (sigma2Iterate D_K C_K Upsilon_K N r0)
      (sigma2Prev D_K C_K Upsilon_K N r0) := by
  have hlip_pos := lipK2_pos hD hC hr0
  have hcoeff : 0 < (1 + lipK2 D_K C_K Upsilon_K r0) /
      ((1 - lipK2 D_K C_K Upsilon_K r0) * (1 - q2Ratio D_K C_K Upsilon_K N r0)) := div_pos
    (by linarith) (mul_pos (sub_pos.mpr (lipK2_lt_one hD hC hr0))
      (sub_pos.mpr (q2Ratio_lt_one hD hC hr0 hresid)))
  exact envelope_core hr0.1 (lt_trans hr0.2 (r2Star_lt_inv_CK hD hC))
    (q2Ratio_nonneg hD hC hr0) (q2Ratio_lt_one hD hC hr0 hresid)
    (by rw [alpha2Map_def]; exact (continuous_const.mul continuous_id).continuousOn)
    (fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt hcoeff) (by simp)
    (fun _ hs ↦ alpha2Map_lt_r0 hD hC hr0 hresid hs)
    (by rw [phi2Map_def]; exact continuousOn_const.mul (continuousOn_epsN hC N))
    (fun _ hr₁ _ hr₂ hlt ↦ mul_lt_mul_of_pos_left (strictMonoOn_epsN hD hC hN hr₁ hr₂ hlt)
      (mul_pos zero_lt_two (lipTInv2_pos hD hC hr0)))
    (by simp) (fun _ hr ↦ phi2Map_le_q2Ratio_mul hD hC hN hr0 hr)
    (funext (sigma2Iterate_zero D_K C_K Upsilon_K N r0))
    (fun k ↦ funext (sigma2Iterate_succ D_K C_K Upsilon_K N r0 k))
    (sigma2Prev_zero D_K C_K Upsilon_K N r0) (sigma2Prev_succ D_K C_K Upsilon_K N r0)

/-- Invariance of `[0, r0)` under `sigma2Iterate` for `s ∈ [0, rhoU02 N r0)`. -/
theorem sigma2Iterate_lt_r0 {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU02 D_K C_K Upsilon_K N r0)) (k : ℕ) :
    sigma2Iterate D_K C_K Upsilon_K N r0 k s < r0 :=
  ((l2_core hD hC hN hr0 hresid).1 s hs k).2

/-- Each $L^2$ iterate `σ^{(2)}_k` is of class $\mathcal{K}$ on `[0, rhoU02 N r0)`. -/
theorem isClassK_sigma2Iterate {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0) (k : ℕ) :
    IsClassK (rhoU02 D_K C_K Upsilon_K N r0) (sigma2Iterate D_K C_K Upsilon_K N r0 k) :=
  (l2_core hD hC hN hr0 hresid).2.1 k

/-- Continuity of `s ↦ σ^{(2)}_k(s)` on `[0, rhoU02 N r0)`. -/
theorem sigma2Iterate_continuousOn {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0) (k : ℕ) :
    ContinuousOn (sigma2Iterate D_K C_K Upsilon_K N r0 k)
      (Set.Ico 0 (rhoU02 D_K C_K Upsilon_K N r0)) :=
  ((isClassK_iff ..).mp (isClassK_sigma2Iterate hD hC hN hr0 hresid k)).1

/-- Strict monotonicity of `s ↦ σ^{(2)}_k(s)` on `[0, rhoU02 N r0)`. -/
theorem sigma2Iterate_strictMonoOn {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0) (k : ℕ) :
    StrictMonoOn (sigma2Iterate D_K C_K Upsilon_K N r0 k)
      (Set.Ico 0 (rhoU02 D_K C_K Upsilon_K N r0)) :=
  ((isClassK_iff ..).mp (isClassK_sigma2Iterate hD hC hN hr0 hresid k)).2.1

/-- Strict antitone property of `k ↦ σ^{(2)}_k(s)` for `s ∈ (0, rhoU02 N r0)`. -/
theorem sigma2Iterate_strictAnti {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ioo 0 (rhoU02 D_K C_K Upsilon_K N r0)) :
    StrictAnti (fun k ↦ sigma2Iterate D_K C_K Upsilon_K N r0 k s) :=
  (l2_core hD hC hN hr0 hresid).2.2.1 s hs

/-- Convergence `σ^{(2)}_k(s) → 0` as `k → ∞` for `s ∈ [0, rhoU02 N r0)`. -/
theorem tendsto_sigma2Iterate_atTop_zero {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU02 D_K C_K Upsilon_K N r0)) :
    Filter.Tendsto (fun k ↦ sigma2Iterate D_K C_K Upsilon_K N r0 k s) Filter.atTop (nhds 0) :=
  (l2_core hD hC hN hr0 hresid).2.2.2.1 s hs

/-- The $L^2$ envelope `klEnvelope2` is of class $\mathcal{KL}$ on `[0, rhoU02 N r0) × [0, ∞)`. -/
theorem isClassKL_klEnvelope2 {D_K C_K Upsilon_K r0 : ℝ} {N : ℕ} (hD : 0 < D_K) (hC : 0 < C_K)
    (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0) :
    IsClassKL (rhoU02 D_K C_K Upsilon_K N r0) (klEnvelope2 D_K C_K Upsilon_K N r0) :=
  (l2_core hD hC hN hr0 hresid).2.2.2.2.1

/-- If `ρ t ≤ σ^{(2)}_k(s)` on `[k, k + 1]`, then `ρ t ≤ klEnvelope2 s t` for all `t ≥ 0`. -/
theorem le_klEnvelope2_of_seq_bound {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU02 D_K C_K Upsilon_K N r0)) {ρ : ℝ → ℝ}
    (hρ : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) →
      ρ t ≤ sigma2Iterate D_K C_K Upsilon_K N r0 k s) :
    ∀ t ≥ 0, ρ t ≤ klEnvelope2 D_K C_K Upsilon_K N r0 s t := fun t ht ↦
  let hk : t ∈ Set.Icc (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) := ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  le_trans (hρ ⌊t⌋₊ t hk) ((l2_core hD hC hN hr0 hresid).2.2.2.2.2.1 s hs ⌊t⌋₊ t hk)

/-- Tail-recursion $L^2$ envelope bound: any `ρ` majorized on `[k, ∞)` by `Y_k` satisfying
`0 ≤ Y_k`, `Y_0 ≤ α₂(s)`, and `Y_{k+1} ≤ Φ₂(Y_k)` obeys `ρ t ≤ klEnvelope2 s t` for `t ≥ 0`. -/
theorem le_klEnvelope2_of_tail_recursion {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU02 D_K C_K Upsilon_K N r0)) {Y : ℕ → ℝ} (hY_nonneg : ∀ k, 0 ≤ Y k)
    (hY0 : Y 0 ≤ alpha2Map D_K C_K Upsilon_K N r0 s)
    (hY_step : ∀ k, Y (k + 1) ≤ phi2Map D_K C_K Upsilon_K N r0 (Y k))
    {ρ : ℝ → ℝ} (hρ : ∀ (k : ℕ) (t : ℝ), (k : ℝ) ≤ t → ρ t ≤ Y k) :
    ∀ t ≥ 0, ρ t ≤ klEnvelope2 D_K C_K Upsilon_K N r0 s t :=
  le_klEnvelope2_of_seq_bound hD hC hN hr0 hresid hs fun k t ht ↦ le_trans (hρ k t ht.1)
    ((l2_core hD hC hN hr0 hresid).2.2.2.2.2.2 s hs Y hY_nonneg hY0 hY_step k)

/-- Elimination of `Φ₂(y)` from the additive bound `y ≤ lipTInv2 * (1 + lipK2) * s + Φ₂(y)`
to obtain `y ≤ α₂(s)` for `y ∈ [0, r0]`. -/
theorem le_alpha2Map_of_le_add_phi2Map {D_K C_K Upsilon_K r0 s y : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hy0 : 0 ≤ y) (hyr0 : y ≤ r0)
    (hadd : y ≤ lipTInv2 D_K C_K Upsilon_K r0 * ((1 + lipK2 D_K C_K Upsilon_K r0) * s) +
      phi2Map D_K C_K Upsilon_K N r0 y) : y ≤ alpha2Map D_K C_K Upsilon_K N r0 s := by
  have hphi := phi2Map_le_q2Ratio_mul hD hC hN hr0 ⟨hy0, hyr0⟩
  have h1q : 0 < 1 - q2Ratio D_K C_K Upsilon_K N r0 :=
    sub_pos.mpr (q2Ratio_lt_one hD hC hr0 hresid)
  rw [← lipTInv2_mul_one_add_lipK2_mul_div]
  exact (le_div_iff₀' h1q).mpr (by linarith)

/-- Supremum step-bounds $L^2$ criterion: if `0 ≤ ρ t ≤ r0` on `[0, ∞)` and `ρ` satisfies the
additive initial bound and sliding-window tail bounds in terms of `sSup (ρ '' Set.Ici (k : ℝ))`,
then `ρ t ≤ klEnvelope2 s t` for all `t ≥ 0`. -/
theorem le_klEnvelope2_of_step_bounds {D_K C_K Upsilon_K r0 s : ℝ} {N : ℕ} (hD : 0 < D_K)
    (hC : 0 < C_K) (hN : 1 ≤ N) (hr0 : r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K))
    (hresid : 2 * epsN D_K C_K Upsilon_K N r0 < rhoW2 D_K C_K Upsilon_K r0)
    (hs : s ∈ Set.Ico 0 (rhoU02 D_K C_K Upsilon_K N r0)) {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ t ≥ 0, 0 ≤ ρ t) (hρ_le : ∀ t ≥ 0, ρ t ≤ r0)
    (hρ_zero : ∀ t ≥ 0,
      ρ t ≤ lipTInv2 D_K C_K Upsilon_K r0 * ((1 + lipK2 D_K C_K Upsilon_K r0) * s) +
        phi2Map D_K C_K Upsilon_K N r0 (sSup (ρ '' Set.Ici (0 : ℝ))))
    (hρ_step : ∀ (k : ℕ) (t : ℝ), (k : ℝ) + 1 ≤ t →
      ρ t ≤ phi2Map D_K C_K Upsilon_K N r0 (sSup (ρ '' Set.Ici (k : ℝ)))) :
    ∀ t ≥ 0, ρ t ≤ klEnvelope2 D_K C_K Upsilon_K N r0 s t := by
  have ⟨hY0, hYr0, hYstep, hρY⟩ := sSup_tail_props hρ_nonneg hρ_le hρ_step
  have hY0_add : sSup (ρ '' Set.Ici ((0 : ℕ) : ℝ)) ≤
      lipTInv2 D_K C_K Upsilon_K r0 * ((1 + lipK2 D_K C_K Upsilon_K r0) * s) +
        phi2Map D_K C_K Upsilon_K N r0 (sSup (ρ '' Set.Ici ((0 : ℕ) : ℝ))) := by
    refine csSup_le ⟨ρ 0, 0, by simp, rfl⟩ fun y ⟨t, ht, hy⟩ ↦ ?_
    simpa [← hy] using hρ_zero t (by simpa using ht)
  exact le_klEnvelope2_of_tail_recursion hD hC hN hr0 hresid hs hY0
    (le_alpha2Map_of_le_add_phi2Map hD hC hN hr0 hresid (hY0 0) hYr0 hY0_add) hYstep hρY

end Papers.arxiv_2607_04361
