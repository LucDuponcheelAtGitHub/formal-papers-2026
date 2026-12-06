module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23347.BorellTIS
public import Papers.arxiv_2610_23347.Defs
public import Papers.arxiv_2610_23347.Tools

/-!
# Section 4.1–4.2: Deterministic Reduction and Strip Oscillation Tail Bound

Formalization of Sections 4.1 and 4.2 (`\label{sec:proof}`, lines 258–337) of Carles Rovira,
*"Uniform transport processes and the Brownian sheet: the one-parameter rate of convergence is
preserved"* (`arXiv:2610.23347`):

1. **Boundary errors `boundaryError` (`\Delta_n(l, t)`) and strip oscillations `stripOscillation`
   (`Z_l`)** (Section 4.1, lines 266–280), together with the sum representation
   `\Delta_n(l, t) = n^{-\lambda/2} \sum_{k=1}^l D_k(t)` and the rescaled Brownian-sheet identity
   `Z_l = n^{-\lambda/2} \sup_{[0,1]^2} |B_l|`.
2. **Lemma 4.1 (`\label{lem:det-reduction}`, lines 285–306)**: for every `(s, t) ∈ [0, 1]^2`,
   `|W_n(s, t) - W(s, t)| ≤ max_{0 ≤ l ≤ L} |\Delta_n(l, t)| + 2 max_{0 ≤ l ≤ L} Z_l`,
   together with joint continuity of `sheetApprox` and the resulting unit-square supremum bound.
3. **Section 4.2 (`Study of (3)`, lines 319–337)**: Borell–TIS union bound over the `L + 1` strips
   yielding
   `P(max_{0 ≤ l ≤ L} Z_l > n^{-\lambda/2} (m + √(2(q + \lambda + 1) \log n))) ≤ 4 n^{-q-1}`
   and **Equation (3)** (`\label{eq:bound-Z}`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2610_23347

/-! ### 1. Boundary errors `\Delta_n(l, t)` and strip oscillations `Z_l` -/

/-- Boundary error `\Delta_n(l, t) = W_n(l / n^λ, t) - W(l / n^λ, t)` (Section 4.1, line 268). -/
def boundaryError {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n l : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sheetApprox wtWn lam n (stripGridPoint lam n l, t) ω - W (stripGridPoint lam n l, t) ω

/-- Definitional expansion of `boundaryError`. -/
theorem boundaryError_def {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n l : ℕ) (t : ℝ≥0) (ω : Ω) :
    boundaryError W wtWn lam n l t ω =
      sheetApprox wtWn lam n (stripGridPoint lam n l, t) ω -
        W (stripGridPoint lam n l, t) ω := by rfl

/-- Pointwise evaluation of `boundaryError`. -/
@[simp]
theorem boundaryError_apply {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n l : ℕ) (t : ℝ≥0) (ω : Ω) :
    boundaryError W wtWn lam n l t ω =
      sheetApprox wtWn lam n (stripGridPoint lam n l, t) ω -
        W (stripGridPoint lam n l, t) ω := by rfl

/-- Strip oscillation
`Z_l = sup { |W(s, t) - W(l / n^λ, t)| : s ∈ [l / n^λ, (l + 1) / n^λ], t ∈ [0, 1] }`
(Section 4.1, lines 276–279). -/
def stripOscillation {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n l : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun p : ℝ≥0 × ℝ≥0 ↦ |W p ω - W (stripGridPoint lam n l, p.2) ω|) ''
    (Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)) ×ˢ Set.Icc (0 : ℝ≥0) 1))

/-- Definitional expansion of `stripOscillation`. -/
theorem stripOscillation_def {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n l : ℕ) (ω : Ω) :
    stripOscillation W lam n l ω =
      sSup ((fun p : ℝ≥0 × ℝ≥0 ↦ |W p ω - W (stripGridPoint lam n l, p.2) ω|) ''
        (Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)) ×ˢ
          Set.Icc (0 : ℝ≥0) 1)) := by rfl

/-- Pointwise evaluation of `stripOscillation`. -/
@[simp]
theorem stripOscillation_apply {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n l : ℕ) (ω : Ω) :
    stripOscillation W lam n l ω =
      sSup ((fun p : ℝ≥0 × ℝ≥0 ↦ |W p ω - W (stripGridPoint lam n l, p.2) ω|) ''
        (Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)) ×ˢ
          Set.Icc (0 : ℝ≥0) 1)) := by rfl

/-- Nonemptiness of the strip index set `Finset.Icc 0 (stripCount lam n)`. -/
theorem nonempty_Icc_zero_stripCount (lam : ℝ) (n : ℕ) :
    (Finset.Icc 0 (stripCount lam n)).Nonempty :=
  ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩

section BoundaryAndOscillationAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Sum identity `\Delta_n(l, t) = n^{-\lambda / 2} \sum_{k=1}^l D_k(t)` for `0 ≤ l ≤ L`
(Section 4.1, line 271). -/
theorem IsBrownianSheet.boundaryError_eq_mul_sum {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ)
    {n l : ℕ} (hn : 0 < n) (hl : l ≤ stripCount lam n) (t : ℝ≥0) (ω : Ω) :
    boundaryError W wtWn lam n l t ω =
      (n : ℝ) ^ (-(lam / 2)) * ∑ k ∈ Finset.Icc 1 l, stripApproxError W wtWn lam n k t ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [boundaryError_apply, sheetApprox_stripGridPoint wtWn lam hn hl,
    stripBoundaryApprox_eq_mul_sum, ← hW.sum_stripIncrement_eq lam n l t ω,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stripApproxError_apply, rescaledStripBM_apply, mul_sub, ← mul_assoc,
    ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]

/-- At `l = 0`, `\Delta_n(0, t) = 0` for `n > 0`. -/
theorem IsBrownianSheet.boundaryError_zero {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ)
    {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (ω : Ω) :
    boundaryError W wtWn lam n 0 t ω = 0 := by
  rw [hW.boundaryError_eq_mul_sum wtWn lam hn (Nat.zero_le _)]
  simp

/-- Pathwise continuity of `t ↦ \Delta_n(l, t)` for `l ≤ L` and `n > 0`. -/
theorem IsBrownianSheet.continuous_boundaryError {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    {n l : ℕ} (hn : 0 < n) (hl : l ≤ stripCount lam n) (ω : Ω) :
    Continuous (boundaryError W wtWn lam n l · ω) := by
  have heq : (boundaryError W wtWn lam n l · ω) =
      fun t ↦ (n : ℝ) ^ (-(lam / 2)) *
        ∑ k ∈ Finset.Icc 1 l, stripApproxError W wtWn lam n k t ω :=
    funext fun t ↦ hW.boundaryError_eq_mul_sum wtWn lam hn hl t ω
  rw [heq]
  have hterm : ∀ k ∈ Finset.Icc 1 l, Continuous (stripApproxError W wtWn lam n k · ω) :=
    fun k _ ↦ h.continuous_stripApproxError hW n k ω
  fun_prop

/-- Measurability of `ω ↦ \Delta_n(l, t) ω` for `l ≤ L` and `n > 0`. -/
theorem IsBrownianSheet.measurable_boundaryError {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    {n l : ℕ} (hn : 0 < n) (hl : l ≤ stripCount lam n) (t : ℝ≥0) :
    Measurable (boundaryError W wtWn lam n l t) := by
  have heq : boundaryError W wtWn lam n l t =
      fun ω ↦ (n : ℝ) ^ (-(lam / 2)) *
        ∑ k ∈ Finset.Icc 1 l, stripApproxError W wtWn lam n k t ω :=
    funext fun ω ↦ hW.boundaryError_eq_mul_sum wtWn lam hn hl t ω
  rw [heq]
  exact (Finset.measurable_sum _ fun k _ ↦ h.measurable_stripApproxError hW n k t).const_mul _

end BoundaryAndOscillationAPI

/-- For continuous `W · ω` and `s ∈ [l / n^λ, (l + 1) / n^λ]`, `t ∈ [0, 1]`,
`|W(s, t) - W(l / n^λ, t)| ≤ Z_l`. -/
theorem le_stripOscillation_of_mem {Ω : Type*} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (lam : ℝ) (n l : ℕ) {s t : ℝ≥0}
    (hs : s ∈ Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)))
    (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) :
    |W (s, t) ω - W (stripGridPoint lam n l, t) ω| ≤ stripOscillation W lam n l ω := by
  rw [stripOscillation_def]
  have hcomp : IsCompact (Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)) ×ˢ
      Set.Icc (0 : ℝ≥0) 1) := isCompact_Icc.prod isCompact_Icc
  have hcf : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ |W p ω - W (stripGridPoint lam n l, p.2) ω| := by
    have h1 : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ W (stripGridPoint lam n l, p.2) ω :=
      hcont.comp (continuous_const.prodMk continuous_snd)
    exact (hcont.sub h1).abs
  exact le_csSup (hcomp.image hcf).bddAbove ⟨(s, t), ⟨hs, ht⟩, rfl⟩

/-- Nonnegativity of `stripOscillation W lam n l ω` for continuous `W · ω`. -/
theorem stripOscillation_nonneg {Ω : Type*} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (lam : ℝ) (n l : ℕ) :
    0 ≤ stripOscillation W lam n l ω := by
  have hs : stripGridPoint lam n l ∈
      Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)) :=
    ⟨le_rfl, stripGridPoint_mono lam n (Nat.le_succ l)⟩
  have h := le_stripOscillation_of_mem hcont lam n l hs ⟨le_rfl, zero_le_one⟩
  simpa using h

/-- Rescaled Brownian-sheet identity `Z_l = n^{-\lambda / 2} \sup_{[0, 1]^2} |B_l|`
where `B_l = horizIncrementSheet W (l / n^λ) (n^{-λ})` (Section 4.2, line 327). -/
theorem stripOscillation_eq_mul_unitSquareSupAbs {Ω : Type*} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (lam : ℝ) {n : ℕ} (hn : 0 < n) (l : ℕ) (ω : Ω) :
    stripOscillation W lam n l ω =
      (n : ℝ) ^ (-(lam / 2)) *
        unitSquareSupAbs
          (horizIncrementSheet W (stripGridPoint lam n l)
            (Real.toNNReal ((n : ℝ) ^ (-lam)))) ω := by
  set c : ℝ≥0 := Real.toNNReal ((n : ℝ) ^ (-lam))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_lam_pos : (0 : ℝ) < (n : ℝ) ^ lam := Real.rpow_pos_of_pos hn_pos lam
  have hc_coe : (c : ℝ) = (n : ℝ) ^ (-lam) := Real.coe_toNNReal _ (by positivity)
  have hsqrt_c : Real.sqrt (c : ℝ) = (n : ℝ) ^ (-(lam / 2)) := by
    rw [hc_coe, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  have hsqrt_pos : 0 < Real.sqrt (c : ℝ) := by
    rw [hsqrt_c]
    exact Real.rpow_pos_of_pos hn_pos _
  have hcoeff_nonneg : 0 ≤ (n : ℝ) ^ (-(lam / 2)) := (Real.rpow_pos_of_pos hn_pos _).le
  set S₁ : Set ℝ := (fun p : ℝ≥0 × ℝ≥0 ↦ |W p ω - W (stripGridPoint lam n l, p.2) ω|) ''
      (Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)) ×ˢ Set.Icc (0 : ℝ≥0) 1)
  set S₂ : Set ℝ := (fun q : ℝ≥0 × ℝ≥0 ↦
      |horizIncrementSheet W (stripGridPoint lam n l) c q ω|) ''
      (Set.Icc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ≥0) 1)
  have hset : S₁ = ((n : ℝ) ^ (-(lam / 2))) • S₂ := by
    ext y
    constructor
    · rintro ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht⟩, rfl⟩
      let ρ : ℝ≥0 := Real.toNNReal (((s : ℝ) - (stripGridPoint lam n l : ℝ)) * (n : ℝ) ^ lam)
      have hs_sub : 0 ≤ (s : ℝ) - (stripGridPoint lam n l : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs1)
      have hρ_coe : (ρ : ℝ) = ((s : ℝ) - (stripGridPoint lam n l : ℝ)) * (n : ℝ) ^ lam :=
        Real.coe_toNNReal _ (mul_nonneg hs_sub hn_lam_pos.le)
      have hρ_le : ρ ≤ 1 := by
        rw [← NNReal.coe_le_coe, hρ_coe, NNReal.coe_one]
        have hs2' : (s : ℝ) ≤ ((l + 1 : ℕ) : ℝ) / (n : ℝ) ^ lam := by
          simpa [coe_stripGridPoint] using NNReal.coe_le_coe.mpr hs2
        have hdiff : (s : ℝ) - (l : ℝ) / (n : ℝ) ^ lam ≤ 1 / (n : ℝ) ^ lam := by
          have : ((l + 1 : ℕ) : ℝ) / (n : ℝ) ^ lam =
              (l : ℝ) / (n : ℝ) ^ lam + 1 / (n : ℝ) ^ lam := by
            push_cast; ring
          linarith
        rw [coe_stripGridPoint]
        calc ((s : ℝ) - (l : ℝ) / (n : ℝ) ^ lam) * (n : ℝ) ^ lam
            ≤ (1 / (n : ℝ) ^ lam) * (n : ℝ) ^ lam :=
              mul_le_mul_of_nonneg_right hdiff hn_lam_pos.le
          _ = 1 := one_div_mul_cancel hn_lam_pos.ne'
      have hs_eq : stripGridPoint lam n l + c * ρ = s := by
        ext
        push_cast
        rw [hc_coe, hρ_coe, Real.rpow_neg hn_pos.le]
        have hcancel : ((n : ℝ) ^ lam)⁻¹ *
            (((s : ℝ) - (stripGridPoint lam n l : ℝ)) * (n : ℝ) ^ lam) =
            (s : ℝ) - (stripGridPoint lam n l : ℝ) := by
          field_simp [hn_lam_pos.ne']
        rw [hcancel]
        ring
      refine ⟨|horizIncrementSheet W (stripGridPoint lam n l) c (ρ, t) ω|,
        ⟨(ρ, t), ⟨⟨zero_le, hρ_le⟩, ht⟩, rfl⟩, ?_⟩
      dsimp only [smul_eq_mul]
      rw [horizIncrementSheet_apply, hs_eq, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos),
        ← mul_assoc, ← hsqrt_c, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    · rintro ⟨_, ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩, rfl⟩
      have hs_mem : stripGridPoint lam n l + c * ρ ∈
          Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)) := by
        refine ⟨le_self_add, ?_⟩
        rw [← NNReal.coe_le_coe]
        push_cast
        rw [coe_stripGridPoint, coe_stripGridPoint, hc_coe, Real.rpow_neg hn_pos.le]
        have hρ1 : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ.2
        have hstep : ((n : ℝ) ^ lam)⁻¹ * (ρ : ℝ) ≤ ((n : ℝ) ^ lam)⁻¹ := by
          simpa using mul_le_mul_of_nonneg_left hρ1 (inv_nonneg.mpr hn_lam_pos.le)
        have hsplit : ((l + 1 : ℕ) : ℝ) / (n : ℝ) ^ lam =
            (l : ℝ) / (n : ℝ) ^ lam + ((n : ℝ) ^ lam)⁻¹ := by
          push_cast; rw [add_div, one_div]
        linarith
      refine ⟨(stripGridPoint lam n l + c * ρ, t), ⟨hs_mem, ht⟩, ?_⟩
      dsimp only [smul_eq_mul]
      rw [horizIncrementSheet_apply, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos),
        ← mul_assoc, ← hsqrt_c, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  rw [stripOscillation_def, unitSquareSupAbs_def]
  change sSup S₁ = (n : ℝ) ^ (-(lam / 2)) * sSup S₂
  rw [hset]
  exact Real.sSup_smul_of_nonneg hcoeff_nonneg S₂

/-! ### 2. Joint continuity of `sheetApprox` and Lemma 4.1 (`\label{lem:det-reduction}`) -/

private lemma continuous_sheetApprox_aux {Ω : Type*} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hcont : ∀ n k ω, Continuous (wtWn n k · ω)) (lam : ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    Continuous (sheetApprox wtWn lam n · ω) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ lam := Real.rpow_pos_of_pos (by exact_mod_cast hn) lam
  have hcont_bdry : ∀ l : ℕ, Continuous (stripBoundaryApprox wtWn lam n l · ω) := fun l ↦ by
    have heq : (stripBoundaryApprox wtWn lam n l · ω) =
        fun t ↦ (n : ℝ) ^ (-(lam / 2)) * ∑ k ∈ Finset.Icc 1 l, wtWn n k t ω :=
      funext fun t ↦ stripBoundaryApprox_eq_mul_sum wtWn lam n l t ω
    rw [heq]
    have hterm : ∀ k ∈ Finset.Icc 1 l, Continuous (wtWn n k · ω) := fun k _ ↦ hcont n k ω
    fun_prop
  set L := stripCount lam n
  have htail : ContinuousOn (sheetApprox wtWn lam n · ω)
      (Set.Ici (stripGridPoint lam n L) ×ˢ Set.univ) := by
    have heq : Set.EqOn (sheetApprox wtWn lam n · ω)
        (fun p : ℝ≥0 × ℝ≥0 ↦ stripBoundaryApprox wtWn lam n L p.2 ω)
        (Set.Ici (stripGridPoint lam n L) ×ˢ Set.univ) := by
      intro p hp
      exact sheetApprox_of_stripGridPoint_le wtWn lam hn hp.1 ω
    exact ((hcont_bdry L).comp continuous_snd).continuousOn.congr heq
  have hstrip : ∀ l < L, ContinuousOn (sheetApprox wtWn lam n · ω)
      (Set.Icc (stripGridPoint lam n l) (stripGridPoint lam n (l + 1)) ×ˢ Set.univ) := by
    intro l hl
    let g : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦
      (1 - ((p.1 : ℝ) * (n : ℝ) ^ lam - (l : ℝ))) * stripBoundaryApprox wtWn lam n l p.2 ω +
        ((p.1 : ℝ) * (n : ℝ) ^ lam - (l : ℝ)) * stripBoundaryApprox wtWn lam n (l + 1) p.2 ω
    have hg : Continuous g := by
      have hθ : Continuous fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) * (n : ℝ) ^ lam - (l : ℝ) :=
        ((NNReal.continuous_coe.comp continuous_fst).mul continuous_const).sub continuous_const
      exact ((continuous_const.sub hθ).mul ((hcont_bdry l).comp continuous_snd)).add
        (hθ.mul ((hcont_bdry (l + 1)).comp continuous_snd))
    refine hg.continuousOn.congr fun p hp ↦ ?_
    rcases lt_or_eq_of_le hp.1.2 with hlt | heq_s
    · exact sheetApprox_of_mem_strip wtWn lam hn hl hp.1.1 hlt ω
    · have hp1 : p.1 = stripGridPoint lam n (l + 1) := heq_s
      have hu : (p.1 : ℝ) * (n : ℝ) ^ lam = (l : ℝ) + 1 := by
        rw [hp1, coe_stripGridPoint, div_mul_cancel₀ _ hn_pos.ne']
        push_cast; ring
      rw [show sheetApprox wtWn lam n p ω =
          sheetApprox wtWn lam n (stripGridPoint lam n (l + 1), p.2) ω by rw [← hp1]]
      rw [sheetApprox_stripGridPoint wtWn lam hn (Nat.succ_le_of_lt hl)]
      dsimp only [g]
      rw [hu]
      ring
  have hprefix : ∀ m ≤ L, ContinuousOn (sheetApprox wtWn lam n · ω)
      (Set.Icc (0 : ℝ≥0) (stripGridPoint lam n m) ×ˢ Set.univ) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : Set.EqOn (sheetApprox wtWn lam n · ω)
          (fun p : ℝ≥0 × ℝ≥0 ↦ stripBoundaryApprox wtWn lam n 0 p.2 ω)
          (Set.Icc (0 : ℝ≥0) (stripGridPoint lam n 0) ×ˢ Set.univ) := by
        intro p hp
        have hp0 : p.1 = 0 := le_antisymm (by simpa using hp.1.2) zero_le
        rw [show p = (stripGridPoint lam n 0, p.2) by ext <;> simp [hp0]]
        exact sheetApprox_stripGridPoint wtWn lam hn (Nat.zero_le _) p.2 ω
      exact ((hcont_bdry 0).comp continuous_snd).continuousOn.congr heq
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hstrip m (Nat.lt_of_succ_le hm)
      have hunion :
          Set.Icc (0 : ℝ≥0) (stripGridPoint lam n (m + 1)) ×ˢ (Set.univ : Set ℝ≥0) =
            (Set.Icc (0 : ℝ≥0) (stripGridPoint lam n m) ×ˢ Set.univ) ∪
              (Set.Icc (stripGridPoint lam n m) (stripGridPoint lam n (m + 1)) ×ˢ Set.univ) := by
        ext ⟨s, t⟩
        simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true, Set.mem_union]
        constructor
        · intro ⟨h0, hhi⟩
          rcases le_total s (stripGridPoint lam n m) with hle | hge
          · exact Or.inl ⟨h0, hle⟩
          · exact Or.inr ⟨hge, hhi⟩
        · rintro (⟨h0, hle⟩ | ⟨_, hhi⟩)
          · exact ⟨h0, hle.trans (stripGridPoint_mono lam n (Nat.le_succ m))⟩
          · exact ⟨zero_le, hhi⟩
      rw [hunion]
      exact h1.union_of_isClosed h2 (isClosed_Icc.prod isClosed_univ)
        (isClosed_Icc.prod isClosed_univ)
  have huniv : (Set.univ : Set (ℝ≥0 × ℝ≥0)) =
      (Set.Icc (0 : ℝ≥0) (stripGridPoint lam n L) ×ˢ Set.univ) ∪
        (Set.Ici (stripGridPoint lam n L) ×ˢ Set.univ) := by
    ext ⟨s, t⟩
    simp only [Set.mem_univ, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_Ici, and_true,
      true_iff]
    rcases le_total s (stripGridPoint lam n L) with hle | hge
    · exact Or.inl ⟨zero_le, hle⟩
    · exact Or.inr hge
  rw [← continuousOn_univ, huniv]
  exact (hprefix L le_rfl).union_of_isClosed htail (isClosed_Icc.prod isClosed_univ)
    (isClosed_Ici.prod isClosed_univ)

/-- Joint sample-path continuity of `sheetApprox wtWn lam n · ω` for `n > 0`. -/
theorem IsOneParamTransportApprox.continuous_sheetApprox {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (h : IsOneParamTransportApprox W wtWn lam P) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    Continuous (sheetApprox wtWn lam n · ω) :=
  continuous_sheetApprox_aux h.continuous_approx lam hn ω

/-- **Lemma 4.1 (`\label{lem:det-reduction}`, lines 285–306)**: for every `(s, t) ∈ [0, 1]^2`,
`|W_n(s, t) - W(s, t)| ≤ max_{0 ≤ l ≤ L} |\Delta_n(l, t)| + 2 max_{0 ≤ l ≤ L} Z_l`. -/
theorem abs_sheetApprox_sub_le {Ω : Type*} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ} {n : ℕ} (hn : 0 < n)
    {ω : Ω} (hcont : Continuous (W · ω))
    {s t : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ≥0) 1) (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) :
    |sheetApprox wtWn lam n (s, t) ω - W (s, t) ω| ≤
      (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
        (fun l ↦ |boundaryError W wtWn lam n l t ω|) +
      2 * (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
        (fun l ↦ stripOscillation W lam n l ω) := by
  set L := stripCount lam n
  set I := Finset.Icc 0 L
  have hI : I.Nonempty := nonempty_Icc_zero_stripCount lam n
  set MΔ := I.sup' hI (fun l ↦ |boundaryError W wtWn lam n l t ω|)
  set MZ := I.sup' hI (fun l ↦ stripOscillation W lam n l ω)
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ lam := Real.rpow_pos_of_pos (by exact_mod_cast hn) lam
  by_cases hsL : s < stripGridPoint lam n L
  · set u := (s : ℝ) * (n : ℝ) ^ lam
    set l := ⌊u⌋₊
    set θ := u - (l : ℝ)
    have hu_nonneg : 0 ≤ u := by positivity
    have hl_lt : l < L := by
      have hu_lt : u < (L : ℝ) := by
        have h1 : (s : ℝ) < (L : ℝ) / (n : ℝ) ^ lam := by
          simpa [coe_stripGridPoint] using NNReal.coe_lt_coe.mpr hsL
        exact (lt_div_iff₀ hn_pos).mp h1
      exact (Nat.floor_lt hu_nonneg).mpr hu_lt
    have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hu_nonneg)
    have hθ_lt_one : θ < 1 := by
      have := Nat.lt_floor_add_one u
      linarith
    have h1θ_nonneg : 0 ≤ 1 - θ := by linarith
    have hs_low : stripGridPoint lam n l ≤ s := by
      rw [← NNReal.coe_le_coe, coe_stripGridPoint, div_le_iff₀ hn_pos]
      exact Nat.floor_le hu_nonneg
    have hs_high : s < stripGridPoint lam n (l + 1) := by
      rw [← NNReal.coe_lt_coe, coe_stripGridPoint, lt_div_iff₀ hn_pos]
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one u
    have happrox := sheetApprox_of_mem_strip wtWn lam hn hl_lt (t := t) hs_low hs_high ω
    have hbdry_l : stripBoundaryApprox wtWn lam n l t ω =
        boundaryError W wtWn lam n l t ω + W (stripGridPoint lam n l, t) ω := by
      rw [boundaryError_apply, sheetApprox_stripGridPoint wtWn lam hn hl_lt.le]
      ring
    have hbdry_l1 : stripBoundaryApprox wtWn lam n (l + 1) t ω =
        boundaryError W wtWn lam n (l + 1) t ω + W (stripGridPoint lam n (l + 1), t) ω := by
      rw [boundaryError_apply, sheetApprox_stripGridPoint wtWn lam hn (Nat.succ_le_of_lt hl_lt)]
      ring
    have hdecomp : sheetApprox wtWn lam n (s, t) ω - W (s, t) ω =
        ((1 - θ) * boundaryError W wtWn lam n l t ω +
          θ * boundaryError W wtWn lam n (l + 1) t ω) +
        ((1 - θ) * (W (stripGridPoint lam n l, t) ω - W (s, t) ω) +
          θ * (W (stripGridPoint lam n (l + 1), t) ω - W (s, t) ω)) := by
      rw [happrox, hbdry_l, hbdry_l1]
      ring
    have hl_mem : l ∈ I := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hl_lt.le⟩
    have hl1_mem : l + 1 ∈ I := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.succ_le_of_lt hl_lt⟩
    have hΔl : |boundaryError W wtWn lam n l t ω| ≤ MΔ :=
      Finset.le_sup' (fun j ↦ |boundaryError W wtWn lam n j t ω|) hl_mem
    have hΔl1 : |boundaryError W wtWn lam n (l + 1) t ω| ≤ MΔ :=
      Finset.le_sup' (fun j ↦ |boundaryError W wtWn lam n j t ω|) hl1_mem
    have hterm1 : |(1 - θ) * boundaryError W wtWn lam n l t ω +
        θ * boundaryError W wtWn lam n (l + 1) t ω| ≤ MΔ := by
      calc |(1 - θ) * boundaryError W wtWn lam n l t ω +
            θ * boundaryError W wtWn lam n (l + 1) t ω|
          ≤ |(1 - θ) * boundaryError W wtWn lam n l t ω| +
            |θ * boundaryError W wtWn lam n (l + 1) t ω| := abs_add_le _ _
        _ = (1 - θ) * |boundaryError W wtWn lam n l t ω| +
            θ * |boundaryError W wtWn lam n (l + 1) t ω| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1θ_nonneg, abs_of_nonneg hθ_nonneg]
        _ ≤ (1 - θ) * MΔ + θ * MΔ :=
            add_le_add (mul_le_mul_of_nonneg_left hΔl h1θ_nonneg)
              (mul_le_mul_of_nonneg_left hΔl1 hθ_nonneg)
        _ = MΔ := by ring
    have hZ1 : |W (stripGridPoint lam n l, t) ω - W (s, t) ω| ≤ stripOscillation W lam n l ω := by
      rw [abs_sub_comm]
      exact le_stripOscillation_of_mem hcont lam n l ⟨hs_low, hs_high.le⟩ ht
    have hZ2 : |W (stripGridPoint lam n (l + 1), t) ω - W (s, t) ω| ≤
        2 * stripOscillation W lam n l ω := by
      have ha : |W (stripGridPoint lam n (l + 1), t) ω - W (stripGridPoint lam n l, t) ω| ≤
          stripOscillation W lam n l ω :=
        le_stripOscillation_of_mem hcont lam n l
          ⟨stripGridPoint_mono lam n (Nat.le_succ l), le_rfl⟩ ht
      have hb : |W (s, t) ω - W (stripGridPoint lam n l, t) ω| ≤ stripOscillation W lam n l ω :=
        le_stripOscillation_of_mem hcont lam n l ⟨hs_low, hs_high.le⟩ ht
      have htri : |W (stripGridPoint lam n (l + 1), t) ω - W (s, t) ω| ≤
          |W (stripGridPoint lam n (l + 1), t) ω - W (stripGridPoint lam n l, t) ω| +
            |W (s, t) ω - W (stripGridPoint lam n l, t) ω| := by
        have hsub : W (stripGridPoint lam n (l + 1), t) ω - W (s, t) ω =
            (W (stripGridPoint lam n (l + 1), t) ω - W (stripGridPoint lam n l, t) ω) -
              (W (s, t) ω - W (stripGridPoint lam n l, t) ω) := by ring
        rw [hsub]
        exact abs_sub _ _
      linarith
    have hZl_le : stripOscillation W lam n l ω ≤ MZ :=
      Finset.le_sup' (fun j ↦ stripOscillation W lam n j ω) hl_mem
    have hZl_nonneg : 0 ≤ stripOscillation W lam n l ω := stripOscillation_nonneg hcont lam n l
    have hterm2 : |(1 - θ) * (W (stripGridPoint lam n l, t) ω - W (s, t) ω) +
        θ * (W (stripGridPoint lam n (l + 1), t) ω - W (s, t) ω)| ≤ 2 * MZ := by
      calc |(1 - θ) * (W (stripGridPoint lam n l, t) ω - W (s, t) ω) +
            θ * (W (stripGridPoint lam n (l + 1), t) ω - W (s, t) ω)|
          ≤ |(1 - θ) * (W (stripGridPoint lam n l, t) ω - W (s, t) ω)| +
            |θ * (W (stripGridPoint lam n (l + 1), t) ω - W (s, t) ω)| := abs_add_le _ _
        _ = (1 - θ) * |W (stripGridPoint lam n l, t) ω - W (s, t) ω| +
            θ * |W (stripGridPoint lam n (l + 1), t) ω - W (s, t) ω| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1θ_nonneg, abs_of_nonneg hθ_nonneg]
        _ ≤ (1 - θ) * stripOscillation W lam n l ω +
            θ * (2 * stripOscillation W lam n l ω) :=
            add_le_add (mul_le_mul_of_nonneg_left hZ1 h1θ_nonneg)
              (mul_le_mul_of_nonneg_left hZ2 hθ_nonneg)
        _ = (1 + θ) * stripOscillation W lam n l ω := by ring
        _ ≤ 2 * stripOscillation W lam n l ω :=
            mul_le_mul_of_nonneg_right (by linarith) hZl_nonneg
        _ ≤ 2 * MZ := by linarith
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  · have hs_ge : stripGridPoint lam n L ≤ s := not_lt.mp hsL
    have hs_le : s ≤ stripGridPoint lam n (L + 1) := by
      rw [← NNReal.coe_le_coe, coe_stripGridPoint, le_div_iff₀ hn_pos]
      have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs.2
      have hlt : (n : ℝ) ^ lam < (L : ℝ) + 1 := lt_stripCount_cast_add_one lam n
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      calc (s : ℝ) * (n : ℝ) ^ lam ≤ 1 * (n : ℝ) ^ lam :=
            mul_le_mul_of_nonneg_right hs1 hn_pos.le
        _ = (n : ℝ) ^ lam := one_mul _
        _ ≤ (L : ℝ) + 1 := hlt.le
    have happrox := sheetApprox_of_stripGridPoint_le wtWn lam hn (t := t) hs_ge ω
    have hbdry_L : stripBoundaryApprox wtWn lam n L t ω =
        boundaryError W wtWn lam n L t ω + W (stripGridPoint lam n L, t) ω := by
      rw [boundaryError_apply, sheetApprox_stripGridPoint wtWn lam hn le_rfl]
      ring
    have hdecomp : sheetApprox wtWn lam n (s, t) ω - W (s, t) ω =
        boundaryError W wtWn lam n L t ω + (W (stripGridPoint lam n L, t) ω - W (s, t) ω) := by
      rw [happrox, hbdry_L]
      ring
    have hL_mem : L ∈ I := Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩
    have hΔL : |boundaryError W wtWn lam n L t ω| ≤ MΔ :=
      Finset.le_sup' (fun j ↦ |boundaryError W wtWn lam n j t ω|) hL_mem
    have hZL : |W (stripGridPoint lam n L, t) ω - W (s, t) ω| ≤ stripOscillation W lam n L ω := by
      rw [abs_sub_comm]
      exact le_stripOscillation_of_mem hcont lam n L ⟨hs_ge, hs_le⟩ ht
    have hZL_le : stripOscillation W lam n L ω ≤ MZ :=
      Finset.le_sup' (fun j ↦ stripOscillation W lam n j ω) hL_mem
    have hZL_nonneg : 0 ≤ stripOscillation W lam n L ω := stripOscillation_nonneg hcont lam n L
    rw [hdecomp]
    calc |boundaryError W wtWn lam n L t ω + (W (stripGridPoint lam n L, t) ω - W (s, t) ω)|
        ≤ |boundaryError W wtWn lam n L t ω| + |W (stripGridPoint lam n L, t) ω - W (s, t) ω| :=
          abs_add_le _ _
      _ ≤ MΔ + stripOscillation W lam n L ω := add_le_add hΔL hZL
      _ ≤ MΔ + 2 * MZ := by linarith

/-- Unit-square supremum form of **Lemma 4.1 (`\label{lem:det-reduction}`)**:
`sup_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| ≤ max_{0 ≤ l ≤ L} sup_{t ∈ [0, 1]} |\Delta_n(l, t)| +
2 max_{0 ≤ l ≤ L} Z_l`. -/
theorem IsBrownianSheet.unitSquareSupAbs_sheetApprox_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    {n : ℕ} (hn : 0 < n) (ω : Ω) :
    unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω ≤
      (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
        (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω) +
      2 * (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
        (fun l ↦ stripOscillation W lam n l ω) := by
  have hcont_diff : Continuous (fun p ↦ sheetApprox wtWn lam n p ω - W p ω) :=
    (h.continuous_sheetApprox hn ω).sub (hW.continuous ω)
  rw [unitSquareSupAbs_le_iff hcont_diff]
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  have hpt := abs_sheetApprox_sub_le (W := W) (wtWn := wtWn) (lam := lam) hn (hW.continuous ω) hs ht
  have hsup_le : (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
      (fun l ↦ |boundaryError W wtWn lam n l t ω|) ≤
      (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
        (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω) := by
    refine Finset.sup'_le _ _ fun l hl ↦ ?_
    have hlL : l ≤ stripCount lam n := (Finset.mem_Icc.mp hl).2
    exact (le_unitIntervalSupAbs_of_mem_Icc (hW.continuous_boundaryError h hn hlL ω) ht).trans
      (Finset.le_sup' (fun j ↦ unitIntervalSupAbs (boundaryError W wtWn lam n j) ω) hl)
  linarith

/-! ### 3. Section 4.2: Study of Equation (3) (`\label{eq:bound-Z}`) -/

section BoundZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Explicit Borell–TIS union bound of Section 4.2 (line 333): for `λ > 0`, `q > 0`, `n ≥ 2`,
with `m = 𝔼[sup_{[0, 1]^2} |W|]` and `x = √(2 (q + λ + 1) log n)`,
`P(max_{0 ≤ l ≤ L} Z_l > n^{-λ / 2} (m + x)) ≤ 4 n^{-q - 1}`. -/
theorem IsBrownianSheet.prob_max_stripOscillation_gt_le_four {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q)
    {n : ℕ} (hn : 2 ≤ n) :
    P.real {ω | (n : ℝ) ^ (-(lam / 2)) *
        ((∫ ω', unitSquareSupAbs W ω' ∂P) +
          Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ))) <
        (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
          (fun l ↦ stripOscillation W lam n l ω)} ≤
      4 * (n : ℝ) ^ (-q - 1) := by
  have := hW.isProbabilityMeasure
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  set m := ∫ ω', unitSquareSupAbs W ω' ∂P
  set x := Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hcoeff_pos : 0 < (n : ℝ) ^ (-(lam / 2)) := Real.rpow_pos_of_pos hn_pos _
  set L := stripCount lam n
  set I := Finset.Icc 0 L
  have hI : I.Nonempty := nonempty_Icc_zero_stripCount lam n
  set c : ℝ≥0 := Real.toNNReal ((n : ℝ) ^ (-lam))
  have hc_ne : c ≠ 0 := by
    intro h0
    have hcoe : (c : ℝ) = 0 := by rw [h0]; rfl
    rw [Real.coe_toNNReal _ (by positivity)] at hcoe
    exact (Real.rpow_pos_of_pos hn_pos (-lam)).ne' hcoe
  have hsub : {ω | (n : ℝ) ^ (-(lam / 2)) * (m + x) <
      I.sup' hI (fun l ↦ stripOscillation W lam n l ω)} ⊆
      ⋃ l ∈ I, {ω | m + x <
        unitSquareSupAbs
          (Papers.arxiv_2610_23347.horizIncrementSheet W (stripGridPoint lam n l) c) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨l, hl, hlt⟩ := (Finset.lt_sup'_iff hI).mp hω
    rw [stripOscillation_eq_mul_unitSquareSupAbs lam hn_pos_nat l ω] at hlt
    exact Set.mem_biUnion hl ((mul_lt_mul_iff_right₀ hcoeff_pos).mp hlt)
  have hstrip_tail : ∀ l ∈ I,
      P.real {ω | m + x <
        unitSquareSupAbs
          (Papers.arxiv_2610_23347.horizIncrementSheet W (stripGridPoint lam n l) c) ω} ≤
        2 * (n : ℝ) ^ (-(q + lam + 1)) := by
    intro l _
    have hBl : IsBrownianSheet
        (Papers.arxiv_2610_23347.horizIncrementSheet W (stripGridPoint lam n l) c) P :=
      hW.horizIncrementSheet (stripGridPoint lam n l) hc_ne
    have hm_eq : ∫ ω', unitSquareSupAbs
        (Papers.arxiv_2610_23347.horizIncrementSheet W (stripGridPoint lam n l) c) ω' ∂P = m :=
      hBl.integral_unitSquareSupAbs_eq hW
    have htail := hBl.measureReal_unitSquareSupAbs_gt_le hx_pos
    rw [hm_eq] at htail
    have hexp : Real.exp (-x ^ 2 / 2) = (n : ℝ) ^ (-(q + lam + 1)) := by
      have hx2 : x ^ 2 = 2 * (q + lam + 1) * Real.log (n : ℝ) :=
        Real.sq_sqrt (by positivity)
      rw [hx2]
      have hdiv : -(2 * (q + lam + 1) * Real.log (n : ℝ)) / 2 =
          -(q + lam + 1) * Real.log (n : ℝ) := by ring
      rw [hdiv, Real.rpow_def_of_pos hn_pos, mul_comm]
    rwa [hexp] at htail
  have hcard : (I.card : ℝ) ≤ 2 * (n : ℝ) ^ lam := by
    have hcard_eq : I.card = L + 1 := by
      rw [Nat.card_Icc, tsub_zero]
    rw [hcard_eq, Nat.cast_add, Nat.cast_one]
    have hL_le : (L : ℝ) ≤ (n : ℝ) ^ lam := stripCount_cast_le lam n
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ lam := Real.one_le_rpow hn1.le hlam.le
    linarith
  have hunion : P.real (⋃ l ∈ I, {ω | m + x <
      unitSquareSupAbs
        (Papers.arxiv_2610_23347.horizIncrementSheet W (stripGridPoint lam n l) c) ω}) ≤
      ∑ l ∈ I, P.real {ω | m + x <
        unitSquareSupAbs
          (Papers.arxiv_2610_23347.horizIncrementSheet W (stripGridPoint lam n l) c) ω} :=
    measureReal_biUnion_finset_le I _
  calc P.real {ω | (n : ℝ) ^ (-(lam / 2)) * (m + x) <
        I.sup' hI (fun l ↦ stripOscillation W lam n l ω)}
      ≤ P.real (⋃ l ∈ I, {ω | m + x <
          unitSquareSupAbs
            (Papers.arxiv_2610_23347.horizIncrementSheet W (stripGridPoint lam n l) c) ω}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ l ∈ I, P.real {ω | m + x <
          unitSquareSupAbs
            (Papers.arxiv_2610_23347.horizIncrementSheet W (stripGridPoint lam n l) c) ω} :=
        hunion
    _ ≤ ∑ _ ∈ I, (2 * (n : ℝ) ^ (-(q + lam + 1))) := Finset.sum_le_sum hstrip_tail
    _ = (I.card : ℝ) * (2 * (n : ℝ) ^ (-(q + lam + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ) ^ lam) * (2 * (n : ℝ) ^ (-(q + lam + 1))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * ((n : ℝ) ^ lam * (n : ℝ) ^ (-(q + lam + 1))) := by ring
    _ = 4 * (n : ℝ) ^ (-q - 1) := by
        rw [← Real.rpow_add hn_pos]
        congr 2
        ring

/-- **Equation (3)** (`\label{eq:bound-Z}`, Section 4.1–4.2, lines 311–336):
for every `λ > 0` and `q > 0`, there exist `C > 0` and `n₀` such that for all `n ≥ n₀`,
`P(max_{0 ≤ l ≤ L} Z_l > C n^{-λ / 2} √(log n)) ≤ n^{-q}`. -/
theorem IsBrownianSheet.prob_max_stripOscillation_gt_le {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n ≥ n₀,
      P.real {ω | C * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) <
          (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
            (fun l ↦ stripOscillation W lam n l ω)} ≤
        (n : ℝ) ^ (-q) := by
  have := hW.isProbabilityMeasure
  set m := ∫ ω', unitSquareSupAbs W ω' ∂P
  have hm_nonneg : 0 ≤ m := hW.integral_unitSquareSupAbs_nonneg
  let C : ℝ := m + Real.sqrt (2 * (q + lam + 1)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.sqrt (2 * (q + lam + 1)) := Real.sqrt_nonneg _
    linarith
  refine ⟨C, 4, hC_pos, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_log_natCast hn3
  have hsqrt_log_ge : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hlog_ge
  have hbound_le : (n : ℝ) ^ (-(lam / 2)) *
      (m + Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ))) ≤
      C * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) := by
    have hmul : m + Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ)) ≤
        C * Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.sqrt_mul (by positivity)]
      have h1 : m ≤ m * Real.sqrt (Real.log (n : ℝ)) :=
        le_mul_of_one_le_right hm_nonneg hsqrt_log_ge
      have h2 : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
      dsimp only [C]
      nlinarith
    have hpow_nonneg : 0 ≤ (n : ℝ) ^ (-(lam / 2)) := by positivity
    calc (n : ℝ) ^ (-(lam / 2)) *
          (m + Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ)))
        ≤ (n : ℝ) ^ (-(lam / 2)) * (C * Real.sqrt (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul hpow_nonneg
      _ = C * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) := by ring
  have hsub : {ω | C * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) <
      (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
        (fun l ↦ stripOscillation W lam n l ω)} ⊆
      {ω | (n : ℝ) ^ (-(lam / 2)) *
        (m + Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ))) <
        (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
          (fun l ↦ stripOscillation W lam n l ω)} :=
    fun _ hω ↦ hbound_le.trans_lt hω
  have hfour := hW.prob_max_stripOscillation_gt_le_four hlam hq hn2
  have h4le : 4 * (n : ℝ) ^ (-q - 1) ≤ (n : ℝ) ^ (-q) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsplit : (n : ℝ) ^ (-q - 1) = (n : ℝ) ^ (-q) * (n : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one]
    rw [hsplit]
    have hdiv : 4 * (n : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hn_pos, one_mul]
      exact hn4
    calc 4 * ((n : ℝ) ^ (-q) * (n : ℝ)⁻¹)
        = (n : ℝ) ^ (-q) * (4 * (n : ℝ)⁻¹) := by ring
      _ ≤ (n : ℝ) ^ (-q) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (n : ℝ) ^ (-q) := mul_one _
  exact (measureReal_mono hsub).trans (hfour.trans h4le)

end BoundZ

end Papers.arxiv_2610_23347
