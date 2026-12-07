module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyin Ma, Xinxin Zhang, "Optimal Savings
   under Transition Uncertainty and Learning Dynamics", arXiv:2603.08663 (v1),
   https://arxiv.org/abs/2603.08663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08663.SpectralStability
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Time Iteration Contraction, Conjugacy, and Existence of Optimal Policies

Completeness of `(𝒞, ρ)`, `(ℋ, d)`, `(ℋ_ext, d)`, well-definedness & self-mapping of `T`, `T̃`,
order preservation, discounting, contraction, and Theorem 2.1(1),(3) (`arXiv:2603.08663v1`).

## Main declarations

* `clamp_eq_*`, `clampReal_eq_*`: Lemma B.1 clamping identities.
* `instCompleteSpaceExtConjugateFn`, `instCompleteSpaceConjugateFn`, `fromConjugate`,
  `toConjugateEquiv`, `instCompleteSpaceCandidatePolicy`: Lemma A.2 completeness & `H : 𝒞 ≃ᵢ ℋ`.
* `timeIterRaw_spec`, `timeIterRaw_unique`, `timeIter` (and `*_of_expected` / `*OfExpected`
  under `ExpectedMonotoneAssump`): Lemmas A.3–A.4 `T : 𝒞 → 𝒞`.
* `extConjIter`, `conjIter*`, `fromConjugate_conjIter`: Lemma A.5 `T̃ : ℋ_ext → ℋ`, `T̃ H = H T`.
* `extConjIter_monotone`, `conjIter_monotone`, `extConjIterStep_addConst_le`: Lemmas A.6–A.7.
* `optimalPolicy*`, `unique_timeIter_fixedPoint`, `tendsto_timeIter_iterate`: Theorem 2.1(1),(3).

## Source correspondence

`arXiv:2603.08663v1` (`ifp_bayes.tex`): Lemma B.1 (`clamp_eq_*`), Lemma A.2
(`instCompleteSpace*`), Lemma A.3 (`timeIterRaw_*`), Lemma A.4 (`timeIter*`), Lemma A.5
(`conjIter*`, `*conjIter_toConjugate`, `fromConjugate_conjIter`), Lemma A.6
(`*conjIter_monotone`), Lemma A.7 (`extConjIterStep_addConst_le`), Theorem 2.1(1),(3)
(`optimalPolicy*`, `unique_timeIter_fixedPoint`, `tendsto_*timeIter_iterate`).

## Formalization Notes

1. For Lemma A.7 when `u'(0) < ∞`, `h + γ ∈ ℋ_ext` (`ExtConjugateFn`), so
   `extConjIter : ℋ_ext → ℋ ⊆ ℋ_ext` handles both `u'(0) < ∞` and `u'(0) = ∞`.
2. For Lemma A.4 Step 1, continuity of `g_c` and `T c` is proved directly via dominated
   convergence (bounding `P_θ(z, z') = 0` terms) and strict antitonicity, without Berge's theorem.
3. All contraction, conjugacy, and existence theorems hold under the weaker
   `ExpectedMonotoneAssump` (`*_of_expected` / `*OfExpected`), with `FiniteExpectationAssump`
   versions delegating via `hfin.toExpectedMonotoneAssump`.
-/

public section

namespace Papers.arxiv_2603_08663

open Convexity Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal SavingsModel

/-! ## 1. Clamping Identities (Lemma B.1) -/

private lemma clamp_min_gen {α : Type*} [LinearOrder α] {a b₁ b₂ b₃ : α}
    (ha : a = min (max b₁ b₂) b₃) (h : b₂ < a) : a = min b₁ b₃ := by
  rw [ha, max_eq_left (lt_of_not_ge fun h12 ↦
    h.not_ge ((ha ▸ min_le_left _ _).trans_eq (max_eq_right h12))).le]

private lemma clamp_max_gen {α : Type*} [LinearOrder α] {a b₁ b₂ b₃ : α}
    (ha : a = min (max b₁ b₂) b₃) (h : a < b₃) : a = max b₁ b₂ := by
  rw [ha, min_eq_left (lt_of_not_ge fun h3 ↦ h.ne (ha ▸ min_eq_right h3)).le]

private lemma clamp_mid_gen {α : Type*} [LinearOrder α] {a b₁ b₂ b₃ : α}
    (ha : a = min (max b₁ b₂) b₃) (h₂ : b₂ < a) (h₃ : a < b₃) : a = b₁ :=
  have h1 := clamp_min_gen ha h₂
  h1.trans (min_eq_left (lt_of_not_ge fun h31 ↦ h₃.ne (h1 ▸ min_eq_right h31)).le)

theorem clamp_eq_min_of_lt {a b₁ b₂ b₃ : ℝ≥0∞} (ha : a = min (max b₁ b₂) b₃) (h : b₂ < a) :
    a = min b₁ b₃ := clamp_min_gen ha h
theorem clamp_eq_max_of_lt {a b₁ b₂ b₃ : ℝ≥0∞} (ha : a = min (max b₁ b₂) b₃) (h : a < b₃) :
    a = max b₁ b₂ := clamp_max_gen ha h
theorem clamp_eq_of_lt_of_lt {a b₁ b₂ b₃ : ℝ≥0∞} (ha : a = min (max b₁ b₂) b₃) (h₂ : b₂ < a)
    (h₃ : a < b₃) : a = b₁ := clamp_mid_gen ha h₂ h₃
theorem clampReal_eq_min_of_lt {a b₁ b₂ b₃ : ℝ} (ha : a = min (max b₁ b₂) b₃) (h : b₂ < a) :
    a = min b₁ b₃ := clamp_min_gen ha h
theorem clampReal_eq_max_of_lt {a b₁ b₂ b₃ : ℝ} (ha : a = min (max b₁ b₂) b₃) (h : a < b₃) :
    a = max b₁ b₂ := clamp_max_gen ha h
theorem clampReal_eq_of_lt_of_lt {a b₁ b₂ b₃ : ℝ} (ha : a = min (max b₁ b₂) b₃) (h₂ : b₂ < a)
    (h₃ : a < b₃) : a = b₁ := clamp_mid_gen ha h₂ h₃

namespace SavingsModel

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]

/-! ## 2. Completeness of `(ℋ_ext, d)`, `(ℋ, d)`, and `(𝒞, ρ)` (Lemma A.2) -/

section CompletenessAndConjugacy

variable (M : SavingsModel Z N E)

lemma marginal_lt_top_of_mem_wealthDomain {w : ℝ} (hw : w ∈ M.wealthDomain) :
    M.u.marginal w < ⊤ := by
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  · exact M.u.marginal_lt_top_of_pos (M.pos_of_mem_wealthDomain_of_eq_top hw htop)
  · exact ((M.u.marginal_antitone (M.nonneg_of_mem_wealthDomain hw)).trans_eq
      M.u.marginal_zero).trans_lt hlt

/-- Identity consumption policy `c(w, z, θ) = w`, witnessing nonemptiness of `M.CandidatePolicy`. -/
@[expose] noncomputable def idPolicy : M.CandidatePolicy where
  toFun s := s.1.1
  continuous_toFun := continuous_subtype_val.comp continuous_fst
  monotone_wealth _ _ _ _ hw := hw
  nonneg s := M.nonneg_of_mem_wealthDomain s.1.2
  le_wealth _ := le_rfl
  bddAbove_marginal_diff := ⟨0, fun s ↦ ⟨by simp, M.marginal_lt_top_of_mem_wealthDomain s.1.2⟩⟩

@[simp] lemma idPolicy_apply (s : M.StateSpace) : M.idPolicy s = s.1.1 := rfl

scoped instance instNonemptyCandidatePolicy : Nonempty M.CandidatePolicy := ⟨M.idPolicy⟩
scoped instance instNonemptyConjugateFn : Nonempty M.ConjugateFn := ⟨M.toConjugate M.idPolicy⟩
scoped instance instNonemptyExtConjugateFn : Nonempty M.ExtConjugateFn :=
  ⟨(M.toConjugate M.idPolicy).toExtConjugateFn⟩

/-- **Completeness of `(ℋ_ext, d)`**: the extended conjugate space `M.ExtConjugateFn` is complete.
-/
instance instCompleteSpaceExtConjugateFn : CompleteSpace M.ExtConjugateFn := by
  refine Metric.complete_of_cauchySeq_tendsto fun h hc ↦ ?_
  let hLim : M.StateSpace → ℝ := fun s ↦ limUnder atTop (fun n ↦ h n s)
  have htend_pt : ∀ s, Tendsto (fun n ↦ h n s) atTop (𝓝 (hLim s)) := fun s ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc ε hε
      ⟨K, fun m hm n hn ↦ (M.abs_extConj_sub_le_extConjDist _ _ s).trans_lt (hK m hm n hn)⟩))
  have hunif : ∀ {ε : ℝ}, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, ∀ s, |h n s - hLim s| ≤ ε := fun hε ↦
    let ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc _ hε
    ⟨K, fun n hn s ↦ le_of_tendsto
      ((continuous_const.sub continuous_id).abs.tendsto _ |>.comp (htend_pt s))
      (eventually_atTop.mpr ⟨K, fun m hm ↦
        (M.abs_extConj_sub_le_extConjDist (h n) (h m) s).trans (hK n hn m hm).le⟩)⟩
  have htu : TendstoUniformly (fun n s ↦ h n s) hLim atTop := Metric.tendstoUniformly_iff.mpr
    fun ε hε ↦ let ⟨K, hK⟩ := hunif (half_pos hε)
    eventually_atTop.mpr ⟨K, fun n hn s ↦ by
      rw [Real.dist_eq, abs_sub_comm]; exact (hK n hn s).trans_lt (half_lt_self hε)⟩
  refine ⟨⟨hLim, htu.continuous (Eventually.of_forall fun n ↦ (h n).continuous_toFun).frequently,
    fun z θ _ _ hw ↦ le_of_tendsto_of_tendsto (htend_pt _) (htend_pt _)
      (Eventually.of_forall fun n ↦ (h n).antitone_wealth z θ hw),
    fun s ↦ ge_of_tendsto (htend_pt s) (Eventually.of_forall fun n ↦ (h n).wealth_marginal_le s),
    let ⟨K, hK⟩ := hunif zero_lt_one; let ⟨BK, hBK⟩ := (h K).bddAbove_diff
    ⟨BK + 1, fun s ↦ by
      linarith [hBK s, (le_abs_self _).trans (abs_sub_comm (hLim s) (h K s) ▸ hK K le_rfl s)]⟩⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨K, hK⟩ := hunif (half_pos hε)
      ⟨K, fun n hn ↦ (ciSup_le fun s ↦ hK n hn s).trans_lt (half_lt_self hε)⟩⟩

/-- **Completeness of `(ℋ, d)`**: `M.ConjugateFn` is a closed subspace of `M.ExtConjugateFn`. -/
instance instCompleteSpaceConjugateFn : CompleteSpace M.ConjugateFn := by
  refine Metric.complete_of_cauchySeq_tendsto fun h hc ↦ ?_
  obtain ⟨hLim, htend⟩ := cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hc ε hε :
      CauchySeq (fun n ↦ (h n).toExtConjugateFn))
  have hdist : Tendsto (fun n ↦ dist (h n).toExtConjugateFn hLim) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp htend
  refine ⟨⟨hLim, fun s ↦ le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ M.abs_extConj_sub_le_extConjDist (h n).toExtConjugateFn hLim s) hdist)))
    (Eventually.of_forall fun n ↦ (h n).le_marginalAtZero s)⟩,
    tendsto_iff_dist_tendsto_zero.mpr hdist⟩

private lemma marginalInf_lt_of_mem_wealthDomain {w : M.wealthDomain} :
    M.u.marginalInf < M.u.marginal w.1 := by
  rcases eq_or_lt_of_le (M.nonneg_of_mem_wealthDomain w.2) with h0 | hpos
  · rw [← h0, M.u.marginal_zero]
    exact (M.u.marginalInf_lt_marginal zero_lt_one).trans_le
      ((M.u.marginal_antitone zero_le_one).trans_eq M.u.marginal_zero)
  · exact M.u.marginalInf_lt_marginal hpos

section ConjugateAux
variable {M}

lemma ConjugateFn.marginal_le_ofReal (h : M.ConjugateFn) (s : M.StateSpace) :
    M.u.marginal s.1.1 ≤ ENNReal.ofReal (h s) :=
  (ENNReal.ofReal_toReal (marginal_lt_top_of_mem_wealthDomain M s.1.2).ne).symm ▸
    ENNReal.ofReal_le_ofReal (h.wealth_marginal_le s)

lemma ConjugateFn.marginalInf_lt_ofReal (h : M.ConjugateFn) (s : M.StateSpace) :
    M.u.marginalInf < ENNReal.ofReal (h s) :=
  lt_of_lt_of_le (M.marginalInf_lt_of_mem_wealthDomain (w := s.1)) (h.marginal_le_ofReal s)

lemma ConjugateFn.pos (h : M.ConjugateFn) (s : M.StateSpace) : 0 < h s :=
  (ENNReal.toReal_pos (M.u.marginal_pos s.1.1).ne'
    (marginal_lt_top_of_mem_wealthDomain M s.1.2).ne).trans_le (h.wealth_marginal_le s)

lemma ConjugateFn.marginalInf_toReal_lt (h : M.ConjugateFn) (s : M.StateSpace) :
    M.u.marginalInf.toReal < h s := by
  have hlt := (ENNReal.toReal_lt_toReal (lt_of_lt_of_le M.u.marginalInf_lt_one le_top).ne
    ENNReal.ofReal_ne_top).2 (h.marginalInf_lt_ofReal s)
  rwa [ENNReal.toReal_ofReal (h.pos s).le] at hlt

end ConjugateAux

/-- Inverse conjugacy map `H⁻¹ : ℋ → 𝒞` sending `h` to `s ↦ (u'_+)⁻¹(h(s))`. -/
@[expose] noncomputable def fromConjugate (h : M.ConjugateFn) : M.CandidatePolicy where
  toFun s := M.u.invMarginal (ENNReal.ofReal (h s))
  continuous_toFun :=
    M.u.continuousOn_invMarginal_ofReal.comp_continuous h.continuous_toFun h.marginalInf_toReal_lt
  monotone_wealth z θ _ _ hw :=
    M.u.invMarginal_antitone_on_Ioi (h.marginalInf_lt_ofReal (_, z, θ))
      (h.marginalInf_lt_ofReal (_, z, θ)) (ENNReal.ofReal_le_ofReal (h.antitone_wealth z θ hw))
  nonneg _ := M.u.invMarginal_nonneg _
  le_wealth s := by
    rcases eq_or_lt_of_le (M.nonneg_of_mem_wealthDomain s.1.2) with h0 | hpos
    · have hz : M.u.marginalAtZero ≤ ENNReal.ofReal (h s) := by
        simpa [← h0, M.u.marginal_zero] using h.marginal_le_ofReal s
      rw [le_antisymm (h.le_marginalAtZero s) hz, M.u.invMarginal_marginalAtZero, ← h0]
    · have hle := M.u.invMarginal_antitone_on_Ioi (M.u.marginalInf_lt_marginal hpos)
        (h.marginalInf_lt_ofReal s) (h.marginal_le_ofReal s)
      rwa [M.u.invMarginal_marginal_of_pos hpos] at hle
  bddAbove_marginal_diff := let ⟨B, hB⟩ := h.bddAbove_diff; ⟨B, fun s ↦ by
    rw [M.u.marginal_invMarginal_of_le (h.marginalInf_lt_ofReal s) (h.le_marginalAtZero s),
      ENNReal.toReal_ofReal (h.pos s).le]
    exact ⟨hB s, ENNReal.ofReal_lt_top⟩⟩

@[simp] lemma fromConjugate_apply (h : M.ConjugateFn) (s : M.StateSpace) :
    M.fromConjugate h s = M.u.invMarginal (ENNReal.ofReal (h s)) := rfl

@[simp] theorem toConjugate_fromConjugate (h : M.ConjugateFn) :
    M.toConjugate (M.fromConjugate h) = h := by
  ext s; simp only [toConjugate_apply, CandidatePolicy.marginalReal_def, fromConjugate_apply]
  rw [M.u.marginal_invMarginal_of_le (h.marginalInf_lt_ofReal s) (h.le_marginalAtZero s),
    ENNReal.toReal_ofReal (h.pos s).le]

@[simp] theorem fromConjugate_toConjugate (c : M.CandidatePolicy) :
    M.fromConjugate (M.toConjugate c) = c := by
  ext s; simp only [fromConjugate_apply, toConjugate_apply, CandidatePolicy.marginalReal_def]
  rw [ENNReal.ofReal_toReal (c.bddAbove_marginal_diff.choose_spec s).2.ne]
  rcases eq_or_lt_of_le (c.nonneg s) with h0 | hpos
  · rw [← h0, M.u.invMarginal_marginal_of_nonpos le_rfl]
  · exact M.u.invMarginal_marginal_of_pos hpos

theorem dist_fromConjugate (h₁ h₂ : M.ConjugateFn) :
    dist (M.fromConjugate h₁) (M.fromConjugate h₂) = dist h₁ h₂ := by
  rw [← M.dist_toConjugate, toConjugate_fromConjugate, toConjugate_fromConjugate]

/-- Isometric bijection `H : 𝒞 ≃ᵢ ℋ` between candidate policies and conjugate functions. -/
@[expose] noncomputable def toConjugateEquiv : M.CandidatePolicy ≃ᵢ M.ConjugateFn where
  toFun := M.toConjugate
  invFun := M.fromConjugate
  left_inv := M.fromConjugate_toConjugate
  right_inv := M.toConjugate_fromConjugate
  isometry_toFun := Isometry.of_dist_eq M.dist_toConjugate

/-- **Completeness of `(𝒞, ρ)`** (Lemma A.2). -/
instance instCompleteSpaceCandidatePolicy : CompleteSpace M.CandidatePolicy :=
  M.toConjugateEquiv.completeSpace

theorem continuous_fromConjugate_eval (s : M.StateSpace) :
    Continuous (fun h : M.ConjugateFn ↦ M.fromConjugate h s) :=
  M.u.continuousOn_invMarginal_ofReal.comp_continuous (continuous_iff_continuousAt.mpr fun h₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {h} hh ↦
      (M.abs_extConj_sub_le_extConjDist h.toExtConjugateFn h₀.toExtConjugateFn s).trans_lt hh⟩)
    fun h ↦ h.marginalInf_toReal_lt s

/-- Convergence in `(𝒞, ρ)` implies pointwise convergence on `M.StateSpace`. -/
theorem tendsto_apply_of_tendsto_candidatePolicy {cSeq : ℕ → M.CandidatePolicy}
    {c : M.CandidatePolicy} (hc : Tendsto cSeq atTop (𝓝 c)) (s : M.StateSpace) :
    Tendsto (fun k ↦ cSeq k s) atTop (𝓝 (c s)) := by
  have hconj : Tendsto (fun k ↦ M.toConjugate (cSeq k)) atTop (𝓝 (M.toConjugate c)) :=
    (M.toConjugateEquiv.continuous.tendsto c).comp hc
  simpa only [Function.comp_def, fromConjugate_toConjugate] using
    ((M.continuous_fromConjugate_eval s).tendsto (M.toConjugate c)).comp hconj

end CompletenessAndConjugacy

/-! ## 3. Well-Definedness of `T` (Lemma A.3) -/

section WellDefinedness

variable (M : SavingsModel Z N E)

private lemma continuous_marginal : Continuous M.u.marginal :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (continuousAt_const (y := M.u.marginalAtZero)).congr
        (Eventually.mono (Iio_mem_nhds hx) fun _ hy ↦ (M.u.marginal_of_nonpos hy.le).symm)
    · have h1 : ContinuousWithinAt M.u.marginal (Set.Iic 0) 0 := by
        rw [ContinuousWithinAt, M.u.marginal_zero]
        exact tendsto_const_nhds.congr'
          (Eventually.mono self_mem_nhdsWithin fun _ hy ↦ (M.u.marginal_of_nonpos hy).symm)
      have hu := h1.union (show ContinuousWithinAt M.u.marginal (Set.Ioi 0) 0 by
        rw [ContinuousWithinAt, M.u.marginal_zero]; exact M.u.tendsto_marginal_nhdsWithin_zero)
      rwa [show Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ from Set.ext fun _ ↦ by simp,
        continuousWithinAt_univ] at hu
    · exact M.u.continuousOn_marginal_pos.continuousAt (Ioi_mem_nhds hx)

private lemma continuousOn_marginalReal_wealthDomain :
    Continuous (fun w : M.wealthDomain ↦ (M.u.marginal w.1).toReal) :=
  ENNReal.continuousOn_toReal.comp_continuous (M.continuous_marginal.comp continuous_subtype_val)
    fun w ↦ (M.marginal_lt_top_of_mem_wealthDomain w.2).ne

lemma evalExtConjugate_toConjugate (c : M.CandidatePolicy) (y : ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.evalExtConjugate (M.toConjugate c).toExtConjugateFn y z θ =
      M.evalMarginalPolicy c y z θ := by
  by_cases hy : y ∈ M.wealthDomain
  · rw [M.evalExtConjugate_of_mem _ hy, M.evalMarginalPolicy_of_mem _ hy, M.toConjugate_apply,
      CandidatePolicy.marginalReal_def,
      ENNReal.ofReal_toReal (c.bddAbove_marginal_diff.choose_spec _).2.ne]
  · rw [M.evalExtConjugate_of_notMem _ hy, M.evalMarginalPolicy_of_notMem _ hy]

lemma evalExtConjugate_antitoneOn (h : M.ExtConjugateFn) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    AntitoneOn (fun y ↦ M.evalExtConjugate h y z θ) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy; dsimp only
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  · by_cases hy₁_mem : y₁ ∈ M.wealthDomain
    · have hy₂_mem := M.mem_wealthDomain_of_pos
        (lt_of_lt_of_le (M.pos_of_mem_wealthDomain_of_eq_top hy₁_mem htop) hy)
      rw [M.evalExtConjugate_of_mem h hy₁_mem, M.evalExtConjugate_of_mem h hy₂_mem]
      exact ENNReal.ofReal_le_ofReal (h.antitone_wealth z θ (Subtype.coe_le_coe.mp hy))
    · rw [M.evalExtConjugate_of_notMem h hy₁_mem, htop]; exact le_top
  · rw [M.evalExtConjugate_of_mem h (M.mem_wealthDomain_of_nonneg_of_lt_top hy₁ hlt),
      M.evalExtConjugate_of_mem h (M.mem_wealthDomain_of_nonneg_of_lt_top hy₂ hlt)]
    exact ENNReal.ofReal_le_ofReal (h.antitone_wealth z θ (Subtype.coe_le_coe.mp hy))

private lemma measurable_evalExtConjugate (h : M.ExtConjugateFn) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) {g : E → ℝ} (hg : Measurable g) (hg0 : ∀ ε, 0 ≤ g ε) :
    Measurable (fun ε ↦ M.evalExtConjugate h (g ε) z θ) := by
  have hanti : Antitone (fun y : ℝ ↦ M.evalExtConjugate h (max y 0) z θ) := fun _ _ hxy ↦
    M.evalExtConjugate_antitoneOn h z θ (le_max_right _ _) (le_max_right _ _)
      (max_le_max hxy le_rfl)
  exact (funext fun ε ↦ by simp [max_eq_left (hg0 ε)] :
    (fun ε ↦ M.evalExtConjugate h (g ε) z θ) =
      fun ε ↦ M.evalExtConjugate h (max (g ε) 0) z θ) ▸ hanti.measurable.comp hg

lemma evalExtConjugate_le_bound (h : M.ExtConjugateFn) {B : ℝ}
    (hB : ∀ s : M.StateSpace, h s - (M.u.marginal s.1.1).toReal ≤ B)
    {y : ℝ} (hy0 : 0 ≤ y) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.evalExtConjugate h y z θ ≤ M.u.marginal y + ENNReal.ofReal (max B 0) := by
  by_cases hy : y ∈ M.wealthDomain
  · rw [M.evalExtConjugate_of_mem h hy,
      ← ENNReal.ofReal_toReal (M.marginal_lt_top_of_mem_wealthDomain hy).ne,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (le_max_right B 0)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hB (⟨y, hy⟩, z, θ), le_max_left B 0])
  · have hy0' : y = 0 :=
      le_antisymm (by by_contra! hp; exact hy (M.mem_wealthDomain_of_pos hp)) hy0
    rw [M.evalExtConjugate_of_notMem h hy, hy0', M.u.marginal_zero]; exact le_self_add

/-- Unified expected next-period marginal utility functional for `h : M.ExtConjugateFn`. -/
@[expose] noncomputable def expectedExtConj (h : M.ExtConjugateFn) (ξ : ℝ)
    (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) : ℝ≥0∞ :=
  ∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
    ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
      M.evalExtConjugate h (M.R z' ε' * (w.1 - ξ) + M.Y z' ε') z'
        (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π

lemma expectedExtConj_def (h : M.ExtConjugateFn) (ξ : ℝ) (w : M.wealthDomain) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.expectedExtConj h ξ w z θ =
      ∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.evalExtConjugate h (M.R z' ε' * (w.1 - ξ) + M.Y z' ε') z'
            (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π := rfl

lemma expectedNextMarginal_eq_expectedExtConj (c : M.CandidatePolicy) (ξ : ℝ)
    (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.expectedNextMarginal c ξ w z θ =
      M.expectedExtConj (M.toConjugate c).toExtConjugateFn ξ w z θ :=
  Finset.sum_congr rfl fun _ _ ↦
    congrArg _ (lintegral_congr fun _ ↦ by rw [M.evalExtConjugate_toConjugate])

lemma conjEulerRHS_eq_expectedExtConj (h : M.ExtConjugateFn) (κ : ℝ≥0∞)
    (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.conjEulerRHS h κ w z θ =
      min (max (M.expectedExtConj h (M.u.invMarginal κ) w z θ) (M.u.marginal w.1))
        M.u.marginalAtZero := rfl

private lemma mul_evalExtConjugate_le_bound (h : M.ExtConjugateFn) {B : ℝ}
    (hB : ∀ s : M.StateSpace, h s - (M.u.marginal s.1.1).toReal ≤ B)
    {w : M.wealthDomain} {ξ : ℝ} (hξ : ξ ≤ w.1) (z' : Z) (θ' : StdSimplex ℝ (Fin N)) (ε' : E) :
    ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.evalExtConjugate h (M.R z' ε' * (w.1 - ξ) + M.Y z' ε') z' θ' ≤
      ENNReal.ofReal (M.β z' ε' * M.R z' ε') * M.u.marginal (M.Y z' ε') +
        ENNReal.ofReal (M.β z' ε' * M.R z' ε' * max B 0) := by
  have hy : M.Y z' ε' ≤ M.R z' ε' * (w.1 - ξ) + M.Y z' ε' :=
    le_add_of_nonneg_left (mul_nonneg (M.nonneg_R z' ε') (sub_nonneg.mpr hξ))
  refine (mul_le_mul_of_nonneg_left ((M.evalExtConjugate_le_bound h hB
    ((M.nonneg_Y z' ε').trans hy) z' θ').trans
      (add_le_add (M.u.marginal_antitone hy) le_rfl)) bot_le).trans_eq ?_
  rw [mul_add, ← ENNReal.ofReal_mul (mul_nonneg (M.nonneg_β z' ε') (M.nonneg_R z' ε'))]

private lemma lintegral_βR_bound_lt_top (hfin : M.ExpectedMonotoneAssump) (C : ℝ) (hC : 0 ≤ C)
    (z' : Z) :
    (∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') * M.u.marginal (M.Y z' ε') +
      ENNReal.ofReal (M.β z' ε' * M.R z' ε' * C) ∂M.π) < ⊤ := by
  have hf : Measurable (fun ε' ↦ ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
      M.u.marginal (M.Y z' ε')) :=
    (ENNReal.continuous_ofReal.measurable.comp ((M.measurable_β z').mul (M.measurable_R z'))).mul
      (M.u.marginal_antitone.measurable.comp (M.measurable_Y z'))
  rw [lintegral_add_left hf]
  refine ENNReal.add_lt_top.mpr ⟨hfin.lintegral_βR_marginalY_lt_top z', ?_⟩
  rw [show (fun ε' ↦ ENNReal.ofReal (M.β z' ε' * M.R z' ε' * C)) =
      fun ε' ↦ ENNReal.ofReal (C * (M.β z' ε' * M.R z' ε')) from funext fun _ ↦ by ring_nf,
    ← ofReal_integral_eq_lintegral_ofReal ((hfin.integrable_βR z').const_mul C)
      (ae_of_all _ fun ε' ↦ mul_nonneg hC (mul_nonneg (M.nonneg_β z' ε') (M.nonneg_R z' ε')))]
  exact ENNReal.ofReal_lt_top

theorem exists_expectedExtConj_le (hfin : M.ExpectedMonotoneAssump) (h : M.ExtConjugateFn) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧
      (∀ z' θ' (w : M.wealthDomain) ξ, ξ ≤ w.1 →
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.evalExtConjugate h (M.R z' ε' * (w.1 - ξ) + M.Y z' ε') z' θ' ∂M.π ≤ K) ∧
      (∀ (w : M.wealthDomain) ξ z θ, ξ ≤ w.1 → M.expectedExtConj h ξ w z θ ≤ K) := by
  obtain ⟨B, hB⟩ := h.bddAbove_diff
  let bound : Z → E → ℝ≥0∞ := fun z' ε' ↦
    ENNReal.ofReal (M.β z' ε' * M.R z' ε') * M.u.marginal (M.Y z' ε') +
      ENNReal.ofReal (M.β z' ε' * M.R z' ε' * max B 0)
  let K : ℝ≥0∞ := Finset.univ.sup' Finset.univ_nonempty fun z' ↦ ∫⁻ ε', bound z' ε' ∂M.π
  have hK_lt : K < ⊤ := by
    rw [Finset.sup'_lt_iff]
    exact fun z' _ ↦ lintegral_βR_bound_lt_top M hfin (max B 0) (le_max_right B 0) z'
  have hK_int : ∀ z' θ' (w : M.wealthDomain) ξ, ξ ≤ w.1 →
      ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.evalExtConjugate h (M.R z' ε' * (w.1 - ξ) + M.Y z' ε') z' θ' ∂M.π ≤ K :=
    fun z' θ' w ξ hξ ↦ (lintegral_mono fun ε' ↦ M.mul_evalExtConjugate_le_bound h hB hξ z' θ'
      ε').trans (Finset.le_sup' (fun z'' ↦ ∫⁻ ε', bound z'' ε' ∂M.π) (Finset.mem_univ z'))
  refine ⟨K, hK_lt, hK_int, fun w ξ z θ hξ ↦ ?_⟩
  have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P θ
  refine (Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left (hK_int z' _ w ξ hξ)
    bot_le).trans_eq ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun z' _ ↦ hst.1 z z', hst.2 z,
    ENNReal.ofReal_one, one_mul]

lemma expectedExtConj_mono_xi_anti_wealth (h : M.ExtConjugateFn) {ξ₁ ξ₂ : ℝ}
    {w₁ w₂ : M.wealthDomain} (z : Z) (θ : StdSimplex ℝ (Fin N))
    (hξ₂ : ξ₂ ≤ w₂.1) (hdiff : w₂.1 - ξ₂ ≤ w₁.1 - ξ₁) :
    M.expectedExtConj h ξ₁ w₁ z θ ≤ M.expectedExtConj h ξ₂ w₂ z θ :=
  Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left (lintegral_mono fun ε' ↦
    mul_le_mul_of_nonneg_left (M.evalExtConjugate_antitoneOn h z' _
      (add_nonneg (mul_nonneg (M.nonneg_R z' ε') (sub_nonneg.mpr hξ₂)) (M.nonneg_Y z' ε'))
      (add_nonneg (mul_nonneg (M.nonneg_R z' ε') ((sub_nonneg.mpr hξ₂).trans hdiff))
        (M.nonneg_Y z' ε'))
      (add_le_add (mul_le_mul_of_nonneg_left hdiff (M.nonneg_R z' ε')) le_rfl)) bot_le) bot_le

lemma expectedExtConj_mono_fn {h₁ h₂ : M.ExtConjugateFn} (hle : ∀ s, h₁ s ≤ h₂ s)
    (ξ : ℝ) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.expectedExtConj h₁ ξ w z θ ≤ M.expectedExtConj h₂ ξ w z θ :=
  Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left (lintegral_mono fun ε' ↦
    mul_le_mul_of_nonneg_left (by
      by_cases hy : M.R z' ε' * (w.1 - ξ) + M.Y z' ε' ∈ M.wealthDomain
      · rw [M.evalExtConjugate_of_mem h₁ hy, M.evalExtConjugate_of_mem h₂ hy]
        exact ENNReal.ofReal_le_ofReal (hle _)
      · rw [M.evalExtConjugate_of_notMem h₁ hy, M.evalExtConjugate_of_notMem h₂ hy]) bot_le) bot_le

private lemma evalExtConjugate_tendsto_of_tendsto (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) (z' : Z) {ySeq : ℕ → E → ℝ} {y : E → ℝ}
    {θSeq : ℕ → StdSimplex ℝ (Fin N)} {θ' : StdSimplex ℝ (Fin N)}
    (hy_nn : ∀ n ε', 0 ≤ ySeq n ε') (hy0_nn : ∀ ε', 0 ≤ y ε')
    (hy_lb : ∀ n ε', M.Y z' ε' ≤ ySeq n ε') (hy0_lb : ∀ ε', M.Y z' ε' ≤ y ε')
    (hy_lim : ∀ ε', Tendsto (fun n ↦ ySeq n ε') atTop (𝓝 (y ε')))
    (hθ_lim : Tendsto θSeq atTop (𝓝 θ')) :
    ∀ᵐ ε' ∂M.π, Tendsto (fun n ↦ M.evalExtConjugate h (ySeq n ε') z' (θSeq n))
      atTop (𝓝 (M.evalExtConjugate h (y ε') z' θ')) := by
  have hlim : ∀ ε', (∀ n, ySeq n ε' ∈ M.wealthDomain) → y ε' ∈ M.wealthDomain →
      Tendsto (fun n ↦ M.evalExtConjugate h (ySeq n ε') z' (θSeq n))
        atTop (𝓝 (M.evalExtConjugate h (y ε') z' θ')) := fun ε' hy_mem hy0_mem ↦ by
    have hy_sub : Tendsto (fun n ↦ (⟨ySeq n ε', hy_mem n⟩ : M.wealthDomain)) atTop
        (𝓝 ⟨y ε', hy0_mem⟩) := tendsto_subtype_rng.mpr (hy_lim ε')
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((h.continuous_toFun.tendsto (⟨y ε', hy0_mem⟩, z', θ')).comp
        (hy_sub.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hθ_lim)))
    rw [← M.evalExtConjugate_of_mem h hy0_mem z' θ'] at ht
    exact ht.congr fun n ↦ (M.evalExtConjugate_of_mem h (hy_mem n) z' (θSeq n)).symm
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  · filter_upwards [hfin.ae_income_pos htop z'] with ε' hY
    exact hlim ε' (fun n ↦ M.mem_wealthDomain_of_pos (lt_of_lt_of_le hY (hy_lb n ε')))
      (M.mem_wealthDomain_of_pos (lt_of_lt_of_le hY (hy0_lb ε')))
  · exact ae_of_all _ fun ε' ↦ hlim ε'
      (fun n ↦ M.mem_wealthDomain_of_nonneg_of_lt_top (hy_nn n ε') hlt)
      (M.mem_wealthDomain_of_nonneg_of_lt_top (hy0_nn ε') hlt)

private lemma firstCountableTopology_stdSimplex (N : ℕ) :
    FirstCountableTopology (StdSimplex ℝ (Fin N)) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin N)).firstCountableTopology

private lemma tendsto_finset_sum_nhds {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem continuousOn_expectedExtConj (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) (z : Z) :
    ContinuousOn
      (fun p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) ↦ M.expectedExtConj h p.1 p.2.1 z p.2.2)
      { p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) | p.1 ≤ p.2.1.1 } := by
  let _ := firstCountableTopology_stdSimplex N
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro pSeq p0 hp_lim
  obtain ⟨K, hK_lt, hK_int, _⟩ := M.exists_expectedExtConj_le hfin h
  obtain ⟨B, hB⟩ := h.bddAbove_diff
  have h1_lim := (continuous_fst.comp continuous_subtype_val).tendsto p0 |>.comp hp_lim
  have hw_lim := (continuous_subtype_val.comp (continuous_fst.comp
    (continuous_snd.comp continuous_subtype_val))).tendsto p0 |>.comp hp_lim
  have hθ_lim := (continuous_snd.comp (continuous_snd.comp
    continuous_subtype_val)).tendsto p0 |>.comp hp_lim
  change Tendsto (fun n ↦ M.expectedExtConj h (pSeq n).1.1 (pSeq n).1.2.1 z (pSeq n).1.2.2)
    atTop (𝓝 (M.expectedExtConj h p0.1.1 p0.1.2.1 z p0.1.2.2))
  simp_rw [expectedExtConj_def]
  refine tendsto_finset_sum_nhds Finset.univ fun z' _ ↦ ?_
  have hP_lim : Tendsto (fun n ↦ ENNReal.ofReal (subjectiveTransition M.P (pSeq n).1.2.2 z z'))
      atTop (𝓝 (ENNReal.ofReal (subjectiveTransition M.P p0.1.2.2 z z'))) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_subjectiveTransition M.P z z')).continuousAt.tendsto.comp hθ_lim
  by_cases hP_pos : 0 < subjectiveTransition M.P p0.1.2.2 z z'
  · have hθ'_lim := (continuousAt_bayesUpdate_of_pos M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
      hP_pos).tendsto.comp hθ_lim
    let ySeq : ℕ → E → ℝ := fun n ε' ↦ M.R z' ε' * ((pSeq n).1.2.1.1 - (pSeq n).1.1) + M.Y z' ε'
    have hy_lb : ∀ n ε', M.Y z' ε' ≤ ySeq n ε' := fun n ε' ↦
      le_add_of_nonneg_left (mul_nonneg (M.nonneg_R z' ε') (sub_nonneg.mpr (pSeq n).2))
    have hy0_lb : ∀ ε', M.Y z' ε' ≤ M.R z' ε' * (p0.1.2.1.1 - p0.1.1) + M.Y z' ε' := fun ε' ↦
      le_add_of_nonneg_left (mul_nonneg (M.nonneg_R z' ε') (sub_nonneg.mpr p0.2))
    have hae := evalExtConjugate_tendsto_of_tendsto M hfin h z'
      (fun n ε' ↦ (M.nonneg_Y z' ε').trans (hy_lb n ε'))
      (fun ε' ↦ (M.nonneg_Y z' ε').trans (hy0_lb ε')) hy_lb hy0_lb
      (fun ε' ↦ (tendsto_const_nhds.mul (hw_lim.sub h1_lim)).add tendsto_const_nhds) hθ'_lim
    have hI_lim := tendsto_lintegral_of_dominated_convergence (μ := M.π) (F := fun n ε' ↦
      ENNReal.ofReal (M.β z' ε' * M.R z' ε') * M.evalExtConjugate h (ySeq n ε') z'
        (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) (pSeq n).1.2.2 z z'))
      (fun ε' ↦ ENNReal.ofReal (M.β z' ε' * M.R z' ε') * M.u.marginal (M.Y z' ε') +
        ENNReal.ofReal (M.β z' ε' * M.R z' ε' * max B 0))
      (fun n ↦ (ENNReal.continuous_ofReal.measurable.comp
        ((M.measurable_β z').mul (M.measurable_R z'))).mul (M.measurable_evalExtConjugate h z' _
          (((M.measurable_R z').mul measurable_const).add (M.measurable_Y z'))
          fun ε' ↦ (M.nonneg_Y z' ε').trans (hy_lb n ε')))
      (fun n ↦ ae_of_all _ fun ε' ↦ M.mul_evalExtConjugate_le_bound h hB (pSeq n).2 z' _ ε')
      (lintegral_βR_bound_lt_top M hfin (max B 0) (le_max_right B 0) z').ne
      (by filter_upwards [hae] with ε' hε'
          exact ENNReal.Tendsto.const_mul hε' (Or.inr ENNReal.ofReal_ne_top))
    exact ENNReal.Tendsto.mul hP_lim
      (Or.inr (lt_of_le_of_lt (hK_int z' _ p0.1.2.1 p0.1.1 p0.2) hK_lt).ne) hI_lim
      (Or.inr ENNReal.ofReal_ne_top)
  · have hP0 : subjectiveTransition M.P p0.1.2.2 z z' = 0 := le_antisymm (not_lt.mp hP_pos)
      ((isStochasticMatrix_subjectiveTransition M.P M.stochastic_P p0.1.2.2).1 z z')
    rw [hP0, ENNReal.ofReal_zero] at hP_lim ⊢; rw [zero_mul]
    have hup := ENNReal.Tendsto.mul_const hP_lim (Or.inr hK_lt.ne); rw [zero_mul] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ bot_le) fun n ↦
      mul_le_mul_of_nonneg_left (hK_int z' _ (pSeq n).1.2.1 (pSeq n).1.1 (pSeq n).2) bot_le

theorem expectedNextMarginal_le_bound_of_expected (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (w : M.wealthDomain) ξ z θ, ξ ≤ w.1 →
      M.expectedNextMarginal c ξ w z θ ≤ K :=
  let ⟨K, hK_lt, _, hK⟩ := M.exists_expectedExtConj_le hfin (M.toConjugate c).toExtConjugateFn
  ⟨K, hK_lt, fun w ξ z θ hξ ↦ (M.expectedNextMarginal_eq_expectedExtConj c ξ w z θ).symm ▸
    hK w ξ z θ hξ⟩

theorem expectedNextMarginal_le_bound (hfin : M.FiniteExpectationAssump) (c : M.CandidatePolicy) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (w : M.wealthDomain) ξ z θ, ξ ≤ w.1 →
      M.expectedNextMarginal c ξ w z θ ≤ K :=
  M.expectedNextMarginal_le_bound_of_expected hfin.toExpectedMonotoneAssump c

lemma expectedNextMarginal_monotone_xi (c : M.CandidatePolicy) (w : M.wealthDomain) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) {ξ₁ ξ₂ : ℝ} (hξ₂ : ξ₂ ≤ w.1) (hξ : ξ₁ ≤ ξ₂) :
    M.expectedNextMarginal c ξ₁ w z θ ≤ M.expectedNextMarginal c ξ₂ w z θ := by
  simpa only [expectedNextMarginal_eq_expectedExtConj] using
    M.expectedExtConj_mono_xi_anti_wealth _ z θ hξ₂ (sub_le_sub_left hξ w.1)

lemma eulerRHS_monotone_xi (c : M.CandidatePolicy) (w : M.wealthDomain) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) {ξ₁ ξ₂ : ℝ} (hξ₂ : ξ₂ ≤ w.1) (hξ : ξ₁ ≤ ξ₂) :
    M.eulerRHS c ξ₁ w z θ ≤ M.eulerRHS c ξ₂ w z θ :=
  min_le_min (max_le_max (M.expectedNextMarginal_monotone_xi c w z θ hξ₂ hξ) le_rfl) le_rfl

lemma expectedNextMarginal_antitone_wealth (c : M.CandidatePolicy) {w₁ w₂ : M.wealthDomain}
    {ξ₁ ξ₂ : ℝ} (z : Z) (θ : StdSimplex ℝ (Fin N)) (hξ₁ : ξ₁ ≤ w₁.1)
    (hdiff : w₁.1 - ξ₁ ≤ w₂.1 - ξ₂) :
    M.expectedNextMarginal c ξ₂ w₂ z θ ≤ M.expectedNextMarginal c ξ₁ w₁ z θ := by
  simpa only [expectedNextMarginal_eq_expectedExtConj] using
    M.expectedExtConj_mono_xi_anti_wealth _ z θ hξ₁ hdiff

lemma eulerRHS_antitone_wealth (c : M.CandidatePolicy) {w₁ w₂ : M.wealthDomain}
    {ξ₁ ξ₂ : ℝ} (z : Z) (θ : StdSimplex ℝ (Fin N)) (hw : w₁ ≤ w₂) (hξ₁ : ξ₁ ≤ w₁.1)
    (hdiff : w₁.1 - ξ₁ ≤ w₂.1 - ξ₂) :
    M.eulerRHS c ξ₂ w₂ z θ ≤ M.eulerRHS c ξ₁ w₁ z θ :=
  min_le_min (max_le_max (M.expectedNextMarginal_antitone_wealth c z θ hξ₁ hdiff)
    (M.u.marginal_antitone hw)) le_rfl

lemma eulerRHS_antitone_policy {c₁ c₂ : M.CandidatePolicy} (hc : ∀ s, c₁ s ≤ c₂ s)
    (ξ : ℝ) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.eulerRHS c₂ ξ w z θ ≤ M.eulerRHS c₁ ξ w z θ := by
  simp only [eulerRHS_def, M.expectedNextMarginal_eq_expectedExtConj]
  exact min_le_min (max_le_max (M.expectedExtConj_mono_fn (fun s ↦ ENNReal.toReal_mono
    (c₁.bddAbove_marginal_diff.choose_spec s).2.ne (M.u.marginal_antitone (hc s))) ξ w z θ)
    le_rfl) le_rfl

theorem continuousOn_expectedNextMarginal (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) (z : Z) :
    ContinuousOn (fun p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) ↦
        M.expectedNextMarginal c p.1 p.2.1 z p.2.2)
      { p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) | p.1 ≤ p.2.1.1 } :=
  (M.continuousOn_expectedExtConj hfin (M.toConjugate c).toExtConjugateFn z).congr
    fun p _ ↦ M.expectedNextMarginal_eq_expectedExtConj c p.1 p.2.1 z p.2.2

theorem continuousOn_eulerRHS (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) (z : Z) :
    ContinuousOn
      (fun p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) ↦ M.eulerRHS c p.1 p.2.1 z p.2.2)
      { p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) | p.1 ≤ p.2.1.1 } :=
  (continuous_fst.min continuous_snd).comp_continuousOn
    (((continuous_fst.max continuous_snd).comp_continuousOn
      ((M.continuousOn_expectedNextMarginal hfin c z).prodMk
        (M.continuous_marginal.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_snd))).continuousOn)).prodMk continuousOn_const)

private lemma marginal_lt_of_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    M.u.marginal y < M.u.marginal x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact (M.u.marginal_strictAntiOn (half_pos hxy) hxy (half_lt_self hxy)).trans_le
      (M.u.marginal_antitone (half_pos hxy).le)
  · exact M.u.marginal_strictAntiOn hx_pos (hx_pos.trans hxy) hxy

private lemma exists_timeIterRaw_solution (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) (s : M.StateSpace) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ ξ ≤ s.1.1 ∧ M.u.marginal ξ = M.eulerRHS c ξ s.1 s.2.1 s.2.2 := by
  rcases s with ⟨w, z, θ⟩
  obtain ⟨K, hK_lt, hK⟩ := M.expectedNextMarginal_le_bound_of_expected hfin c
  let M₀ : ℝ≥0∞ := max K (M.u.marginal w.1)
  have hM₀_lt : M₀ < ⊤ := max_lt hK_lt (M.marginal_lt_top_of_mem_wealthDomain w.2)
  have hRHS_le : ∀ ξ ≤ w.1, M.eulerRHS c ξ w z θ ≤ M₀ := fun ξ hξ ↦
    (min_le_left _ _).trans (max_le_max (hK w ξ z θ hξ) le_rfl)
  obtain ⟨a, ha0, haw, ha_le, ha_top⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ w.1 ∧
      M.eulerRHS c a w z θ ≤ M.u.marginal a ∧ M.u.marginal a < ⊤ := by
    rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
    · have ht : Tendsto M.u.marginal (𝓝[>] 0) (𝓝 ⊤) := by
        simpa only [htop] using M.u.tendsto_marginal_nhdsWithin_zero
      obtain ⟨a, ha_lt, ha_mem⟩ := ((ht.eventually (Ioi_mem_nhds hM₀_lt)).and
        (Ioo_mem_nhdsGT (M.pos_of_mem_wealthDomain_of_eq_top w.2 htop))).exists
      exact ⟨a, ha_mem.1.le, ha_mem.2.le, (hRHS_le a ha_mem.2.le).trans ha_lt.le,
        M.u.marginal_lt_top_of_pos ha_mem.1⟩
    · exact ⟨0, le_rfl, M.nonneg_of_mem_wealthDomain w.2,
        (M.eulerRHS_le_marginalAtZero c 0 w z θ).trans_eq M.u.marginal_zero.symm,
        M.u.marginal_zero ▸ hlt⟩
  have hcomp : ContinuousOn (fun ξ ↦ M.eulerRHS c ξ w z θ) (Set.Icc a w.1) :=
    ContinuousOn.comp (g := fun p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) ↦
        M.eulerRHS c p.1 p.2.1 z p.2.2) (f := fun ξ : ℝ ↦ (ξ, (w, θ)))
      (M.continuousOn_eulerRHS hfin c z)
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ hξ ↦ hξ.2
  have htop_r : ∀ ξ ∈ Set.Icc a w.1, M.eulerRHS c ξ w z θ ≠ ⊤ := fun ξ hξ ↦
    ((hRHS_le ξ hξ.2).trans_lt hM₀_lt).ne
  have htop_u : ∀ ξ ∈ Set.Icc a w.1, M.u.marginal ξ ≠ ⊤ := fun ξ hξ ↦
    ((M.u.marginal_antitone hξ.1).trans_lt ha_top).ne
  obtain ⟨ξ, hm, he⟩ := intermediate_value_Icc haw ((ENNReal.continuousOn_toReal.comp hcomp
    htop_r).sub (ENNReal.continuousOn_toReal.comp M.continuous_marginal.continuousOn htop_u))
    ⟨sub_nonpos.mpr (ENNReal.toReal_mono ha_top.ne ha_le), sub_nonneg.mpr (ENNReal.toReal_mono
      ((hRHS_le w.1 le_rfl).trans_lt hM₀_lt).ne (M.marginal_wealth_le_eulerRHS c w.1 w z θ))⟩
  exact ⟨ξ, ha0.trans hm.1, hm.2, (ENNReal.toReal_eq_toReal_iff' (htop_u ξ hm)
    (htop_r ξ hm)).mp (sub_eq_zero.mp he).symm⟩

/-- **Well-definedness of `T`** under `ExpectedMonotoneAssump` (Lemma A.3): `M.timeIterRaw c s`
lies in `[0, s.1.1]` and uniquely solves the clamped Euler equation. -/
theorem timeIterRaw_spec_of_expected (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy)
    (s : M.StateSpace) :
    0 ≤ M.timeIterRaw c s ∧ M.timeIterRaw c s ≤ s.1.1 ∧
      M.u.marginal (M.timeIterRaw c s) = M.eulerRHS c (M.timeIterRaw c s) s.1 s.2.1 s.2.2 := by
  obtain ⟨ξ₀, hξ₀_nn, hξ₀_le, hξ₀_eq⟩ := M.exists_timeIterRaw_solution hfin c s
  have hsInf : M.timeIterRaw c s = ξ₀ := by
    rw [timeIterRaw_def]
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hξ₀_nn, hξ₀_le, hξ₀_eq.le⟩)
      (le_csInf ⟨ξ₀, ⟨hξ₀_nn, hξ₀_le, hξ₀_eq.le⟩⟩ fun ξ ⟨hξ_nn, _, hξ_ineq⟩ ↦ by
        by_contra! hlt
        exact (lt_of_lt_of_le ((M.marginal_lt_of_lt hξ_nn hlt).trans_le hξ_ineq)
          ((M.eulerRHS_monotone_xi c s.1 s.2.1 s.2.2 hξ₀_le hlt.le).trans_eq hξ₀_eq.symm)).false)
  exact hsInf ▸ ⟨hξ₀_nn, hξ₀_le, hξ₀_eq⟩

/-- **Well-definedness of `T`** (Lemma A.3): `M.timeIterRaw c s` lies in `[0, s.1.1]` and
uniquely solves the clamped Euler equation. -/
theorem timeIterRaw_spec (hfin : M.FiniteExpectationAssump) (c : M.CandidatePolicy)
    (s : M.StateSpace) :
    0 ≤ M.timeIterRaw c s ∧ M.timeIterRaw c s ≤ s.1.1 ∧
      M.u.marginal (M.timeIterRaw c s) = M.eulerRHS c (M.timeIterRaw c s) s.1 s.2.1 s.2.2 :=
  M.timeIterRaw_spec_of_expected hfin.toExpectedMonotoneAssump c s

theorem timeIterRaw_unique_of_expected (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy)
    (s : M.StateSpace) {ξ : ℝ} (h0 : 0 ≤ ξ) (hw : ξ ≤ s.1.1)
    (heq : M.u.marginal ξ = M.eulerRHS c ξ s.1 s.2.1 s.2.2) :
    ξ = M.timeIterRaw c s := by
  obtain ⟨hnn, hle, hspec⟩ := M.timeIterRaw_spec_of_expected hfin c s
  rcases lt_trichotomy ξ (M.timeIterRaw c s) with hlt | rfl | hgt
  · have hm := M.marginal_lt_of_lt h0 hlt; rw [heq, hspec] at hm
    exact absurd (M.eulerRHS_monotone_xi c s.1 s.2.1 s.2.2 hle hlt.le) hm.not_ge
  · rfl
  · have hm := M.marginal_lt_of_lt hnn hgt; rw [heq, hspec] at hm
    exact absurd (M.eulerRHS_monotone_xi c s.1 s.2.1 s.2.2 hw hgt.le) hm.not_ge

theorem timeIterRaw_unique (hfin : M.FiniteExpectationAssump) (c : M.CandidatePolicy)
    (s : M.StateSpace) {ξ : ℝ} (h0 : 0 ≤ ξ) (hw : ξ ≤ s.1.1)
    (heq : M.u.marginal ξ = M.eulerRHS c ξ s.1 s.2.1 s.2.2) :
    ξ = M.timeIterRaw c s :=
  M.timeIterRaw_unique_of_expected hfin.toExpectedMonotoneAssump c s h0 hw heq

theorem timeIterRaw_pos_of_marginalAtZero_eq_top (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) (s : M.StateSpace) (htop : M.u.marginalAtZero = ⊤) :
    0 < M.timeIterRaw c s := by
  obtain ⟨hnn, _, hspec⟩ := M.timeIterRaw_spec_of_expected hfin c s
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  obtain ⟨K, hK_lt, hK⟩ := M.expectedNextMarginal_le_bound_of_expected hfin c
  have hlt := (min_le_left _ M.u.marginalAtZero).trans_lt (max_lt ((hK s.1 0 s.2.1 s.2.2
    (M.nonneg_of_mem_wealthDomain s.1.2)).trans_lt hK_lt)
    (M.marginal_lt_top_of_mem_wealthDomain s.1.2))
  rw [← h0, M.u.marginal_zero, htop] at hspec; exact hlt.ne hspec.symm

end WellDefinedness

/-! ## 4. Conjugate Operator `T̃` -/

section ConjugateOperator

variable (M : SavingsModel Z N E)

private lemma clamp_toReal_sub_le {e w_m m₀ K : ℝ≥0∞} (hK : K < ⊤) (he : e ≤ K)
    (hwm : w_m ≤ m₀) : (min (max e w_m) m₀).toReal - w_m.toReal ≤ K.toReal := by
  rcases le_or_gt e w_m with hle | hlt
  · rw [max_eq_right hle, min_eq_left hwm, sub_self]; exact ENNReal.toReal_nonneg
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans
      (ENNReal.toReal_mono hK.ne ((min_le_left _ _).trans ((max_eq_left hlt.le).symm ▸ he)))

private lemma invMarginal_le_wealth {w : M.wealthDomain} {κ : ℝ≥0∞}
    (hw : M.u.marginal w.1 ≤ κ) : M.u.invMarginal κ ≤ w.1 := by
  rcases eq_or_lt_of_le (M.nonneg_of_mem_wealthDomain w.2) with h0 | hpos
  · have hzero : M.u.marginalAtZero ≤ κ := by simpa [← h0, M.u.marginal_zero] using hw
    rw [M.u.invMarginal_def, dite_eq_left hzero, ← h0]
  · exact (M.u.invMarginal_antitone_on_Ioi (M.u.marginalInf_lt_marginal hpos)
      ((M.u.marginalInf_lt_marginal hpos).trans_le hw) hw).trans_eq
        (M.u.invMarginal_marginal_of_pos hpos)

lemma conjEulerRHS_antitone_kappa (h : M.ExtConjugateFn) (w : M.wealthDomain) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) {κ₁ κ₂ : ℝ≥0∞} (hκ₁ : M.u.marginal w.1 ≤ κ₁) (hκ : κ₁ ≤ κ₂) :
    M.conjEulerRHS h κ₂ w z θ ≤ M.conjEulerRHS h κ₁ w z θ :=
  let h1 := M.marginalInf_lt_of_mem_wealthDomain.trans_le hκ₁
  min_le_min (max_le_max (M.expectedExtConj_mono_xi_anti_wealth h z θ (M.invMarginal_le_wealth hκ₁)
    (sub_le_sub_left (M.u.invMarginal_antitone_on_Ioi h1 (h1.trans_le hκ) hκ) w.1)) le_rfl) le_rfl

lemma conjEulerRHS_antitone_wealth (h : M.ExtConjugateFn) {w₁ w₂ : M.wealthDomain} (z : Z)
    (θ : StdSimplex ℝ (Fin N)) {κ : ℝ≥0∞} (hw : w₁ ≤ w₂) (hκ : M.u.marginal w₁.1 ≤ κ) :
    M.conjEulerRHS h κ w₂ z θ ≤ M.conjEulerRHS h κ w₁ z θ :=
  min_le_min (max_le_max (M.expectedExtConj_mono_xi_anti_wealth h z θ
    (M.invMarginal_le_wealth hκ) (sub_le_sub_right (show (w₁ : ℝ) ≤ w₂ from hw) _))
    (M.u.marginal_antitone hw)) le_rfl

private lemma continuousOn_conjEulerRHS_ofReal (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) (z : Z) :
    ContinuousOn (fun p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) ↦
        M.conjEulerRHS h (ENNReal.ofReal p.1) p.2.1 z p.2.2)
      { p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) |
        M.u.marginal p.2.1.1 ≤ ENNReal.ofReal p.1 } := by
  have hinf : ∀ p ∈ { p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) |
      M.u.marginal p.2.1.1 ≤ ENNReal.ofReal p.1 }, M.u.marginalInf.toReal < p.1 := fun p hp ↦ by
    have hlt := (ENNReal.toReal_lt_toReal (lt_of_lt_of_le M.u.marginalInf_lt_one le_top).ne
      ENNReal.ofReal_ne_top).2 (M.marginalInf_lt_of_mem_wealthDomain.trans_le hp)
    rwa [ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp ((M.u.marginal_pos p.2.1.1).trans_le hp)).le]
      at hlt
  have hexp := (M.continuousOn_expectedExtConj hfin h z).comp
    ((M.u.continuousOn_invMarginal_ofReal.comp continuous_fst.continuousOn hinf).prodMk
      continuous_snd.continuousOn) fun _ hp ↦ M.invMarginal_le_wealth hp
  exact (continuous_fst.min continuous_snd).comp_continuousOn
    (((continuous_fst.max continuous_snd).comp_continuousOn (hexp.prodMk
      (M.continuous_marginal.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).continuousOn)).prodMk continuousOn_const)

private lemma exists_conjIterRaw_solution (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) (s : M.StateSpace) :
    ∃ κ : ℝ≥0∞, M.u.marginal s.1.1 ≤ κ ∧ κ ≤ M.u.marginalAtZero ∧ κ < ⊤ ∧
      κ = M.conjEulerRHS h κ s.1 s.2.1 s.2.2 := by
  rcases s with ⟨w, z, θ⟩
  obtain ⟨K, hK_lt, _, hK⟩ := M.exists_expectedExtConj_le hfin h
  let M₀ : ℝ≥0∞ := min (max K (M.u.marginal w.1)) M.u.marginalAtZero
  have hM₀_lt : M₀ < ⊤ :=
    (min_le_left _ _).trans_lt (max_lt hK_lt (M.marginal_lt_top_of_mem_wealthDomain w.2))
  have hRHS_le : ∀ κ, M.u.marginal w.1 ≤ κ → M.conjEulerRHS h κ w z θ ≤ M₀ := fun κ hκ ↦
    min_le_min (max_le_max (hK w _ z θ (M.invMarginal_le_wealth hκ)) le_rfl) le_rfl
  let a : ℝ := (M.u.marginal w.1).toReal; let b : ℝ := M₀.toReal
  have hab : a ≤ b := ENNReal.toReal_mono hM₀_lt.ne (le_min (le_max_right _ _)
    ((M.u.marginal_antitone (M.nonneg_of_mem_wealthDomain w.2)).trans_eq M.u.marginal_zero))
  have ha_mem : ∀ t ∈ Set.Icc a b, M.u.marginal w.1 ≤ ENNReal.ofReal t := fun t ht ↦
    (ENNReal.ofReal_toReal (M.marginal_lt_top_of_mem_wealthDomain w.2).ne).symm ▸
      ENNReal.ofReal_le_ofReal ht.1
  have htop_r : ∀ t ∈ Set.Icc a b, M.conjEulerRHS h (ENNReal.ofReal t) w z θ ≠ ⊤ := fun t ht ↦
    ((hRHS_le _ (ha_mem t ht)).trans_lt hM₀_lt).ne
  have hcont_r := ContinuousOn.comp (g := fun p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) ↦
      M.conjEulerRHS h (ENNReal.ofReal p.1) p.2.1 z p.2.2) (f := fun t : ℝ ↦ (t, (w, θ)))
    (M.continuousOn_conjEulerRHS_ofReal hfin h z)
    (continuous_id.prodMk continuous_const).continuousOn ha_mem
  let φ : ℝ → ℝ := fun t ↦ t - (M.conjEulerRHS h (ENNReal.ofReal t) w z θ).toReal
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    continuousOn_id.sub (ENNReal.continuousOn_toReal.comp hcont_r htop_r)
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hab hφ_cont
    ⟨sub_nonpos.mpr (ENNReal.toReal_mono (htop_r a ⟨le_rfl, hab⟩)
       (M.marginal_wealth_le_conjEulerRHS h (ENNReal.ofReal a) w z θ)),
     sub_nonneg.mpr (ENNReal.toReal_mono hM₀_lt.ne (hRHS_le _ (ha_mem b ⟨hab, le_rfl⟩)))⟩
  exact ⟨ENNReal.ofReal t, ha_mem t ht_mem, ((ENNReal.ofReal_toReal hM₀_lt.ne).symm ▸
    ENNReal.ofReal_le_ofReal ht_mem.2).trans (min_le_right _ _), ENNReal.ofReal_lt_top,
    by rw [← ENNReal.ofReal_toReal (htop_r t ht_mem), ← sub_eq_zero.mp ht_eq]⟩

theorem conjIterRaw_spec (hfin : M.ExpectedMonotoneAssump) (h : M.ExtConjugateFn)
    (s : M.StateSpace) :
    M.u.marginal s.1.1 ≤ ENNReal.ofReal (M.conjIterRaw h s) ∧
      ENNReal.ofReal (M.conjIterRaw h s) ≤ M.u.marginalAtZero ∧ 0 < M.conjIterRaw h s ∧
      ENNReal.ofReal (M.conjIterRaw h s) =
        M.conjEulerRHS h (ENNReal.ofReal (M.conjIterRaw h s)) s.1 s.2.1 s.2.2 := by
  obtain ⟨κ₀, hlo, hhi, hlt_top, heq⟩ := M.exists_conjIterRaw_solution hfin h s
  have hsSup : sSup { κ : ℝ≥0∞ | M.u.marginal s.1.1 ≤ κ ∧ κ ≤ M.u.marginalAtZero ∧
      κ ≤ M.conjEulerRHS h κ s.1 s.2.1 s.2.2 } = κ₀ :=
    le_antisymm (sSup_le fun κ ⟨_, _, hle_rhs⟩ ↦ by
      by_contra! hlt
      exact (lt_of_lt_of_le (hlt.trans_le hle_rhs)
        ((M.conjEulerRHS_antitone_kappa h s.1 s.2.1 s.2.2 hlo hlt.le).trans_eq heq.symm)).false)
      (le_sSup ⟨hlo, hhi, heq.le⟩)
  have hraw : ENNReal.ofReal (M.conjIterRaw h s) = κ₀ := by
    rw [conjIterRaw_def, hsSup, ENNReal.ofReal_toReal hlt_top.ne]
  have hpos : 0 < M.conjIterRaw h s := by
    rw [conjIterRaw_def, hsSup]
    exact ENNReal.toReal_pos ((M.u.marginal_pos s.1.1).trans_le hlo).ne' hlt_top.ne
  exact hraw ▸ ⟨hlo, hhi, hpos, heq⟩

theorem conjIterRaw_unique (hfin : M.ExpectedMonotoneAssump) (h : M.ExtConjugateFn)
    (s : M.StateSpace) {κ : ℝ≥0∞} (hlo : M.u.marginal s.1.1 ≤ κ)
    (hhi : κ ≤ M.u.marginalAtZero) (heq : κ = M.conjEulerRHS h κ s.1 s.2.1 s.2.2) :
    κ = ENNReal.ofReal (M.conjIterRaw h s) := by
  obtain ⟨hlo₀, _, _, hspec⟩ := M.conjIterRaw_spec hfin h s
  rcases lt_trichotomy κ (ENNReal.ofReal (M.conjIterRaw h s)) with hlt | rfl | hgt
  · exact absurd (M.conjEulerRHS_antitone_kappa h s.1 s.2.1 s.2.2 hlo hlt.le)
      (by rwa [← hspec, ← heq, not_le])
  · rfl
  · exact absurd (M.conjEulerRHS_antitone_kappa h s.1 s.2.1 s.2.2 hlo₀ hgt.le)
      (by rwa [← heq, ← hspec, not_le])

private lemma eventually_marginal_le_ofReal {w₀ : M.wealthDomain} {t : ℝ}
    (ht : M.u.marginal w₀.1 < ENNReal.ofReal t) :
    ∀ᶠ w : M.wealthDomain in 𝓝 w₀, M.u.marginal w.1 ≤ ENNReal.ofReal t := by
  have hlt :=
    (ENNReal.lt_ofReal_iff_toReal_lt (M.marginal_lt_top_of_mem_wealthDomain w₀.2).ne).mp ht
  filter_upwards [(M.continuousOn_marginalReal_wealthDomain.tendsto w₀) (Iio_mem_nhds hlt)]
    with w hw
  rw [← ENNReal.ofReal_toReal (M.marginal_lt_top_of_mem_wealthDomain w.2).ne]
  exact ENNReal.ofReal_le_ofReal hw.le

private lemma continuousAt_conjEulerRHS_slice (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) {w₀ : M.wealthDomain} (z₀ : Z) (θ₀ : StdSimplex ℝ (Fin N))
    {t : ℝ} (ht : M.u.marginal w₀.1 < ENNReal.ofReal t) :
    ContinuousAt (fun p : M.wealthDomain × StdSimplex ℝ (Fin N) ↦
      M.conjEulerRHS h (ENNReal.ofReal t) p.1 z₀ p.2) (w₀, θ₀) := by
  have hnhds : (fun p : M.wealthDomain × StdSimplex ℝ (Fin N) ↦ (t, p.1, p.2)) ⁻¹'
      { p : ℝ × M.wealthDomain × StdSimplex ℝ (Fin N) |
        M.u.marginal p.2.1.1 ≤ ENNReal.ofReal p.1 } ∈ 𝓝 (w₀, θ₀) :=
    continuousAt_fst.preimage_mem_nhds (M.eventually_marginal_le_ofReal ht)
  rw [← continuousWithinAt_univ]
  exact ((M.continuousOn_conjEulerRHS_ofReal hfin h z₀) (t, w₀, θ₀)
    ht.le).comp_of_preimage_mem_nhdsWithin
      (continuousAt_const.prodMk continuousAt_id).continuousWithinAt (by rwa [nhdsWithin_univ])

lemma continuous_conjIterRaw (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) : Continuous (M.conjIterRaw h) := by
  let _ := firstCountableTopology_stdSimplex N
  rw [continuous_iff_continuousAt]; rintro ⟨w₀, z₀, θ₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  set t₀ := M.conjIterRaw h (w₀, z₀, θ₀)
  obtain ⟨hlo₀, hhi₀, ht₀_pos, hspec₀⟩ := M.conjIterRaw_spec hfin h (w₀, z₀, θ₀)
  have hz_ev : ∀ᶠ s : M.StateSpace in 𝓝 (w₀, z₀, θ₀), s.2.1 = z₀ :=
    ((continuous_fst.comp continuous_snd).tendsto (w₀, z₀, θ₀))
      ((isOpen_discrete {z₀}).mem_nhds (Set.mem_singleton z₀))
  have hupper : ∀ᶠ s : M.StateSpace in 𝓝 (w₀, z₀, θ₀), M.conjIterRaw h s < t₀ + ε := by
    rcases eq_or_lt_of_le hhi₀ with htop_eq | hlt_zero
    · exact Eventually.of_forall fun s ↦ by
        linarith [(ENNReal.ofReal_le_ofReal_iff ht₀_pos.le).mp
          ((M.conjIterRaw_spec hfin h s).2.1.trans_eq htop_eq.symm)]
    · obtain ⟨t₂, ht₀_t₂, ht₂_eps⟩ : ∃ t₂ : ℝ, t₀ < t₂ ∧ t₂ < t₀ + ε := by
        rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with _ | hfz
        · exact ⟨t₀ + ε / 2, by linarith, by linarith⟩
        · have ht₀_lt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfz.ne).2 hlt_zero
          rw [ENNReal.toReal_ofReal ht₀_pos.le] at ht₀_lt
          exact ⟨min ((t₀ + M.u.marginalAtZero.toReal) / 2) (t₀ + ε / 2),
            lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
      have hlt_κ₂ := (ENNReal.ofReal_lt_ofReal_iff (ht₀_pos.trans ht₀_t₂)).2 ht₀_t₂
      have hm_lt₂ := hlo₀.trans_lt hlt_κ₂
      have hrhs_lt₂ := ((M.conjEulerRHS_antitone_kappa h w₀ z₀ θ₀ hlo₀ hlt_κ₂.le).trans_eq
        hspec₀.symm).trans_lt hlt_κ₂
      filter_upwards [hz_ev, continuousAt_fst (M.eventually_marginal_le_ofReal hm_lt₂),
        ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto (w₀, z₀, θ₀))
          ((M.continuousAt_conjEulerRHS_slice hfin h z₀ θ₀ hm_lt₂) (Iio_mem_nhds hrhs_lt₂))]
        with ⟨w, z, θ⟩ hz hw_le hlt_rhs
      subst hz; have hspec := M.conjIterRaw_spec hfin h (w, z, θ)
      exact ((ENNReal.ofReal_lt_ofReal_iff (ht₀_pos.trans ht₀_t₂)).mp (lt_of_not_ge fun hle ↦
        (lt_of_le_of_lt ((hle.trans_eq hspec.2.2.2).trans
          (M.conjEulerRHS_antitone_kappa h w z θ hw_le hle)) hlt_rhs).false)).trans ht₂_eps
  have hlower : ∀ᶠ s : M.StateSpace in 𝓝 (w₀, z₀, θ₀), t₀ - ε < M.conjIterRaw h s := by
    rcases eq_or_lt_of_le hlo₀ with hm_eq | hm_lt
    · filter_upwards [((M.continuousOn_marginalReal_wealthDomain.comp continuous_fst).tendsto
        (w₀, z₀, θ₀)) (Ioi_mem_nhds (show t₀ - ε < (M.u.marginal w₀.1).toReal by
          rw [hm_eq, ENNReal.toReal_ofReal ht₀_pos.le]; linarith))] with s hs
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (M.conjIterRaw_spec hfin h s).1
      rw [ENNReal.toReal_ofReal (M.conjIterRaw_spec hfin h s).2.2.1.le] at h1
      exact hs.trans_le h1
    · have hm_real := (ENNReal.toReal_lt_toReal
        (M.marginal_lt_top_of_mem_wealthDomain w₀.2).ne ENNReal.ofReal_ne_top).2 hm_lt
      rw [ENNReal.toReal_ofReal ht₀_pos.le] at hm_real
      set t₁ := max (((M.u.marginal w₀.1).toReal + t₀) / 2) (t₀ - ε / 2)
      have hm_t₁ : (M.u.marginal w₀.1).toReal < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hm_lt₁ : M.u.marginal w₀.1 < ENNReal.ofReal t₁ :=
        (ENNReal.ofReal_toReal (M.marginal_lt_top_of_mem_wealthDomain w₀.2).ne).symm ▸
          (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hm_t₁)).2 hm_t₁
      have hκ₁_lt₀ := (ENNReal.ofReal_lt_ofReal_iff ht₀_pos).2
        (max_lt (by linarith) (by linarith) : t₁ < t₀)
      have hrhs_gt₁ := hκ₁_lt₀.trans_le ((le_of_eq hspec₀).trans
        (M.conjEulerRHS_antitone_kappa h w₀ z₀ θ₀ hm_lt₁.le hκ₁_lt₀.le))
      filter_upwards [hz_ev, ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto
          (w₀, z₀, θ₀)) ((M.continuousAt_conjEulerRHS_slice hfin h z₀ θ₀ hm_lt₁)
          (Ioi_mem_nhds hrhs_gt₁))] with ⟨w, z, θ⟩ hz hgt_rhs
      subst hz; have hspec := M.conjIterRaw_spec hfin h (w, z, θ)
      exact (lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans
        ((ENNReal.ofReal_lt_ofReal_iff hspec.2.2.1).mp (lt_of_not_ge fun hle ↦
          (lt_of_lt_of_le hgt_rhs ((M.conjEulerRHS_antitone_kappa h w z θ
            hspec.1 hle).trans_eq hspec.2.2.2.symm |>.trans hle)).false))
  filter_upwards [hupper, hlower] with s hup hlo
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Extended conjugate operator `T̃ : ℋ_ext → ℋ` returning a conjugate function in `ℋ`. -/
@[expose] noncomputable def extConjIter (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) : M.ConjugateFn where
  toFun := M.conjIterRaw h
  continuous_toFun := M.continuous_conjIterRaw hfin h
  antitone_wealth z θ w₁ w₂ hw := by
    by_contra! hlt
    have h1 := M.conjIterRaw_spec hfin h (w₁, z, θ)
    have h2 := M.conjIterRaw_spec hfin h (w₂, z, θ)
    have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff h2.2.2.1).2 hlt
    have hk := M.conjEulerRHS_antitone_kappa h w₂ z θ ((M.u.marginal_antitone hw).trans h1.1)
      hlt_enn.le
    have hw' := M.conjEulerRHS_antitone_wealth h z θ hw h1.1
    rw [← h2.2.2.2] at hk; rw [← h1.2.2.2] at hw'; exact hlt_enn.not_ge (hk.trans hw')
  wealth_marginal_le s := by
    have hs := M.conjIterRaw_spec hfin h s
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs.1
    rwa [ENNReal.toReal_ofReal hs.2.2.1.le] at h1
  bddAbove_diff := by
    obtain ⟨K, hK_lt, _, hK⟩ := M.exists_expectedExtConj_le hfin h
    refine ⟨K.toReal, fun s ↦ ?_⟩
    have hs := M.conjIterRaw_spec hfin h s
    rw [← ENNReal.toReal_ofReal hs.2.2.1.le, congrArg ENNReal.toReal hs.2.2.2]
    exact clamp_toReal_sub_le hK_lt (hK s.1 _ s.2.1 s.2.2 (M.invMarginal_le_wealth hs.1))
      ((M.u.marginal_antitone (M.nonneg_of_mem_wealthDomain s.1.2)).trans_eq M.u.marginal_zero)
  le_marginalAtZero s := (M.conjIterRaw_spec hfin h s).2.1

@[simp] lemma extConjIter_apply (hfin : M.ExpectedMonotoneAssump) (h : M.ExtConjugateFn)
    (s : M.StateSpace) : M.extConjIter hfin h s = M.conjIterRaw h s := rfl

/-- Conjugate time iteration operator `T̃ : ℋ → ℋ` under `ExpectedMonotoneAssump`. -/
@[expose] noncomputable def conjIterOfExpected (hfin : M.ExpectedMonotoneAssump)
    (h : M.ConjugateFn) : M.ConjugateFn :=
  M.extConjIter hfin h.toExtConjugateFn

/-- Conjugate time iteration operator `T̃ : ℋ → ℋ`. -/
@[expose] noncomputable def conjIter (hfin : M.FiniteExpectationAssump)
    (h : M.ConjugateFn) : M.ConjugateFn :=
  M.conjIterOfExpected hfin.toExpectedMonotoneAssump h

@[simp] lemma conjIterOfExpected_apply (hfin : M.ExpectedMonotoneAssump) (h : M.ConjugateFn)
    (s : M.StateSpace) : M.conjIterOfExpected hfin h s = M.conjIterRaw h.toExtConjugateFn s := rfl

@[simp] lemma conjIter_apply (hfin : M.FiniteExpectationAssump) (h : M.ConjugateFn)
    (s : M.StateSpace) : M.conjIter hfin h s = M.conjIterRaw h.toExtConjugateFn s := rfl

lemma conjIter_eq_conjIterRaw (hfin : M.FiniteExpectationAssump) (h : M.ConjugateFn)
    (s : M.StateSpace) : M.conjIter hfin h s = M.conjIterRaw h.toExtConjugateFn s := rfl

theorem conjIter_spec (hfin : M.ExpectedMonotoneAssump) (h : M.ConjugateFn)
    (s : M.StateSpace) :
    M.u.marginal s.1.1 ≤ ENNReal.ofReal (M.conjIterOfExpected hfin h s) ∧
      ENNReal.ofReal (M.conjIterOfExpected hfin h s) ≤ M.u.marginalAtZero ∧
      0 < M.conjIterOfExpected hfin h s ∧
      ENNReal.ofReal (M.conjIterOfExpected hfin h s) =
        M.conjEulerRHS h.toExtConjugateFn
          (ENNReal.ofReal (M.conjIterOfExpected hfin h s)) s.1 s.2.1 s.2.2 :=
  M.conjIterRaw_spec hfin h.toExtConjugateFn s

theorem conjIter_unique (hfin : M.ExpectedMonotoneAssump) (h : M.ConjugateFn)
    (s : M.StateSpace) {κ : ℝ≥0∞} (hlo : M.u.marginal s.1.1 ≤ κ) (hhi : κ ≤ M.u.marginalAtZero)
    (heq : κ = M.conjEulerRHS h.toExtConjugateFn κ s.1 s.2.1 s.2.2) :
    κ = ENNReal.ofReal (M.conjIterOfExpected hfin h s) :=
  M.conjIterRaw_unique hfin h.toExtConjugateFn s hlo hhi heq

end ConjugateOperator

/-! ## 5. Self-Mapping `T : 𝒞 → 𝒞` and Conjugacy -/

section SelfMappingAndConjugacy

variable (M : SavingsModel Z N E)

private lemma timeIterRaw_eq_fromConjugate (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) (s : M.StateSpace) :
    M.timeIterRaw c s = M.fromConjugate (M.conjIterOfExpected hfin (M.toConjugate c)) s := by
  have hspec := M.timeIterRaw_spec_of_expected hfin c s
  have hinv_eq : M.u.invMarginal (M.u.marginal (M.timeIterRaw c s)) = M.timeIterRaw c s := by
    rcases eq_or_lt_of_le hspec.1 with h0 | hpos
    · rw [M.u.invMarginal_marginal_of_nonpos h0.symm.le, h0]
    · exact M.u.invMarginal_marginal_of_pos hpos
  have hκ := (M.conjIterRaw_unique hfin (M.toConjugate c).toExtConjugateFn s
    (M.u.marginal_antitone hspec.2.1) ((M.u.marginal_antitone hspec.1).trans_eq M.u.marginal_zero)
    (by rw [conjEulerRHS_eq_expectedExtConj, hinv_eq,
          ← M.expectedNextMarginal_eq_expectedExtConj]
        exact hspec.2.2)).symm
  rw [fromConjugate_apply, conjIterOfExpected_apply, hκ, hinv_eq]

lemma continuous_timeIterRaw (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy) :
    Continuous (M.timeIterRaw c) :=
  (funext (M.timeIterRaw_eq_fromConjugate hfin c) :
    M.timeIterRaw c = M.fromConjugate (M.conjIterOfExpected hfin (M.toConjugate c))) ▸
    (M.fromConjugate (M.conjIterOfExpected hfin (M.toConjugate c))).continuous_toFun

/-- **Time iteration operator `T : 𝒞 → 𝒞`** under `ExpectedMonotoneAssump` (Lemma A.4). -/
@[expose] noncomputable def timeIterOfExpected (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) : M.CandidatePolicy where
  toFun := M.timeIterRaw c
  continuous_toFun := M.continuous_timeIterRaw hfin c
  monotone_wealth z θ _ _ hw := by
    simpa only [M.timeIterRaw_eq_fromConjugate hfin c] using
      (M.fromConjugate (M.conjIterOfExpected hfin (M.toConjugate c))).monotone_wealth z θ hw
  nonneg s := (M.timeIterRaw_spec_of_expected hfin c s).1
  le_wealth s := (M.timeIterRaw_spec_of_expected hfin c s).2.1
  bddAbove_marginal_diff :=
    let ⟨B, hB⟩ :=
      (M.fromConjugate (M.conjIterOfExpected hfin (M.toConjugate c))).bddAbove_marginal_diff
    ⟨B, fun s ↦ by simpa only [M.timeIterRaw_eq_fromConjugate hfin c] using hB s⟩

/-- **Time iteration operator `T : 𝒞 → 𝒞`** (Lemma A.4). -/
@[expose] noncomputable def timeIter (hfin : M.FiniteExpectationAssump)
    (c : M.CandidatePolicy) : M.CandidatePolicy :=
  M.timeIterOfExpected hfin.toExpectedMonotoneAssump c

@[simp] lemma timeIterOfExpected_apply (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy)
    (s : M.StateSpace) : M.timeIterOfExpected hfin c s = M.timeIterRaw c s := rfl

@[simp] lemma timeIter_apply (hfin : M.FiniteExpectationAssump) (c : M.CandidatePolicy)
    (s : M.StateSpace) : M.timeIter hfin c s = M.timeIterRaw c s := rfl

/-- Equational characterization of `(T c)(s)` under `ExpectedMonotoneAssump`. -/
theorem timeIter_eq_iff_of_expected (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy)
    (s : M.StateSpace) (ξ : ℝ) :
    M.timeIterOfExpected hfin c s = ξ ↔
      0 ≤ ξ ∧ ξ ≤ s.1.1 ∧ M.u.marginal ξ = M.eulerRHS c ξ s.1 s.2.1 s.2.2 :=
  ⟨by rintro rfl; exact M.timeIterRaw_spec_of_expected hfin c s,
   fun ⟨h0, hw, heq⟩ ↦ (M.timeIterRaw_unique_of_expected hfin c s h0 hw heq).symm⟩

/-- Equational characterization of `(T c)(s)`. -/
theorem timeIter_eq_iff (hfin : M.FiniteExpectationAssump) (c : M.CandidatePolicy)
    (s : M.StateSpace) (ξ : ℝ) : M.timeIter hfin c s = ξ ↔
      0 ≤ ξ ∧ ξ ≤ s.1.1 ∧ M.u.marginal ξ = M.eulerRHS c ξ s.1 s.2.1 s.2.2 :=
  M.timeIter_eq_iff_of_expected hfin.toExpectedMonotoneAssump c s ξ

/-- Monotonicity of `T` in the policy (`c₁ ≤ c₂ → T c₁ ≤ T c₂`) under `ExpectedMonotoneAssump`. -/
theorem timeIter_monotone_of_expected (hfin : M.ExpectedMonotoneAssump) {c₁ c₂ : M.CandidatePolicy}
    (hc : ∀ s, c₁ s ≤ c₂ s) (s : M.StateSpace) :
    M.timeIterOfExpected hfin c₁ s ≤ M.timeIterOfExpected hfin c₂ s := by
  by_contra! hlt; rw [timeIterOfExpected_apply, timeIterOfExpected_apply] at hlt
  have h1 := M.timeIterRaw_spec_of_expected hfin c₁ s
  have h2 := M.timeIterRaw_spec_of_expected hfin c₂ s
  have hm := M.marginal_lt_of_lt h2.1 hlt; rw [h1.2.2, h2.2.2] at hm
  exact hm.not_ge ((M.eulerRHS_antitone_policy hc _ s.1 s.2.1 s.2.2).trans
    (M.eulerRHS_monotone_xi c₁ s.1 s.2.1 s.2.2 h1.2.1 hlt.le))

theorem timeIter_monotone (hfin : M.FiniteExpectationAssump) {c₁ c₂ : M.CandidatePolicy}
    (hc : ∀ s, c₁ s ≤ c₂ s) (s : M.StateSpace) :
    M.timeIter hfin c₁ s ≤ M.timeIter hfin c₂ s :=
  M.timeIter_monotone_of_expected hfin.toExpectedMonotoneAssump hc s

/-- **Topological conjugacy `T̃ H = H T`** under `ExpectedMonotoneAssump` (Lemma A.5). -/
theorem conjIter_toConjugate_of_expected (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy) :
    M.conjIterOfExpected hfin (M.toConjugate c) =
      M.toConjugate (M.timeIterOfExpected hfin c) := by
  rw [← M.toConjugate_fromConjugate (M.conjIterOfExpected hfin (M.toConjugate c))]
  exact congrArg M.toConjugate (by ext s; exact (M.timeIterRaw_eq_fromConjugate hfin c s).symm)

theorem conjIter_toConjugate (hfin : M.FiniteExpectationAssump) (c : M.CandidatePolicy) :
    M.conjIter hfin (M.toConjugate c) = M.toConjugate (M.timeIter hfin c) :=
  M.conjIter_toConjugate_of_expected hfin.toExpectedMonotoneAssump c

/-- Inverse topological conjugacy `H⁻¹ T̃ = T H⁻¹` (Lemma A.5). -/
theorem fromConjugate_conjIter (hfin : M.ExpectedMonotoneAssump) (h : M.ConjugateFn) :
    M.fromConjugate (M.conjIterOfExpected hfin h) =
      M.timeIterOfExpected hfin (M.fromConjugate h) :=
  M.toConjugateEquiv.injective (by
    change M.toConjugate (M.fromConjugate (M.conjIterOfExpected hfin h)) =
      M.toConjugate (M.timeIterOfExpected hfin (M.fromConjugate h))
    rw [M.toConjugate_fromConjugate, ← M.conjIter_toConjugate_of_expected hfin,
      M.toConjugate_fromConjugate])

end SelfMappingAndConjugacy

/-! ## 6. Order Preservation and Discounting (Lemmas A.6–A.7) -/

section OrderAndDiscounting

/-- Shift of `h ∈ ℋ_ext` by a nonnegative constant `γ ≥ 0`. -/
@[expose] noncomputable def ExtConjugateFn.addConst {M : SavingsModel Z N E}
    (h : M.ExtConjugateFn) (γ : ℝ) (hγ : 0 ≤ γ) : M.ExtConjugateFn where
  toFun s := h s + γ
  continuous_toFun := h.continuous_toFun.add continuous_const
  antitone_wealth z θ _ _ hw := add_le_add (h.antitone_wealth z θ hw) le_rfl
  wealth_marginal_le s := le_add_of_le_of_nonneg (h.wealth_marginal_le s) hγ
  bddAbove_diff := let ⟨B, hB⟩ := h.bddAbove_diff; ⟨B + γ, fun s ↦ by linarith [hB s]⟩

@[simp] lemma ExtConjugateFn.addConst_apply {M : SavingsModel Z N E} (h : M.ExtConjugateFn)
    {γ : ℝ} (hγ : 0 ≤ γ) (s : M.StateSpace) : h.addConst γ hγ s = h s + γ := rfl

variable (M : SavingsModel Z N E)

/-- **Order preservation of `T̃`** on `ℋ_ext` (Lemma A.6). -/
theorem extConjIter_monotone (hfin : M.ExpectedMonotoneAssump) {h₁ h₂ : M.ExtConjugateFn}
    (hle : ∀ s, h₁ s ≤ h₂ s) (s : M.StateSpace) :
    M.extConjIter hfin h₁ s ≤ M.extConjIter hfin h₂ s := by
  by_contra! hlt; rw [extConjIter_apply, extConjIter_apply] at hlt
  have h1 := M.conjIterRaw_spec hfin h₁ s
  have h2 := M.conjIterRaw_spec hfin h₂ s
  have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff h1.2.2.1).2 hlt
  have hk := M.conjEulerRHS_antitone_kappa h₁ s.1 s.2.1 s.2.2 h2.1 hlt_enn.le
  have hfn : M.conjEulerRHS h₁ (ENNReal.ofReal (M.conjIterRaw h₂ s)) s.1 s.2.1 s.2.2 ≤
      M.conjEulerRHS h₂ (ENNReal.ofReal (M.conjIterRaw h₂ s)) s.1 s.2.1 s.2.2 :=
    min_le_min (max_le_max (M.expectedExtConj_mono_fn hle _ s.1 s.2.1 s.2.2) le_rfl) le_rfl
  rw [← h1.2.2.2] at hk; rw [← h2.2.2.2] at hfn; exact hlt_enn.not_ge (hk.trans hfn)

/-- **Order preservation of `T̃`** on `ℋ` under `ExpectedMonotoneAssump` (Lemma A.6). -/
theorem conjIter_monotone_of_expected (hfin : M.ExpectedMonotoneAssump) {h₁ h₂ : M.ConjugateFn}
    (hle : ∀ s, h₁ s ≤ h₂ s) (s : M.StateSpace) :
    M.conjIterOfExpected hfin h₁ s ≤ M.conjIterOfExpected hfin h₂ s :=
  M.extConjIter_monotone hfin hle s

theorem conjIter_monotone (hfin : M.FiniteExpectationAssump) {h₁ h₂ : M.ConjugateFn}
    (hle : ∀ s, h₁ s ≤ h₂ s) (s : M.StateSpace) :
    M.conjIter hfin h₁ s ≤ M.conjIter hfin h₂ s :=
  M.conjIter_monotone_of_expected hfin.toExpectedMonotoneAssump hle s

/-- Endomorphism view of `T̃ : ℋ_ext → ℋ_ext` under `ExpectedMonotoneAssump`. -/
@[expose] noncomputable def extConjIterStepOfExpected (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) : M.ExtConjugateFn :=
  (M.extConjIter hfin h).toExtConjugateFn

/-- Endomorphism view of `T̃ : ℋ_ext → ℋ_ext` under `FiniteExpectationAssump`. -/
@[expose] noncomputable def extConjIterStep (hfin : M.FiniteExpectationAssump)
    (h : M.ExtConjugateFn) : M.ExtConjugateFn :=
  M.extConjIterStepOfExpected hfin.toExpectedMonotoneAssump h

private lemma extConjIterStep_iterate_mono (hfin : M.ExpectedMonotoneAssump)
    {h₁ h₂ : M.ExtConjugateFn} (hle : ∀ s, h₁ s ≤ h₂ s) (k : ℕ) (s : M.StateSpace) :
    ((M.extConjIterStepOfExpected hfin)^[k] h₁) s ≤
      ((M.extConjIterStepOfExpected hfin)^[k] h₂) s := by
  induction k generalizing s with
  | zero => exact hle s
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact M.extConjIter_monotone hfin ih s

lemma extConjIterStep_iterate_toExtConjugateFn (hfin : M.ExpectedMonotoneAssump)
    (h : M.ConjugateFn) (k : ℕ) :
    ((M.conjIterOfExpected hfin)^[k] h).toExtConjugateFn =
      (M.extConjIterStepOfExpected hfin)^[k] h.toExtConjugateFn := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, ih (M.conjIterOfExpected hfin h)]; rfl

private lemma min_max_add_le (a b c d : ℝ≥0∞) :
    min (max (a + d) b) c ≤ min (max a b) c + d := by
  rcases le_total (max a b) c with hle | hle
  · rw [min_eq_left hle]; exact (min_le_left _ _).trans (max_le (add_le_add (le_max_left a b)
      le_rfl) ((le_max_right a b).trans le_self_add))
  · rw [min_eq_right hle]; exact (min_le_right _ _).trans le_self_add

/-- **Discounting under `T̃`** (Lemma A.7):
`T̃^k(h + γ)(w, z, θ) ≤ (T̃^k h)(w, z, θ) + γ * f_k^1(z, θ)` for `h ∈ ℋ_ext`, `γ ≥ 0`, `k`. -/
theorem extConjIterStep_addConst_le_of_expected (hfin : M.ExpectedMonotoneAssump)
    (h : M.ExtConjugateFn) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) (s : M.StateSpace) :
    ((M.extConjIterStepOfExpected hfin)^[k] (h.addConst γ hγ)) s ≤
      ((M.extConjIterStepOfExpected hfin)^[k] h) s + γ * M.discountPower 1 k s.2.1 s.2.2 := by
  induction k generalizing s with
  | zero => simp [M.discountPower_zero 1 s.2.1 s.2.2]
  | succ k ih =>
    rcases s with ⟨w, z, θ⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change M.conjIterRaw ((M.extConjIterStepOfExpected hfin)^[k] (h.addConst γ hγ)) (w, z, θ) ≤
      M.conjIterRaw ((M.extConjIterStepOfExpected hfin)^[k] h) (w, z, θ) +
        γ * M.discountPower 1 (k + 1) z θ
    set fk := (M.extConjIterStepOfExpected hfin)^[k] h
    set fkγ := (M.extConjIterStepOfExpected hfin)^[k] (h.addConst γ hγ)
    have hspec_γ := M.conjIterRaw_spec hfin fkγ (w, z, θ)
    have hspec_0 := M.conjIterRaw_spec hfin fk (w, z, θ)
    have hκ_le : ENNReal.ofReal (M.conjIterRaw fk (w, z, θ)) ≤
        ENNReal.ofReal (M.conjIterRaw fkγ (w, z, θ)) :=
      ENNReal.ofReal_le_ofReal (M.extConjIter_monotone hfin
        (M.extConjIterStep_iterate_mono hfin (fun _ ↦ le_add_of_nonneg_right hγ) k) (w, z, θ))
    set κ' := ENNReal.ofReal (M.conjIterRaw fkγ (w, z, θ))
    let θ' := fun z' ↦ bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'
    have hterm : ∀ z', (∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.evalExtConjugate fkγ (M.R z' ε' * (w.1 - M.u.invMarginal κ') + M.Y z' ε') z'
          (θ' z') ∂M.π) ≤ (∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.evalExtConjugate fk (M.R z' ε' * (w.1 - M.u.invMarginal κ') + M.Y z' ε') z' (θ' z')
          ∂M.π) + ENNReal.ofReal (M.diagEntry 1 z' * (γ * M.discountPower 1 k z' (θ' z'))) := by
      intro z'
      let xFn : E → ℝ := fun ε' ↦ M.R z' ε' * (w.1 - M.u.invMarginal κ') + M.Y z' ε'
      let wβR : E → ℝ≥0∞ := fun ε' ↦ ENNReal.ofReal (M.β z' ε' * M.R z' ε')
      have hm2 : Measurable wβR :=
        ENNReal.continuous_ofReal.measurable.comp ((M.measurable_β z').mul (M.measurable_R z'))
      have hm1 : Measurable (fun ε' ↦ wβR ε' * M.evalExtConjugate fk (xFn ε') z' (θ' z')) :=
        hm2.mul (M.measurable_evalExtConjugate fk z' (θ' z') (((M.measurable_R z').mul
          measurable_const).add (M.measurable_Y z')) fun ε' ↦ add_nonneg (mul_nonneg
            (M.nonneg_R z' ε') (sub_nonneg.mpr (M.invMarginal_le_wealth hspec_γ.1)))
            (M.nonneg_Y z' ε'))
      have hmono := lintegral_mono (μ := M.π) fun ε' ↦ (mul_add (wβR ε')
          (M.evalExtConjugate fk (xFn ε') z' (θ' z'))
          (ENNReal.ofReal (γ * M.discountPower 1 k z' (θ' z'))) ▸
        mul_le_mul_of_nonneg_left (by
          by_cases hy : xFn ε' ∈ M.wealthDomain
          · rw [M.evalExtConjugate_of_mem fkγ hy, M.evalExtConjugate_of_mem fk hy]
            exact (ENNReal.ofReal_le_ofReal (ih (⟨xFn ε', hy⟩, z', θ' z'))).trans
              ENNReal.ofReal_add_le
          · rw [M.evalExtConjugate_of_notMem fkγ hy, M.evalExtConjugate_of_notMem fk hy]
            exact le_self_add) bot_le : wβR ε' * M.evalExtConjugate fkγ (xFn ε') z' (θ' z') ≤
          wβR ε' * M.evalExtConjugate fk (xFn ε') z' (θ' z') +
            wβR ε' * ENNReal.ofReal (γ * M.discountPower 1 k z' (θ' z')))
      rwa [lintegral_add_left hm1 _, lintegral_mul_const _ hm2,
        ← ofReal_integral_eq_lintegral_ofReal (hfin.integrable_βR z')
          (ae_of_all _ fun ε' ↦ mul_nonneg (M.nonneg_β z' ε') (M.nonneg_R z' ε')),
        ← diagEntry_one, ← ENNReal.ofReal_mul (M.diagEntry_nonneg 1 z')] at hmono
    have hexp_le : M.expectedExtConj fkγ (M.u.invMarginal κ') w z θ ≤
        M.expectedExtConj fk (M.u.invMarginal κ') w z θ +
          ENNReal.ofReal (γ * M.discountPower 1 (k + 1) z θ) := by
      have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P θ
      rw [expectedExtConj_def, expectedExtConj_def]
      refine (Finset.sum_le_sum fun z' _ ↦
        (mul_le_mul_of_nonneg_left (hterm z') bot_le).trans_eq (mul_add _ _ _)).trans_eq ?_
      rw [Finset.sum_add_distrib, M.discountPower_succ_of_expected hfin 1 k z θ, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun z' _ ↦ mul_nonneg hγ (mul_nonneg (hst.1 z z')
          (mul_nonneg (M.diagEntry_nonneg 1 z') (M.discountPower_nonneg 1 k _ _)))]
      congr 1; exact Finset.sum_congr rfl fun z' _ ↦ by
        rw [← ENNReal.ofReal_mul (hst.1 z z')]; congr 1; ring
    have h1 : κ' ≤ M.conjEulerRHS fk κ' w z θ +
        ENNReal.ofReal (γ * M.discountPower 1 (k + 1) z θ) := by
      conv_lhs => rw [hspec_γ.2.2.2, conjEulerRHS_eq_expectedExtConj]
      conv_rhs => lhs; rw [conjEulerRHS_eq_expectedExtConj]
      exact (min_le_min (max_le_max hexp_le le_rfl) le_rfl).trans (min_max_add_le _ _ _ _)
    have h2 := M.conjEulerRHS_antitone_kappa fk w z θ hspec_0.1 hκ_le; rw [← hspec_0.2.2.2] at h2
    have hfd : 0 ≤ γ * M.discountPower 1 (k + 1) z θ :=
      mul_nonneg hγ (M.discountPower_nonneg 1 (k + 1) z θ)
    have hrhs : ENNReal.ofReal (M.conjIterRaw fkγ (w, z, θ)) ≤
        ENNReal.ofReal (M.conjIterRaw fk (w, z, θ)) +
          ENNReal.ofReal (γ * M.discountPower 1 (k + 1) z θ) := h1.trans (add_le_add h2 le_rfl)
    rw [← ENNReal.ofReal_add hspec_0.2.2.1.le hfd] at hrhs
    simpa only [ENNReal.toReal_ofReal hspec_γ.2.2.1.le,
      ENNReal.toReal_ofReal (add_nonneg hspec_0.2.2.1.le hfd)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hrhs

theorem extConjIterStep_addConst_le (hfin : M.FiniteExpectationAssump) (h : M.ExtConjugateFn)
    {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) (s : M.StateSpace) :
    ((M.extConjIterStep hfin)^[k] (h.addConst γ hγ)) s ≤
      ((M.extConjIterStep hfin)^[k] h) s + γ * M.discountPower 1 k s.2.1 s.2.2 :=
  M.extConjIterStep_addConst_le_of_expected hfin.toExpectedMonotoneAssump h hγ k s

lemma conjIter_iterate_addConst_le_of_expected (hfin : M.ExpectedMonotoneAssump)
    (h : M.ConjugateFn) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) (s : M.StateSpace) :
    ((M.extConjIterStepOfExpected hfin)^[k] (h.toExtConjugateFn.addConst γ hγ)) s ≤
      ((M.conjIterOfExpected hfin)^[k] h) s + γ * M.discountPower 1 k s.2.1 s.2.2 :=
  (congrArg (fun f : M.ExtConjugateFn ↦ f s)
    (M.extConjIterStep_iterate_toExtConjugateFn hfin h k)).symm ▸
    M.extConjIterStep_addConst_le_of_expected hfin h.toExtConjugateFn hγ k s

lemma conjIter_iterate_addConst_le (hfin : M.FiniteExpectationAssump) (h : M.ConjugateFn)
    {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) (s : M.StateSpace) :
    ((M.extConjIterStep hfin)^[k] (h.toExtConjugateFn.addConst γ hγ)) s ≤
      ((M.conjIter hfin)^[k] h) s + γ * M.discountPower 1 k s.2.1 s.2.2 :=
  M.conjIter_iterate_addConst_le_of_expected hfin.toExpectedMonotoneAssump h hγ k s

end OrderAndDiscounting

/-! ## 7. Contraction and Theorem 2.1(1),(3) -/

section ContractionAndConvergence

variable (M : SavingsModel Z N E)

/-- Eventual contraction inequality on `(ℋ, d)` under `ExpectedMonotoneAssump`. -/
theorem dist_conjIter_iterate_le (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) :
    ∃ (n : ℕ) (lam : ℝ), 0 < n ∧ 0 < lam ∧ lam < 1 ∧
      ∀ (k : ℕ), n ≤ k → ∀ (h₁ h₂ : M.ConjugateFn),
        dist ((M.conjIterOfExpected hfin)^[k] h₁) ((M.conjIterOfExpected hfin)^[k] h₂) ≤
          lam ^ k * dist h₁ h₂ := by
  obtain ⟨n, lam, hn_pos, hlam_pos, hlam_lt, hpow⟩ :=
    M.exists_eventual_contraction_discountPower_of_expected hfin hunif
  refine ⟨n, lam, hn_pos, hlam_pos, hlam_lt, fun k hk h₁ h₂ ↦ ?_⟩
  have hhalf : ∀ a b : M.ConjugateFn, ∀ s : M.StateSpace,
      ((M.conjIterOfExpected hfin)^[k] a) s - ((M.conjIterOfExpected hfin)^[k] b) s ≤
        lam ^ k * dist a b := fun a b s ↦ by
    have ha_le : ∀ s', a.toExtConjugateFn s' ≤
        (b.toExtConjugateFn.addConst (dist a b) dist_nonneg) s' := fun s' ↦ by
      have := (le_abs_self (a s' - b s')).trans
        (M.abs_extConj_sub_le_extConjDist a.toExtConjugateFn b.toExtConjugateFn s')
      change _ ≤ b s' + M.extConjDist a.toExtConjugateFn b.toExtConjugateFn; linarith
    have heq_a := congrFun (congrArg (fun f : M.ExtConjugateFn ↦ (f : M.StateSpace → ℝ))
      (M.extConjIterStep_iterate_toExtConjugateFn hfin a k)) s
    linarith [M.extConjIterStep_iterate_mono hfin ha_le k s,
      M.conjIter_iterate_addConst_le_of_expected hfin b (dist_nonneg (x := a) (y := b)) k s,
      mul_le_mul_of_nonneg_left (hpow 1 s.2.1 s.2.2 k hk) (dist_nonneg (x := a) (y := b)), heq_a]
  exact ciSup_le fun s ↦ abs_sub_le_iff.mpr ⟨hhalf h₁ h₂ s, dist_comm h₁ h₂ ▸ hhalf h₂ h₁ s⟩

/-- `T̃^n` is a contraction on `(ℋ, d)` for sufficiently large `n`. -/
theorem contractingWith_conjIter_iterate (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) :
    ∃ (n : ℕ) (K : ℝ≥0), 0 < n ∧ K < 1 ∧
      ContractingWith K ((M.conjIterOfExpected hfin)^[n]) := by
  obtain ⟨n, lam, hn_pos, hlam_pos, hlam_lt, hdist⟩ := M.dist_conjIter_iterate_le hfin hunif
  let Knn : ℝ≥0 := ⟨lam ^ n, pow_nonneg hlam_pos.le n⟩
  have hK_lt : Knn < 1 := NNReal.coe_lt_one.mp (pow_lt_one₀ hlam_pos.le hlam_lt hn_pos.ne')
  refine ⟨n, Knn, hn_pos, hK_lt, hK_lt, fun h₁ h₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal
      (dist ((M.conjIterOfExpected hfin)^[n] h₁) ((M.conjIterOfExpected hfin)^[n] h₂)) ≤
    ENNReal.ofReal (lam ^ n) * ENNReal.ofReal (dist h₁ h₂)
  rw [← ENNReal.ofReal_mul (pow_nonneg hlam_pos.le n)]
  exact ENNReal.ofReal_le_ofReal (hdist n le_rfl h₁ h₂)

/-- Unique fixed point `h* ∈ ℋ` of `T̃`. -/
noncomputable def optimalConj (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) : M.ConjugateFn :=
  let _ := M.instNonemptyConjugateFn
  let h := M.contractingWith_conjIter_iterate hfin hunif
  h.choose_spec.choose_spec.2.2.fixedPoint ((M.conjIterOfExpected hfin)^[h.choose])

lemma optimalConj_fixedPoint (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump) :
    M.conjIterOfExpected hfin (M.optimalConj hfin hunif) = M.optimalConj hfin hunif :=
  let _ := M.instNonemptyConjugateFn
  (M.contractingWith_conjIter_iterate hfin hunif).choose_spec.choose_spec.2.2
    |>.isFixedPt_fixedPoint_iterate

lemma unique_conjIter_fixedPoint (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    {h : M.ConjugateFn} (hh : M.conjIterOfExpected hfin h = h) :
    h = M.optimalConj hfin hunif := by
  let _ := M.instNonemptyConjugateFn
  have hcw := (M.contractingWith_conjIter_iterate hfin hunif).choose_spec.choose_spec.2.2
  simpa [optimalConj, ((show Function.IsFixedPt (M.conjIterOfExpected hfin) h from
    hh).iterate _).eq] using hcw.dist_le_of_fixedPoint h hcw.fixedPoint_isFixedPt

/-- **Unique optimal policy `c* ∈ 𝒞`** under `ExpectedMonotoneAssump` (Theorem 2.1(1)). -/
@[expose] noncomputable def optimalPolicyOfExpected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) : M.CandidatePolicy :=
  M.fromConjugate (M.optimalConj hfin hunif)

/-- **Unique optimal policy `c* ∈ 𝒞`** (Theorem 2.1(1)). -/
@[expose] noncomputable def optimalPolicy (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) : M.CandidatePolicy :=
  M.optimalPolicyOfExpected hfin.toExpectedMonotoneAssump hunif

/-- Fixed-point property `T c* = c*` under `ExpectedMonotoneAssump` (Theorem 2.1(1)). -/
theorem optimalPolicy_fixedPoint_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) :
    M.timeIterOfExpected hfin (M.optimalPolicyOfExpected hfin hunif) =
      M.optimalPolicyOfExpected hfin hunif := by
  rw [optimalPolicyOfExpected, ← M.fromConjugate_conjIter hfin, M.optimalConj_fixedPoint hfin hunif]

/-- Fixed-point property `T c* = c*` of the optimal policy (Theorem 2.1(1)). -/
theorem optimalPolicy_fixedPoint (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) :
    M.timeIter hfin (M.optimalPolicy hfin hunif) = M.optimalPolicy hfin hunif :=
  M.optimalPolicy_fixedPoint_of_expected hfin.toExpectedMonotoneAssump hunif

/-- Uniqueness of the fixed point of `T` in `𝒞` under `ExpectedMonotoneAssump` (Theorem 2.1(1)). -/
theorem unique_timeIter_fixedPoint_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) {c : M.CandidatePolicy}
    (hc : M.timeIterOfExpected hfin c = c) : c = M.optimalPolicyOfExpected hfin hunif := by
  have hconj : M.conjIterOfExpected hfin (M.toConjugate c) = M.toConjugate c := by
    rw [M.conjIter_toConjugate_of_expected hfin c, hc]
  rw [← M.fromConjugate_toConjugate c,
    M.unique_conjIter_fixedPoint hfin hunif hconj, optimalPolicyOfExpected]

/-- Uniqueness of the fixed point of `T` in `𝒞` (Theorem 2.1(1)). -/
theorem unique_timeIter_fixedPoint (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {c : M.CandidatePolicy} (hc : M.timeIter hfin c = c) :
    c = M.optimalPolicy hfin hunif :=
  M.unique_timeIter_fixedPoint_of_expected hfin.toExpectedMonotoneAssump hunif hc

/-- Euler equation `M.EulerCondition c*` under `ExpectedMonotoneAssump` (Theorem 2.1(1)). -/
theorem optimalPolicy_euler_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) :
    M.EulerCondition (M.optimalPolicyOfExpected hfin hunif) := fun s ↦ by
  have hfix : M.timeIterRaw (M.optimalPolicyOfExpected hfin hunif) s =
      M.optimalPolicyOfExpected hfin hunif s :=
    congrArg (fun c : M.CandidatePolicy ↦ c s) (M.optimalPolicy_fixedPoint_of_expected hfin hunif)
  simpa [hfix] using
    (M.timeIterRaw_spec_of_expected hfin (M.optimalPolicyOfExpected hfin hunif) s).2.2

/-- Euler equation `M.EulerCondition c*` for the optimal policy (Theorem 2.1(1)). -/
theorem optimalPolicy_euler (hfin : M.FiniteExpectationAssump) (hunif : M.UniformSpectralAssump) :
    M.EulerCondition (M.optimalPolicy hfin hunif) :=
  M.optimalPolicy_euler_of_expected hfin.toExpectedMonotoneAssump hunif

/-- Every candidate policy satisfying `M.EulerCondition` equals `c*` (`ExpectedMonotoneAssump`). -/
theorem unique_euler_candidatePolicy_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) {c : M.CandidatePolicy} (heul : M.EulerCondition c) :
    c = M.optimalPolicyOfExpected hfin hunif :=
  M.unique_timeIter_fixedPoint_of_expected hfin hunif (by
    ext s; rw [M.timeIter_eq_iff_of_expected hfin c s (c s)]
    exact ⟨c.nonneg s, c.le_wealth s, heul s⟩)

/-- Every candidate policy `c ∈ 𝒞` satisfying the Euler equation equals `c*`. -/
theorem unique_euler_candidatePolicy (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {c : M.CandidatePolicy} (heul : M.EulerCondition c) :
    c = M.optimalPolicy hfin hunif :=
  M.unique_euler_candidatePolicy_of_expected hfin.toExpectedMonotoneAssump hunif heul

private lemma fromConjugate_conjIter_iterate (hfin : M.ExpectedMonotoneAssump)
    (c : M.CandidatePolicy) (k : ℕ) :
    M.fromConjugate ((M.conjIterOfExpected hfin)^[k] (M.toConjugate c)) =
      (M.timeIterOfExpected hfin)^[k] c := by
  induction k with
  | zero => exact M.fromConjugate_toConjugate c
  | succ k ih => simp only [Function.iterate_succ_apply', M.fromConjugate_conjIter, ih]

/-- **Metric convergence `ρ(T^k c, c*) → 0`** under `ExpectedMonotoneAssump` (Theorem 2.1(3)). -/
theorem tendsto_dist_timeIter_iterate_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (c : M.CandidatePolicy) :
    Tendsto (fun k : ℕ ↦
        dist ((M.timeIterOfExpected hfin)^[k] c) (M.optimalPolicyOfExpected hfin hunif))
      atTop (𝓝 0) := by
  obtain ⟨n, lam, _, hlam_pos, hlam_lt, hdist⟩ := M.dist_conjIter_iterate_le hfin hunif
  have hbound : ∀ᶠ k : ℕ in atTop,
      dist ((M.timeIterOfExpected hfin)^[k] c) (M.optimalPolicyOfExpected hfin hunif) ≤
        lam ^ k * dist (M.toConjugate c) (M.optimalConj hfin hunif) := by
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [← M.fromConjugate_conjIter_iterate hfin c k, optimalPolicyOfExpected, M.dist_fromConjugate]
    nth_rw 1 [← ((show Function.IsFixedPt (M.conjIterOfExpected hfin) (M.optimalConj hfin hunif)
      from M.optimalConj_fixedPoint hfin hunif).iterate k).eq]
    exact hdist k hk (M.toConjugate c) (M.optimalConj hfin hunif)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hbound (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt).mul_const
      (dist (M.toConjugate c) (M.optimalConj hfin hunif)))

theorem tendsto_dist_timeIter_iterate (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (c : M.CandidatePolicy) :
    Tendsto (fun k : ℕ ↦ dist ((M.timeIter hfin)^[k] c) (M.optimalPolicy hfin hunif))
      atTop (𝓝 0) :=
  M.tendsto_dist_timeIter_iterate_of_expected hfin.toExpectedMonotoneAssump hunif c

/-- **Global convergence `T^k c → c*` in `(𝒞, ρ)`** (`ExpectedMonotoneAssump`, Thm 2.1(3)). -/
theorem tendsto_timeIter_iterate_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (c : M.CandidatePolicy) :
    Tendsto (fun k : ℕ ↦ (M.timeIterOfExpected hfin)^[k] c) atTop
      (𝓝 (M.optimalPolicyOfExpected hfin hunif)) :=
  tendsto_iff_dist_tendsto_zero.mpr (M.tendsto_dist_timeIter_iterate_of_expected hfin hunif c)

theorem tendsto_timeIter_iterate (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (c : M.CandidatePolicy) :
    Tendsto (fun k : ℕ ↦ (M.timeIter hfin)^[k] c) atTop (𝓝 (M.optimalPolicy hfin hunif)) :=
  M.tendsto_timeIter_iterate_of_expected hfin.toExpectedMonotoneAssump hunif c

/-- Pointwise convergence `(T^k c)(s) → c*(s)` on `S` (`ExpectedMonotoneAssump`, Thm 2.1(3)). -/
theorem tendsto_timeIter_iterate_apply_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (c : M.CandidatePolicy) (s : M.StateSpace) :
    Tendsto (fun k : ℕ ↦ ((M.timeIterOfExpected hfin)^[k] c) s) atTop
      (𝓝 (M.optimalPolicyOfExpected hfin hunif s)) :=
  M.tendsto_apply_of_tendsto_candidatePolicy (M.tendsto_timeIter_iterate_of_expected hfin hunif c) s

theorem tendsto_timeIter_iterate_apply (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (c : M.CandidatePolicy) (s : M.StateSpace) :
    Tendsto (fun k : ℕ ↦ ((M.timeIter hfin)^[k] c) s) atTop (𝓝 (M.optimalPolicy hfin hunif s)) :=
  M.tendsto_timeIter_iterate_apply_of_expected hfin.toExpectedMonotoneAssump hunif c s

end ContractionAndConvergence

end SavingsModel

end Papers.arxiv_2603_08663

end
