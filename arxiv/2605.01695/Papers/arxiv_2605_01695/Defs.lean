module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.ODE.GlobalSolution

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Constructions

/-!
# Core Definitions and Well-Posedness for the Inertial Winfree Model

Foundational definitions, order parameters, vector fields, global Cauchy existence/uniqueness,
real-analyticity, and interval oscillation API for the first-order and second-order (inertial)
Winfree oscillator models.

## Main declarations

* `Papers.arxiv_2605_01695.orderParam`, `Papers.arxiv_2605_01695.partialOrderParam`:
  full and cluster order parameters $R(\Theta)$ and $R_{\mathcal{B}}(\Theta)$.
* `Papers.arxiv_2605_01695.winfreeField`, `Papers.arxiv_2605_01695.fieldBound`,
  `Papers.arxiv_2605_01695.partialFieldBound`, `Papers.arxiv_2605_01695.subsetSupNorm`:
  mean-field Winfree forcing $F_i(\Theta) = \nu_i - \kappa R(\Theta)\sin\theta_i$ and $\ell^\infty$
  bounds.
* `Papers.arxiv_2605_01695.IsInertialWinfreeSol`,
  `Papers.arxiv_2605_01695.IsFirstOrderWinfreeSol`: global solution predicates for the
  second-order inertial and first-order Winfree Cauchy problems.
* `Papers.arxiv_2605_01695.inertialWinfreeSol`,
  `Papers.arxiv_2605_01695.firstOrderWinfreeSol`: canonical global solutions constructed via
  `ODE.globalSolution`, together with uniqueness and real-analyticity on `ℝ`.
* `Papers.arxiv_2605_01695.HasOscillatorDeath`, `Papers.arxiv_2605_01695.setOsc`:
  asymptotic oscillator death predicate and interval oscillation functional.

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695v2`, Section 1.1 & Section 1.3):
  - Eqs. (2)–(3): `IsFirstOrderWinfreeSol`, `firstOrderWinfreeSol`.
  - Eqs. (4), (6): `IsInertialWinfreeSol`, `inertialWinfreeSol`.
  - Eq. (5): `orderParam`, `partialOrderParam`, `orderParam_eq_add_compl`.
  - Eqs. (10)–(12): `winfreeField`, `fieldBound`, `partialFieldBound`,
    `subsetSupNorm`.
  - Theorem 1.1(1): `HasOscillatorDeath`.
  - Lemma 4.1: `setOsc`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2605_01695

/-! ### 1. Order Parameters and Subset Supremum Norms -/

section OrderParameters

/-- The partial order parameter $R_{\mathcal{B}}(\Theta) = \frac{1}{N}\sum_{j \in \mathcal{B}}
(1 + \cos \theta_j)$ associated with a subset $\mathcal{B} \subseteq \mathrm{Fin}\, N$. -/
@[expose] noncomputable def partialOrderParam {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ j))

/-- The full Winfree order parameter $R(\Theta) = \frac{1}{N}\sum_{j=1}^N (1 + \cos \theta_j)$. -/
@[expose] noncomputable def orderParam {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  partialOrderParam Finset.univ θ

theorem partialOrderParam_def {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) :
    partialOrderParam ℬ θ = (1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ j)) := rfl

theorem orderParam_def {N : ℕ} (θ : Fin N → ℝ) :
    orderParam θ = (1 / (N : ℝ)) * ∑ j : Fin N, (1 + Real.cos (θ j)) := rfl

@[simp]
theorem partialOrderParam_univ {N : ℕ} (θ : Fin N → ℝ) :
    partialOrderParam Finset.univ θ = orderParam θ := rfl

@[simp]
theorem partialOrderParam_empty {N : ℕ} (θ : Fin N → ℝ) :
    partialOrderParam (∅ : Finset (Fin N)) θ = 0 := by
  simp [partialOrderParam]

theorem partialOrderParam_nonneg {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) :
    0 ≤ partialOrderParam ℬ θ := by
  rw [partialOrderParam_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  linarith [Real.neg_one_le_cos (θ j)]

theorem orderParam_nonneg {N : ℕ} (θ : Fin N → ℝ) : 0 ≤ orderParam θ :=
  partialOrderParam_nonneg Finset.univ θ

theorem partialOrderParam_le {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) :
    partialOrderParam ℬ θ ≤ 2 * (ℬ.card : ℝ) / (N : ℝ) := by
  rw [partialOrderParam_def]
  have hsum : ∑ j ∈ ℬ, (1 + Real.cos (θ j)) ≤ 2 * (ℬ.card : ℝ) := by
    calc ∑ j ∈ ℬ, (1 + Real.cos (θ j))
        ≤ ∑ _j ∈ ℬ, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by linarith [Real.cos_le_one (θ j)]
      _ = 2 * (ℬ.card : ℝ) := by simp [mul_comm]
  calc (1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ j))
      ≤ (1 / (N : ℝ)) * (2 * (ℬ.card : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (ℬ.card : ℝ) / (N : ℝ) := by ring

theorem partialOrderParam_mono {N : ℕ} {𝒜 ℬ : Finset (Fin N)} (hsub : 𝒜 ⊆ ℬ)
    (θ : Fin N → ℝ) : partialOrderParam 𝒜 θ ≤ partialOrderParam ℬ θ := by
  rw [partialOrderParam_def, partialOrderParam_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ ?_)
    (by positivity)
  linarith [Real.neg_one_le_cos (θ j)]

theorem partialOrderParam_le_orderParam {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) :
    partialOrderParam ℬ θ ≤ orderParam θ :=
  partialOrderParam_mono (Finset.subset_univ ℬ) θ

theorem orderParam_le_two {N : ℕ} (θ : Fin N → ℝ) : orderParam θ ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; simp [orderParam]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc orderParam θ ≤ 2 * ((Finset.univ : Finset (Fin N)).card : ℝ) / (N : ℝ) :=
          partialOrderParam_le Finset.univ θ
      _ = 2 := by simp only [Finset.card_univ, Fintype.card_fin]; field_simp [hN_pos.ne']

/-- Decomposition $R(\Theta) = R_{\mathcal{B}}(\Theta) + R_{[N]\setminus\mathcal{B}}(\Theta)$. -/
theorem orderParam_eq_add_compl {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) :
    orderParam θ = partialOrderParam ℬ θ + partialOrderParam ℬᶜ θ := by
  simp only [orderParam_def, partialOrderParam_def, ← mul_add]
  congr 1
  exact (Finset.sum_add_sum_compl ℬ (fun j ↦ 1 + Real.cos (θ j))).symm

theorem abs_partialOrderParam_sub_le {N : ℕ} (ℬ : Finset (Fin N)) (θ₁ θ₂ : Fin N → ℝ) :
    |partialOrderParam ℬ θ₁ - partialOrderParam ℬ θ₂| ≤
      ((ℬ.card : ℝ) / (N : ℝ)) * ‖θ₁ - θ₂‖ := by
  rw [partialOrderParam_def, partialOrderParam_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  have hsum : |∑ j ∈ ℬ, (1 + Real.cos (θ₁ j)) - ∑ j ∈ ℬ, (1 + Real.cos (θ₂ j))| ≤
      (ℬ.card : ℝ) * ‖θ₁ - θ₂‖ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ ℬ, ((1 + Real.cos (θ₁ j)) - (1 + Real.cos (θ₂ j)))|
        ≤ ∑ j ∈ ℬ, |(1 + Real.cos (θ₁ j)) - (1 + Real.cos (θ₂ j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ ℬ, ‖θ₁ - θ₂‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hcos := Real.abs_cos_sub_cos_le (θ₁ j) (θ₂ j)
          have hj : |θ₁ j - θ₂ j| ≤ ‖θ₁ - θ₂‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) j
          have hsub_cos : (1 + Real.cos (θ₁ j)) - (1 + Real.cos (θ₂ j)) =
              Real.cos (θ₁ j) - Real.cos (θ₂ j) := by ring
          rw [hsub_cos]
          exact hcos.trans hj
      _ = (ℬ.card : ℝ) * ‖θ₁ - θ₂‖ := by simp only [Finset.sum_const, nsmul_eq_mul]
  calc (1 / (N : ℝ)) * |∑ j ∈ ℬ, (1 + Real.cos (θ₁ j)) - ∑ j ∈ ℬ, (1 + Real.cos (θ₂ j))|
      ≤ (1 / (N : ℝ)) * ((ℬ.card : ℝ) * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((ℬ.card : ℝ) / (N : ℝ)) * ‖θ₁ - θ₂‖ := by ring

theorem abs_orderParam_sub_le {N : ℕ} (θ₁ θ₂ : Fin N → ℝ) :
    |orderParam θ₁ - orderParam θ₂| ≤ ‖θ₁ - θ₂‖ := by
  by_cases hN : N = 0
  · subst hN; simp [orderParam]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    simpa [div_self hN_pos.ne'] using abs_partialOrderParam_sub_le Finset.univ θ₁ θ₂

theorem hasDerivAt_partialOrderParam {N : ℕ} (ℬ : Finset (Fin N)) {θ : ℝ → Fin N → ℝ}
    {θ' : Fin N → ℝ} {t : ℝ} (hθ : ∀ j ∈ ℬ, HasDerivAt (fun s ↦ θ s j) (θ' j) t) :
    HasDerivAt (fun s ↦ partialOrderParam ℬ (θ s))
      (-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ t j) * θ' j) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j ∈ ℬ, (1 + Real.cos (θ s j)))
      (∑ j ∈ ℬ, (-Real.sin (θ t j) * θ' j)) t := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    exact ((Real.hasDerivAt_cos (θ t j)).comp t (hθ j hj)).const_add 1
  convert hsum.const_mul (1 / (N : ℝ)) using 1
  · ext s; simp only [partialOrderParam_def, one_div]
  · simp only [neg_mul, Finset.sum_neg_distrib]; ring

theorem hasDerivAt_orderParam {N : ℕ} {θ : ℝ → Fin N → ℝ} {θ' : Fin N → ℝ} {t : ℝ}
    (hθ : ∀ j : Fin N, HasDerivAt (fun s ↦ θ s j) (θ' j) t) :
    HasDerivAt (fun s ↦ orderParam (θ s))
      (-(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * θ' j) t :=
  hasDerivAt_partialOrderParam Finset.univ fun j _ ↦ hθ j

/-- The subset $\ell^\infty$ norm $\|\Theta_{\mathcal{B}}\|_\infty = \max_{i \in \mathcal{B}}
|\theta_i|$ (defined to be `0` when $\mathcal{B} = \emptyset$). -/
@[expose] noncomputable def subsetSupNorm {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) : ℝ :=
  if h : ℬ.Nonempty then ℬ.sup' h (fun i ↦ |θ i|) else 0

theorem subsetSupNorm_nonneg {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) :
    0 ≤ subsetSupNorm ℬ θ := by
  dsimp [subsetSupNorm]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg (θ i)) (Finset.le_sup' (fun j ↦ |θ j|) hi)
  · exact le_rfl

theorem abs_le_subsetSupNorm {N : ℕ} {ℬ : Finset (Fin N)} {θ : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ ℬ) : |θ i| ≤ subsetSupNorm ℬ θ := by
  have hne : ℬ.Nonempty := ⟨i, hi⟩
  simp only [subsetSupNorm, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ |θ j|) hi

theorem subsetSupNorm_le_norm {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) :
    subsetSupNorm ℬ θ ≤ ‖θ‖ := by
  dsimp [subsetSupNorm]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    intro i _
    simpa [Real.norm_eq_abs] using norm_le_pi_norm θ i
  · exact norm_nonneg θ

theorem subsetSupNorm_univ {N : ℕ} (θ : Fin N → ℝ) :
    subsetSupNorm Finset.univ θ = ‖θ‖ := by
  refine le_antisymm (subsetSupNorm_le_norm Finset.univ θ) ?_
  rw [pi_norm_le_iff_of_nonneg (subsetSupNorm_nonneg Finset.univ θ)]
  intro i
  simpa [Real.norm_eq_abs] using abs_le_subsetSupNorm (Finset.mem_univ i)

end OrderParameters

/-! ### 2. Winfree Vector Field, Global Solutions, and Regularity -/

section WinfreeDynamics

/-- The Winfree mean-field vector field $F_i(\Theta) = \nu_i - \kappa R(\Theta)\sin \theta_i$. -/
@[expose] noncomputable def winfreeField {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i ↦ ν i - κ * orderParam θ * Real.sin (θ i)

theorem winfreeField_apply {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    winfreeField ν κ θ i = ν i - κ * orderParam θ * Real.sin (θ i) := rfl

@[fun_prop]
theorem continuous_winfreeField {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) :
    Continuous (winfreeField ν κ) := by
  refine continuous_pi fun i ↦ ?_
  unfold winfreeField orderParam partialOrderParam
  fun_prop

/-- The uniform $\ell^\infty$ bound $M_F = \|\mathcal{V}\|_\infty + 2\kappa$. -/
@[expose] noncomputable def fieldBound {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) : ℝ :=
  ‖ν‖ + 2 * κ

/-- The cluster $\ell^\infty$ bound $M_{F,\mathcal{B}} = \|\mathcal{V}_{\mathcal{B}}\|_\infty +
2\kappa$. -/
@[expose] noncomputable def partialFieldBound {N : ℕ} (ℬ : Finset (Fin N)) (ν : Fin N → ℝ)
    (κ : ℝ) : ℝ :=
  subsetSupNorm ℬ ν + 2 * κ

theorem fieldBound_def {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) :
    fieldBound ν κ = ‖ν‖ + 2 * κ := rfl

theorem partialFieldBound_def {N : ℕ} (ℬ : Finset (Fin N)) (ν : Fin N → ℝ) (κ : ℝ) :
    partialFieldBound ℬ ν κ = subsetSupNorm ℬ ν + 2 * κ := rfl

theorem fieldBound_nonneg {N : ℕ} (ν : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ fieldBound ν κ := by
  dsimp [fieldBound]; positivity

theorem partialFieldBound_nonneg {N : ℕ} (ℬ : Finset (Fin N)) (ν : Fin N → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) : 0 ≤ partialFieldBound ℬ ν κ := by
  have := subsetSupNorm_nonneg ℬ ν
  dsimp [partialFieldBound]; positivity

theorem partialFieldBound_le_fieldBound {N : ℕ} (ℬ : Finset (Fin N)) (ν : Fin N → ℝ) (κ : ℝ) :
    partialFieldBound ℬ ν κ ≤ fieldBound ν κ := by
  dsimp [partialFieldBound, fieldBound]
  linarith [subsetSupNorm_le_norm ℬ ν]

theorem abs_winfreeField_apply_le {N : ℕ} (ν : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (θ : Fin N → ℝ) (i : Fin N) :
    |winfreeField ν κ θ i| ≤ |ν i| + 2 * κ := by
  rw [winfreeField_apply]
  have h1 : |κ * orderParam θ * Real.sin (θ i)| ≤ 2 * κ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (orderParam_nonneg θ)]
    have hR := orderParam_le_two θ
    have hsin := Real.abs_sin_le_one (θ i)
    calc κ * orderParam θ * |Real.sin (θ i)| ≤ κ * 2 * 1 := by gcongr
      _ = 2 * κ := by ring
  linarith [abs_sub (ν i) (κ * orderParam θ * Real.sin (θ i))]

theorem norm_winfreeField_le {N : ℕ} (ν : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (θ : Fin N → ℝ) :
    ‖winfreeField ν κ θ‖ ≤ fieldBound ν κ := by
  rw [pi_norm_le_iff_of_nonneg (fieldBound_nonneg ν hκ)]
  intro i
  rw [Real.norm_eq_abs]
  have hi : |ν i| ≤ ‖ν‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ν i
  have h1 := abs_winfreeField_apply_le ν hκ θ i
  dsimp [fieldBound]
  linarith

theorem norm_winfreeField_sub_le {N : ℕ} (ν : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (θ₁ θ₂ : Fin N → ℝ) :
    ‖winfreeField ν κ θ₁ - winfreeField ν κ θ₂‖ ≤ 3 * κ * ‖θ₁ - θ₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, winfreeField_apply, winfreeField_apply]
  have hdiff : (ν i - κ * orderParam θ₁ * Real.sin (θ₁ i)) -
      (ν i - κ * orderParam θ₂ * Real.sin (θ₂ i)) =
      -(κ * ((orderParam θ₁ - orderParam θ₂) * Real.sin (θ₁ i) +
        orderParam θ₂ * (Real.sin (θ₁ i) - Real.sin (θ₂ i)))) := by ring
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hκ]
  have hR1 : |orderParam θ₁ - orderParam θ₂| ≤ ‖θ₁ - θ₂‖ := abs_orderParam_sub_le θ₁ θ₂
  have hR2 : |orderParam θ₂| ≤ 2 := by
    rw [abs_of_nonneg (orderParam_nonneg θ₂)]; exact orderParam_le_two θ₂
  have hs1 : |Real.sin (θ₁ i)| ≤ 1 := Real.abs_sin_le_one (θ₁ i)
  have hs2 : |Real.sin (θ₁ i) - Real.sin (θ₂ i)| ≤ ‖θ₁ - θ₂‖ := by
    have hj : |θ₁ i - θ₂ i| ≤ ‖θ₁ - θ₂‖ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) i
    exact (Real.abs_sin_sub_sin_le (θ₁ i) (θ₂ i)).trans hj
  have htri : |(orderParam θ₁ - orderParam θ₂) * Real.sin (θ₁ i) +
      orderParam θ₂ * (Real.sin (θ₁ i) - Real.sin (θ₂ i))| ≤ 3 * ‖θ₁ - θ₂‖ := by
    calc |(orderParam θ₁ - orderParam θ₂) * Real.sin (θ₁ i) +
          orderParam θ₂ * (Real.sin (θ₁ i) - Real.sin (θ₂ i))|
        ≤ |(orderParam θ₁ - orderParam θ₂) * Real.sin (θ₁ i)| +
          |orderParam θ₂ * (Real.sin (θ₁ i) - Real.sin (θ₂ i))| := abs_add_le _ _
      _ = |orderParam θ₁ - orderParam θ₂| * |Real.sin (θ₁ i)| +
          |orderParam θ₂| * |Real.sin (θ₁ i) - Real.sin (θ₂ i)| := by rw [abs_mul, abs_mul]
      _ ≤ ‖θ₁ - θ₂‖ * 1 + 2 * ‖θ₁ - θ₂‖ :=
          add_le_add
            ((mul_le_mul_of_nonneg_right hR1 (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hs1 (norm_nonneg _)))
            ((mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_right hR2 (norm_nonneg _)))
      _ = 3 * ‖θ₁ - θ₂‖ := by ring
  calc κ * |(orderParam θ₁ - orderParam θ₂) * Real.sin (θ₁ i) +
        orderParam θ₂ * (Real.sin (θ₁ i) - Real.sin (θ₂ i))|
      ≤ κ * (3 * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left htri hκ
    _ = 3 * κ * ‖θ₁ - θ₂‖ := by ring

theorem lipschitzWith_winfreeField {N : ℕ} (ν : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    LipschitzWith (3 * κ.toNNReal) (winfreeField ν κ) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal κ hκ]
  exact norm_winfreeField_sub_le ν hκ θ₁ θ₂

/-- Predicate asserting that `θ : ℝ → Fin N → ℝ` is a global solution on `ℝ` to the first-order
Winfree system $\dot{\theta}_i = \nu_i - \kappa R(\Theta)\sin\theta_i$ with initial position
$\theta(0) = \theta_0$. -/
@[expose] def IsFirstOrderWinfreeSol {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ₀ : Fin N → ℝ)
    (θ : ℝ → Fin N → ℝ) : Prop :=
  θ 0 = θ₀ ∧ ∀ t : ℝ, HasDerivAt θ (winfreeField ν κ (θ t)) t

/-- Predicate asserting that `θ : ℝ → Fin N → ℝ` is a global solution on `ℝ` to the second-order
inertial Winfree system $m\ddot{\theta}_i + \dot{\theta}_i = \nu_i - \kappa R(\Theta)\sin\theta_i$
with initial data $(\theta(0), \dot{\theta}(0)) = (\theta_0, \omega_0)$. -/
@[expose] def IsInertialWinfreeSol {N : ℕ} (ν : Fin N → ℝ) (κ m : ℝ) (θ₀ ω₀ : Fin N → ℝ)
    (θ : ℝ → Fin N → ℝ) : Prop :=
  θ 0 = θ₀ ∧ deriv θ 0 = ω₀ ∧
    ∀ t : ℝ, HasDerivAt θ (deriv θ t) t ∧
      HasDerivAt (deriv θ) (m⁻¹ • (winfreeField ν κ (θ t) - deriv θ t)) t

/-- Phase-space vector field on `(Fin N → ℝ) × (Fin N → ℝ)` for the first-order reformulation of
the inertial Winfree model with inertia `m > 0`. -/
@[expose] noncomputable def inertialPhaseField {N : ℕ} (ν : Fin N → ℝ) (κ m : ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (z.2, m⁻¹ • (winfreeField ν κ z.1 - z.2))

theorem lipschitzWith_inertialPhaseField {N : ℕ} (ν : Fin N → ℝ) {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m) :
    LipschitzWith (1 + m⁻¹.toNNReal * (3 * κ.toNNReal + 1))
      (inertialPhaseField ν κ m) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h1 : ‖(inertialPhaseField ν κ m z₁ - inertialPhaseField ν κ m z₂).1‖ ≤
      max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by
    simp [inertialPhaseField]
  have h2 : ‖(inertialPhaseField ν κ m z₁ - inertialPhaseField ν κ m z₂).2‖ ≤
      m⁻¹ * (3 * κ + 1) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by
    change ‖m⁻¹ • (winfreeField ν κ z₁.1 - z₁.2) - m⁻¹ • (winfreeField ν κ z₂.1 - z₂.2)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
    have hsub : winfreeField ν κ z₁.1 - z₁.2 - (winfreeField ν κ z₂.1 - z₂.2) =
        (winfreeField ν κ z₁.1 - winfreeField ν κ z₂.1) - (z₁.2 - z₂.2) := by abel
    rw [hsub]
    have htri := norm_sub_le (winfreeField ν κ z₁.1 - winfreeField ν κ z₂.1) (z₁.2 - z₂.2)
    have hF := norm_winfreeField_sub_le ν hκ z₁.1 z₂.1
    have hx : ‖z₁.1 - z₂.1‖ ≤ max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := le_max_left _ _
    have hy : ‖z₁.2 - z₂.2‖ ≤ max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := le_max_right _ _
    have hbound : ‖winfreeField ν κ z₁.1 - winfreeField ν κ z₂.1‖ + ‖z₁.2 - z₂.2‖ ≤
        (3 * κ + 1) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by nlinarith
    calc m⁻¹ * ‖(winfreeField ν κ z₁.1 - winfreeField ν κ z₂.1) - (z₁.2 - z₂.2)‖
        ≤ m⁻¹ * ((3 * κ + 1) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖) :=
          mul_le_mul_of_nonneg_left (htri.trans hbound) (inv_nonneg.mpr hm.le)
      _ = m⁻¹ * (3 * κ + 1) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by ring
  have hmax : max ‖(inertialPhaseField ν κ m z₁ - inertialPhaseField ν κ m z₂).1‖
      ‖(inertialPhaseField ν κ m z₁ - inertialPhaseField ν κ m z₂).2‖ ≤
      (1 + m⁻¹ * (3 * κ + 1)) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by
    have hmax_nn : 0 ≤ max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    have hc_pos : 0 < m⁻¹ * (3 * κ + 1) := by positivity
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_one, Real.coe_toNNReal m⁻¹ (inv_nonneg.mpr hm.le),
    Real.coe_toNNReal κ hκ]
  exact hmax

/-- Canonical global solution to the first-order Winfree model constructed via
`ODE.globalSolution`. -/
noncomputable def firstOrderWinfreeSol {N : ℕ} (ν : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (θ₀ : Fin N → ℝ) : ℝ → Fin N → ℝ :=
  ODE.globalSolution (winfreeField ν κ) (lipschitzWith_winfreeField ν hκ) θ₀

theorem isFirstOrderWinfreeSol_firstOrderWinfreeSol {N : ℕ} (ν : Fin N → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (θ₀ : Fin N → ℝ) :
    IsFirstOrderWinfreeSol ν κ θ₀ (firstOrderWinfreeSol ν hκ θ₀) :=
  ⟨ODE.globalSolution_zero _ _ _, fun t ↦ ODE.hasDerivAt_globalSolution _ _ _ t⟩

theorem eq_firstOrderWinfreeSol {N : ℕ} {ν : Fin N → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {θ₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsFirstOrderWinfreeSol ν κ θ₀ θ) :
    θ = firstOrderWinfreeSol ν hκ θ₀ := by
  have heq := ODE.eq_globalSolution (winfreeField ν κ) (lipschitzWith_winfreeField ν hκ) hθ.2
  rwa [hθ.1] at heq

/-- Canonical global solution to the second-order inertial Winfree model constructed via
`ODE.globalSolution` on phase space. -/
noncomputable def inertialWinfreeSol {N : ℕ} (ν : Fin N → ℝ) {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m)
    (θ₀ ω₀ : Fin N → ℝ) : ℝ → Fin N → ℝ :=
  fun t ↦ (ODE.globalSolution (inertialPhaseField ν κ m)
    (lipschitzWith_inertialPhaseField ν hκ hm) (θ₀, ω₀) t).1

theorem isInertialWinfreeSol_inertialWinfreeSol {N : ℕ} (ν : Fin N → ℝ) {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m) (θ₀ ω₀ : Fin N → ℝ) :
    IsInertialWinfreeSol ν κ m θ₀ ω₀ (inertialWinfreeSol ν hκ hm θ₀ ω₀) := by
  let z := ODE.globalSolution (inertialPhaseField ν κ m)
    (lipschitzWith_inertialPhaseField ν hκ hm) (θ₀, ω₀)
  have hz_zero : z 0 = (θ₀, ω₀) := ODE.globalSolution_zero _ _ _
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (inertialPhaseField ν κ m (z t)) t :=
    ODE.hasDerivAt_globalSolution _ _ _
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (z s).1) (z t).2 t := fun t ↦
    (hz_deriv t).fst
  have hderiv1 : deriv (fun s ↦ (z s).1) = fun t ↦ (z t).2 :=
    funext fun t ↦ (h1 t).deriv
  change (z 0).1 = θ₀ ∧ deriv (fun s ↦ (z s).1) 0 = ω₀ ∧
    ∀ t : ℝ, HasDerivAt (fun s ↦ (z s).1) (deriv (fun s ↦ (z s).1) t) t ∧
      HasDerivAt (deriv (fun s ↦ (z s).1))
        (m⁻¹ • (winfreeField ν κ (z t).1 - deriv (fun s ↦ (z s).1) t)) t
  refine ⟨congr_arg Prod.fst hz_zero, ?_, fun t ↦ ?_⟩
  · rw [hderiv1]
    exact congr_arg Prod.snd hz_zero
  · rw [hderiv1]
    exact ⟨h1 t, (hz_deriv t).snd⟩

theorem eq_inertialWinfreeSol {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) :
    θ = inertialWinfreeSol ν hκ hm θ₀ ω₀ := by
  let γ : ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun t ↦ (θ t, deriv θ t)
  have hγ : ∀ t : ℝ, HasDerivAt γ (inertialPhaseField ν κ m (γ t)) t := fun t ↦
    (hθ.2.2 t).1.prodMk (hθ.2.2 t).2
  have heq := ODE.eq_globalSolution (inertialPhaseField ν κ m)
    (lipschitzWith_inertialPhaseField ν hκ hm) hγ
  have hγ0 : γ 0 = (θ₀, ω₀) := Prod.ext hθ.1 hθ.2.1
  rw [hγ0] at heq
  exact funext fun t ↦ congr_arg Prod.fst (congr_fun heq t)

/-- Componentwise derivative identities for an inertial Winfree solution. -/
theorem IsInertialWinfreeSol.hasDerivAt_coord {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ}
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ θ s i) (deriv θ t i) t ∧
      HasDerivAt (fun s ↦ deriv θ s i)
        (m⁻¹ * (ν i - κ * orderParam (θ t) * Real.sin (θ t i) - deriv θ t i)) t := by
  refine ⟨?_, ?_⟩
  · exact (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hθ.2.2 t).1
  · exact (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hθ.2.2 t).2

/-- Real-analyticity of `winfreeField` on `Fin N → ℝ`. -/
theorem analyticOnNhd_winfreeField {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) :
    AnalyticOnNhd ℝ (winfreeField ν κ) Set.univ := by
  intro θ _
  refine AnalyticAt.pi fun i ↦ ?_
  have hcos : ∀ j : Fin N, AnalyticAt ℝ (fun x : Fin N → ℝ ↦ 1 + Real.cos (x j)) θ := fun j ↦
    analyticAt_const.add
      (Real.analyticAt_cos.comp ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt θ))
  have hR : AnalyticAt ℝ orderParam θ :=
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ ↦ hcos j)
  have hsin : AnalyticAt ℝ (fun x : Fin N → ℝ ↦ Real.sin (x i)) θ :=
    Real.analyticAt_sin.comp ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt θ)
  exact analyticAt_const.sub ((analyticAt_const.mul hR).mul hsin)

/-- Real-analyticity of `inertialPhaseField` on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
theorem analyticOnNhd_inertialPhaseField {N : ℕ} (ν : Fin N → ℝ) (κ m : ℝ) :
    AnalyticOnNhd ℝ (inertialPhaseField ν κ m) Set.univ := by
  intro z _
  have hf : AnalyticAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ winfreeField ν κ w.1) z :=
    (analyticOnNhd_winfreeField ν κ z.1 (Set.mem_univ _)).comp
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).analyticAt z)
  have h2 : AnalyticAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦
      m⁻¹ • (winfreeField ν κ w.1 - w.2)) z :=
    (analyticAt_const (v := m⁻¹)).smul
      (hf.sub ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).analyticAt z))
  exact ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).analyticAt z).prod h2

/-- Every global solution to the inertial Winfree model is real-analytic (and hence smooth) on
every compact interval `[a, b]`. -/
theorem IsInertialWinfreeSol.analyticOnNhd_Ioo {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ}
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    (a b : ℝ) :
    AnalyticOnNhd ℝ θ (Set.Ioo a b) := by
  let γ : ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun t ↦ (θ t, deriv θ t)
  have hγ_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt γ (inertialPhaseField ν κ m (γ t)) (Set.Icc a b) t := fun t _ ↦
    HasDerivAt.hasDerivWithinAt ((hθ.2.2 t).1.prodMk (hθ.2.2 t).2)
  have hγ_an := ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc hγ_deriv
    (fun t _ ↦ analyticOnNhd_inertialPhaseField ν κ m (γ t) (Set.mem_univ _))
  intro t ht
  exact ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).analyticAt (γ t)).comp (hγ_an t ht)

end WinfreeDynamics

/-! ### 3. Oscillator Death and Interval Oscillation -/

section OscillatorDeathAndOscillation

/-- **Asymptotic oscillator death**: every oscillator phase $\theta_i(t)$ converges to a finite
limit $\theta_i^\infty$ and every instantaneous frequency $\dot{\theta}_i(t)$ converges to $0$ as
$t \to +\infty$. -/
@[expose] def HasOscillatorDeath {N : ℕ} (θ : ℝ → Fin N → ℝ) : Prop :=
  ∃ θInf : Fin N → ℝ, ∀ i : Fin N,
    Tendsto (fun t ↦ θ t i) atTop (𝓝 (θInf i)) ∧
      Tendsto (fun t ↦ deriv θ t i) atTop (𝓝 0)

theorem hasOscillatorDeath_def {N : ℕ} (θ : ℝ → Fin N → ℝ) :
    HasOscillatorDeath θ = ∃ θInf : Fin N → ℝ, ∀ i : Fin N,
      Tendsto (fun t ↦ θ t i) atTop (𝓝 (θInf i)) ∧
        Tendsto (fun t ↦ deriv θ t i) atTop (𝓝 0) := rfl

/-- Oscillation $\mathrm{osc}_I f = \sup_{t \in I} f(t) - \inf_{t \in I} f(t)$ on a set
`I : Set ℝ`. -/
@[expose] noncomputable def setOsc (I : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup (f '' I) - sInf (f '' I)

theorem setOsc_def (I : Set ℝ) (f : ℝ → ℝ) :
    setOsc I f = sSup (f '' I) - sInf (f '' I) := rfl

theorem setOsc_le_of_mem_Icc {I : Set ℝ} (hI : I.Nonempty) {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ I, f t ∈ Set.Icc a b) :
    setOsc I f ≤ b - a := by
  have him : (f '' I).Nonempty := hI.image f
  have hsup : sSup (f '' I) ≤ b := csSup_le him fun y hy ↦ by
    rcases hy with ⟨t, ht, rfl⟩; exact (hf t ht).2
  have hinf : a ≤ sInf (f '' I) := le_csInf him fun y hy ↦ by
    rcases hy with ⟨t, ht, rfl⟩; exact (hf t ht).1
  rw [setOsc_def]; linarith

theorem setOsc_lt_of_mem_Ioo {I : Set ℝ} (hI : I.Nonempty) {f : ℝ → ℝ} {a b : ℝ}
    (hcomp : IsCompact (f '' I)) (hf : ∀ t ∈ I, f t ∈ Set.Ioo a b) :
    setOsc I f < b - a := by
  have him : (f '' I).Nonempty := hI.image f
  have hsup_mem := hcomp.sSup_mem him
  have hinf_mem := hcomp.sInf_mem him
  rcases hsup_mem with ⟨t₁, ht₁, h1⟩
  rcases hinf_mem with ⟨t₂, ht₂, h2⟩
  rw [setOsc_def, ← h1, ← h2]
  linarith [(hf t₁ ht₁).2, (hf t₂ ht₂).1]

theorem setOsc_nonneg {I : Set ℝ} (hI : I.Nonempty) {f : ℝ → ℝ} (hbdd : BddBelow (f '' I))
    (hbdd' : BddAbove (f '' I)) : 0 ≤ setOsc I f := by
  obtain ⟨t, ht⟩ := hI
  have hmem : f t ∈ f '' I := ⟨t, ht, rfl⟩
  rw [setOsc_def]
  linarith [le_csSup hbdd' hmem, csInf_le hbdd hmem]

/-- Sub-additivity of oscillation across two overlapping intervals `I₁` and `I₂` sharing a point
`t* ∈ I₁ ∩ I₂`. -/
theorem setOsc_union_le {I₁ I₂ : Set ℝ} {tStar : ℝ} (ht₁ : tStar ∈ I₁) (ht₂ : tStar ∈ I₂)
    {f : ℝ → ℝ} (hbdd1 : BddBelow (f '' I₁)) (hbdd1' : BddAbove (f '' I₁))
    (hbdd2 : BddBelow (f '' I₂)) (hbdd2' : BddAbove (f '' I₂)) :
    setOsc (I₁ ∪ I₂) f ≤ setOsc I₁ f + setOsc I₂ f := by
  have him : (f '' (I₁ ∪ I₂)).Nonempty := ⟨f tStar, Set.mem_image_of_mem f (Or.inl ht₁)⟩
  have hsup : sSup (f '' (I₁ ∪ I₂)) ≤ max (sSup (f '' I₁)) (sSup (f '' I₂)) := by
    rw [Set.image_union]
    exact csSup_le (by rwa [← Set.image_union]) fun y hy ↦ hy.elim
      (fun h ↦ (le_csSup hbdd1' h).trans (le_max_left _ _))
      (fun h ↦ (le_csSup hbdd2' h).trans (le_max_right _ _))
  have hinf : min (sInf (f '' I₁)) (sInf (f '' I₂)) ≤ sInf (f '' (I₁ ∪ I₂)) := by
    rw [Set.image_union]
    exact le_csInf (by rwa [← Set.image_union]) fun y hy ↦ hy.elim
      (fun h ↦ (min_le_left _ _).trans (csInf_le hbdd1 h))
      (fun h ↦ (min_le_right _ _).trans (csInf_le hbdd2 h))
  have hp1 : sInf (f '' I₁) ≤ f tStar ∧ f tStar ≤ sSup (f '' I₁) :=
    ⟨csInf_le hbdd1 ⟨tStar, ht₁, rfl⟩, le_csSup hbdd1' ⟨tStar, ht₁, rfl⟩⟩
  have hp2 : sInf (f '' I₂) ≤ f tStar ∧ f tStar ≤ sSup (f '' I₂) :=
    ⟨csInf_le hbdd2 ⟨tStar, ht₂, rfl⟩, le_csSup hbdd2' ⟨tStar, ht₂, rfl⟩⟩
  rw [setOsc_def, setOsc_def, setOsc_def]
  have hmax : max (sSup (f '' I₁)) (sSup (f '' I₂)) - f tStar ≤
      (sSup (f '' I₁) - f tStar) + (sSup (f '' I₂) - f tStar) := by
    rcases le_total (sSup (f '' I₁)) (sSup (f '' I₂)) with h | h <;> simp [h] <;> linarith
  have hmin : f tStar - min (sInf (f '' I₁)) (sInf (f '' I₂)) ≤
      (f tStar - sInf (f '' I₁)) + (f tStar - sInf (f '' I₂)) := by
    rcases le_total (sInf (f '' I₁)) (sInf (f '' I₂)) with h | h <;> simp [h] <;> linarith
  linarith

end OscillatorDeathAndOscillation

end Papers.arxiv_2605_01695
