module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2605_05860.FacetDuality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Classical Russell Graph Measure Model and Boundary Behavior

This module formalizes the classical Russell graph measure (RGM) analysis from Section 3 of Hori
and Sekitani (`arXiv:2605.05860v1`):
- the RGM objective `rgmObjective`, gauge domain `IsRgmGauge`, normalization, and strict
  monotonicity in $(\bm{\theta}, -\bm{\phi})$;
- envelopment LP vs technology feasibility (`IsClassicalRgmLpFeasible`, `IsClassicalRgmFeasible`),
  optimality `IsClassicalRgmOptimal`, score $H(\bm{x}, \bm{y}; T)$ (`classicalRgmScore`), and
  strong efficiency of optimal projections;
- compactness-based attainment and `(minRM)` frontier reduction on $T_{\mathrm{VRS\text{-}TO}}$;
- boundary non-attainment when $y_r = 0$, and failure of `(SM)` under zero input projections.

## Main declarations

- `Papers.«arxiv-2605.05860».rgmObjective`, `Papers.«arxiv-2605.05860».IsRgmGauge`,
  `Papers.«arxiv-2605.05860».rgmObjective_lt_of_le_of_ne`.
- `Papers.«arxiv-2605.05860».IsClassicalRgmLpFeasible`,
  `Papers.«arxiv-2605.05860».IsClassicalRgmFeasible`,
  `Papers.«arxiv-2605.05860».exists_isClassicalRgmLpFeasible_iff`,
  `Papers.«arxiv-2605.05860».IsClassicalRgmOptimal`,
  `Papers.«arxiv-2605.05860».classicalRgmScore`.
- `Papers.«arxiv-2605.05860».IsClassicalRgmOptimal.hadamard_mem_strongEffFrontier`,
  `Papers.«arxiv-2605.05860».IsClassicalRgmOptimal.classicalRgmScore_eq_sInf_strongEffFrontier`,
  `Papers.«arxiv-2605.05860».exists_isClassicalRgmOptimal_of_posOrthant`,
  `Papers.«arxiv-2605.05860».isLeast_strongEffFrontier_classicalRgmScore`,
  `Papers.«arxiv-2605.05860».classicalRgmScore_eq_sInf_strongEffFrontier`,
  `Papers.«arxiv-2605.05860».not_exists_isClassicalRgmOptimal_of_output_zero`,
  `Papers.«arxiv-2605.05860».exists_vrsTradeOffPPS_not_isStronglyMonotoneEff_classicalRgmScore`.

## Source correspondence

- Section 3 (Russell Graph Measure DEA Model, program `(minRM)`): classical RGM definitions,
  frontier reductions, zero-output non-attainment, and `(SM)` failure.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_05860

/-! ### Russell graph measure objective and gauge domain -/

/-- The Russell graph measure objective function
$f(\theta, \phi) = \frac{1}{m + s} \left(\sum_{i=1}^m \theta_i + \sum_{r=1}^s \phi_r^{-1}\right)$.
-/
noncomputable def rgmObjective (m s : ℕ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : ℝ :=
  ((∑ i, theta i) + ∑ r, (phi r)⁻¹) / (m + s : ℝ)

/-- Definitional expansion of `rgmObjective`. -/
theorem rgmObjective_def (m s : ℕ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    rgmObjective m s theta phi = ((∑ i, theta i) + ∑ r, (phi r)⁻¹) / (m + s : ℝ) := by rfl

/-- The Russell graph measure gauge constraints $0 \le \theta_i \le 1$ and $1 \le \phi_r$. -/
def IsRgmGauge {m s : ℕ} (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r)

/-- Definitional expansion of `IsRgmGauge`. -/
theorem isRgmGauge_def {m s : ℕ} (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsRgmGauge theta phi = ((∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r)) := by rfl

@[simp, grind =]
theorem isRgmGauge_iff {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsRgmGauge theta phi ↔ (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r) := by rfl

/-- Input contraction factors in `IsRgmGauge` are nonnegative. -/
theorem IsRgmGauge.theta_nonneg {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) (i : Fin m) : 0 ≤ theta i := (h.1 i).1

/-- Input contraction factors in `IsRgmGauge` are at most $1$. -/
theorem IsRgmGauge.theta_le_one {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) (i : Fin m) : theta i ≤ 1 := (h.1 i).2

/-- The input gauge vector in `IsRgmGauge` belongs to $\mathbb{R}^m_+$. -/
theorem IsRgmGauge.theta_mem_nonnegOrthant {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) : theta ∈ nonnegOrthant m :=
  mem_nonnegOrthant_iff.mpr h.theta_nonneg

/-- Output expansion factors in `IsRgmGauge` are at least $1$. -/
theorem IsRgmGauge.one_le_phi {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) (r : Fin s) : 1 ≤ phi r := h.2 r

/-- Output expansion factors in `IsRgmGauge` are strictly positive. -/
theorem IsRgmGauge.phi_pos {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) (r : Fin s) : 0 < phi r :=
  lt_of_lt_of_le zero_lt_one (h.one_le_phi r)

/-- The output gauge vector in `IsRgmGauge` belongs to $\mathbb{R}^s_{++}$. -/
theorem IsRgmGauge.phi_mem_posOrthant {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) : phi ∈ posOrthant s :=
  mem_posOrthant_iff.mpr h.phi_pos

/-- Reciprocal output factors in `IsRgmGauge` are nonnegative. -/
theorem IsRgmGauge.inv_phi_nonneg {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) (r : Fin s) : 0 ≤ (phi r)⁻¹ :=
  inv_nonneg.mpr (h.phi_pos r).le

/-- Reciprocal output factors in `IsRgmGauge` are at most $1$. -/
theorem IsRgmGauge.inv_phi_le_one {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) (r : Fin s) : (phi r)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (h.one_le_phi r)

/-- All-ones gauge vectors $(\bm{1}_m, \bm{1}_s)$ satisfy `IsRgmGauge`. -/
theorem isRgmGauge_onesVec (m s : ℕ) : IsRgmGauge (onesVec m) (onesVec s) :=
  ⟨fun _ ↦ ⟨by simp, by simp⟩, fun _ ↦ by simp⟩

/-- When $m + s > 0$, the RGM objective at $(\bm{1}_m, \bm{1}_s)$ equals $1$. -/
theorem rgmObjective_onesVec {m s : ℕ} (hms : 0 < m + s) :
    rgmObjective m s (onesVec m) (onesVec s) = 1 := by
  have hden : (m + s : ℝ) ≠ 0 := by exact_mod_cast hms.ne'
  rw [rgmObjective_def]; simp [div_self hden]

/-- For nonnegative gauge factors, `rgmObjective` is nonnegative. -/
theorem rgmObjective_nonneg {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (htheta : ∀ i, 0 ≤ theta i) (hphi : ∀ r, 0 ≤ phi r) :
    0 ≤ rgmObjective m s theta phi := by
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ htheta i)
    (Finset.sum_nonneg fun r _ ↦ inv_nonneg.mpr (hphi r))) ?_
  positivity

/-- Under `IsRgmGauge`, `rgmObjective` is nonnegative. -/
theorem IsRgmGauge.rgmObjective_nonneg {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) : 0 ≤ rgmObjective m s theta phi :=
  Papers.arxiv_2605_05860.rgmObjective_nonneg h.theta_nonneg fun r ↦ (h.phi_pos r).le

/-- Under `IsRgmGauge`, `rgmObjective` is bounded above by $1$. -/
theorem IsRgmGauge.rgmObjective_le_one {m s : ℕ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) : rgmObjective m s theta phi ≤ 1 := by
  rcases Nat.eq_zero_or_pos (m + s) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0; simp [rgmObjective_def]
  · have hden : 0 < (m + s : ℝ) := by exact_mod_cast hpos
    rw [rgmObjective_def, div_le_one hden]
    have h1 : ∑ i, theta i ≤ (m : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h.theta_le_one i
    have h2 : ∑ r, (phi r)⁻¹ ≤ (s : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ h.inv_phi_le_one r
    linarith

/-- Under `IsRgmGauge` and $m + s > 0$, `rgmObjective` equals $1$ if and only if
$(\theta, \phi) = (\bm{1}_m, \bm{1}_s)$. -/
theorem IsRgmGauge.rgmObjective_eq_one_iff {m s : ℕ} (hms : 0 < m + s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (h : IsRgmGauge theta phi) :
    rgmObjective m s theta phi = 1 ↔ theta = onesVec m ∧ phi = onesVec s := by
  refine ⟨fun heq ↦ ?_, fun ⟨hth, hph⟩ ↦ hth ▸ hph ▸ rgmObjective_onesVec hms⟩
  have hden : (m + s : ℝ) ≠ 0 := by exact_mod_cast hms.ne'
  rw [rgmObjective_def, div_eq_one_iff_eq hden] at heq
  have hdiff : (∑ i, (1 - theta i)) + ∑ r, (1 - (phi r)⁻¹) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; linarith
  have hnn1 : 0 ≤ ∑ i, (1 - theta i) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (h.theta_le_one i)
  have hnn2 : 0 ≤ ∑ r, (1 - (phi r)⁻¹) :=
    Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (h.inv_phi_le_one r)
  obtain ⟨hz1, hz2⟩ := (add_eq_zero_iff_of_nonneg hnn1 hnn2).mp hdiff
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (h.theta_le_one i)] at hz1
  rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sub_nonneg.mpr (h.inv_phi_le_one r)] at hz2
  refine ⟨funext fun i ↦ ?_, funext fun r ↦ ?_⟩
  · rw [onesVec_apply]; linarith [hz1 i (Finset.mem_univ i)]
  · rw [onesVec_apply]; exact inv_eq_one.mp (by linarith [hz2 r (Finset.mem_univ r)])

/-- Strict monotonicity of `rgmObjective` in $(\theta, -\phi)$ for positive output gauges: if
$\theta' \le \theta$, $\phi \le \phi'$, and $(\theta', \phi') \ne (\theta, \phi)$ with $\phi > 0$,
then $f(\theta', \phi') < f(\theta, \phi)$. -/
theorem rgmObjective_lt_of_le_of_ne {m s : ℕ} {theta' theta : Fin m → ℝ} {phi' phi : Fin s → ℝ}
    (hphi : ∀ r, 0 < phi r) (htheta : theta' ≤ theta) (hphi_le : phi ≤ phi')
    (hne : (theta', phi') ≠ (theta, phi)) :
    rgmObjective m s theta' phi' < rgmObjective m s theta phi := by
  have hinv_le : ∀ r, (phi' r)⁻¹ ≤ (phi r)⁻¹ := fun r ↦ inv_anti₀ (hphi r) (hphi_le r)
  rw [rgmObjective_def, rgmObjective_def]
  by_cases hth_eq : theta' = theta
  · obtain ⟨r₀, hr₀_ne⟩ : ∃ r, phi' r ≠ phi r := by
      by_contra! hall; exact hne (Prod.ext hth_eq (funext hall))
    have hsum_ph : ∑ r, (phi' r)⁻¹ < ∑ r, (phi r)⁻¹ := Finset.sum_lt_sum (fun r _ ↦ hinv_le r)
      ⟨r₀, Finset.mem_univ r₀, inv_strictAnti₀ (hphi r₀)
        (lt_of_le_of_ne (hphi_le r₀) hr₀_ne.symm)⟩
    have hsum_th : ∑ i, theta' i ≤ ∑ i, theta i := Finset.sum_le_sum fun i _ ↦ htheta i
    exact div_lt_div_of_pos_right (by linarith) (by exact_mod_cast Nat.add_pos_right m r₀.pos)
  · obtain ⟨i₀, hi₀_ne⟩ : ∃ i, theta' i ≠ theta i := by
      by_contra! hall; exact hth_eq (funext hall)
    have hsum_th : ∑ i, theta' i < ∑ i, theta i := Finset.sum_lt_sum (fun i _ ↦ htheta i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (htheta i₀) hi₀_ne⟩
    have hsum_ph : ∑ r, (phi' r)⁻¹ ≤ ∑ r, (phi r)⁻¹ := Finset.sum_le_sum fun r _ ↦ hinv_le r
    exact div_lt_div_of_pos_right (by linarith) (by exact_mod_cast Nat.add_pos_left i₀.pos s)

/-- Under `IsRgmGauge`, `rgmObjective` is strictly monotone in $(\theta, -\phi)$. -/
theorem IsRgmGauge.rgmObjective_lt_of_le_of_ne {m s : ℕ} {theta' theta : Fin m → ℝ}
    {phi' phi : Fin s → ℝ} (hg : IsRgmGauge theta phi) (htheta : theta' ≤ theta)
    (hphi_le : phi ≤ phi') (hne : (theta', phi') ≠ (theta, phi)) :
    rgmObjective m s theta' phi' < rgmObjective m s theta phi :=
  Papers.arxiv_2605_05860.rgmObjective_lt_of_le_of_ne hg.phi_pos htheta hphi_le hne

/-! ### Classical RGM envelopment program, technology formulation, and frontier reduction -/

/-- Feasibility of $(\lambda, \pi, \theta, \phi)$ in the classical RGM envelopment program with
production trade-offs $(R^-, R^+)$ at assessed input-output pair $(x, y)$. -/
def IsClassicalRgmLpFeasible {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (lam : Fin n → ℝ) (pi : Fin K → ℝ)
    (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ (∀ t, 0 ≤ pi t) ∧
    ∑ j, lam j • X j + Rminus *ᵥ pi ≤ hadamard theta x ∧
    hadamard phi y ≤ ∑ j, lam j • Y j + Rplus *ᵥ pi ∧ IsRgmGauge theta phi

/-- Definitional expansion of `IsClassicalRgmLpFeasible`. -/
theorem isClassicalRgmLpFeasible_def {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (lam : Fin n → ℝ) (pi : Fin K → ℝ)
    (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsClassicalRgmLpFeasible X Y Rminus Rplus x y lam pi theta phi =
      ((∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ (∀ t, 0 ≤ pi t) ∧
        ∑ j, lam j • X j + Rminus *ᵥ pi ≤ hadamard theta x ∧
        hadamard phi y ≤ ∑ j, lam j • Y j + Rplus *ᵥ pi ∧ IsRgmGauge theta phi) := by rfl

@[simp, grind =]
theorem isClassicalRgmLpFeasible_iff {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {lam : Fin n → ℝ} {pi : Fin K → ℝ}
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsClassicalRgmLpFeasible X Y Rminus Rplus x y lam pi theta phi ↔
      (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ (∀ t, 0 ≤ pi t) ∧
        ∑ j, lam j • X j + Rminus *ᵥ pi ≤ hadamard theta x ∧
        hadamard phi y ≤ ∑ j, lam j • Y j + Rplus *ᵥ pi ∧ IsRgmGauge theta phi := by rfl

/-- Feasibility of a gauge pair $(\theta, \phi)$ for the classical RGM program relative to a
technology set $T$ at $(x, y)$: $(\theta \otimes x, \phi \otimes y) \in T$ and
`IsRgmGauge theta phi`. -/
def IsClassicalRgmFeasible {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  (hadamard theta x, hadamard phi y) ∈ T ∧ IsRgmGauge theta phi

/-- Definitional expansion of `IsClassicalRgmFeasible`. -/
theorem isClassicalRgmFeasible_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsClassicalRgmFeasible T x y theta phi =
      ((hadamard theta x, hadamard phi y) ∈ T ∧ IsRgmGauge theta phi) := by rfl

@[simp, grind =]
theorem isClassicalRgmFeasible_iff {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsClassicalRgmFeasible T x y theta phi ↔
      (hadamard theta x, hadamard phi y) ∈ T ∧ IsRgmGauge theta phi := by rfl

/-- A classically RGM-feasible gauge pair projects $(x, y)$ inside the technology set $T$. -/
theorem IsClassicalRgmFeasible.mem_technology {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsClassicalRgmFeasible T x y theta phi) : (hadamard theta x, hadamard phi y) ∈ T :=
  (isClassicalRgmFeasible_iff.mp h).1

/-- A classically RGM-feasible gauge pair satisfies `IsRgmGauge`. -/
theorem IsClassicalRgmFeasible.gauge {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsClassicalRgmFeasible T x y theta phi) : IsRgmGauge theta phi :=
  (isClassicalRgmFeasible_iff.mp h).2

/-- Whenever $(x, y) \in T$, the unit gauge $(\bm{1}_m, \bm{1}_s)$ is feasible for the classical
RGM program at $(x, y)$. -/
theorem isClassicalRgmFeasible_onesVec {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ T) :
    IsClassicalRgmFeasible T x y (onesVec m) (onesVec s) :=
  isClassicalRgmFeasible_iff.mpr ⟨by simpa using hxy, isRgmGauge_onesVec m s⟩

/-- For $(x, y) \in \mathbb{R}^m_+ \times \bar{\mathbb{R}}^s_+$, a gauge pair $(\theta, \phi)$
admits $(\lambda, \pi)$ feasible in the envelopment program if and only if $(\theta, \phi)$ is
feasible relative to $T_{\mathrm{VRS\text{-}TO}}$. -/
theorem exists_isClassicalRgmLpFeasible_iff {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegOrthant m ×ˢ nonnegNonzero s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    (∃ lam pi, IsClassicalRgmLpFeasible X Y Rminus Rplus x y lam pi theta phi) ↔
      IsClassicalRgmFeasible (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi := by
  constructor
  · rintro ⟨lam, pi, hlam0, hlam1, hpi0, hx_le, hy_le, hgauge⟩
    refine isClassicalRgmFeasible_iff.mpr ⟨mem_vrsTradeOffPPS_iff.mpr ⟨mem_polyhedralPPS_iff.mpr
      ⟨lam, pi, hlam0, hlam1, hpi0, hx_le, hy_le⟩,
      hadamard_mem_nonnegOrthant hgauge.theta_mem_nonnegOrthant hxy.1,
      hadamard_mem_nonnegNonzero_of_posOrthant_left hgauge.phi_mem_posOrthant hxy.2⟩, hgauge⟩
  · intro hfeas
    obtain ⟨hP, _, _⟩ := mem_vrsTradeOffPPS_iff.mp hfeas.mem_technology
    obtain ⟨lam, pi, hlam0, hlam1, hpi0, hx_le, hy_le⟩ := mem_polyhedralPPS_iff.mp hP
    exact ⟨lam, pi, hlam0, hlam1, hpi0, hx_le, hy_le, hfeas.gauge⟩

/-- Optimality of a gauge pair $(\theta, \phi)$ for the classical RGM problem relative to $T$ at
$(x, y)$. -/
def IsClassicalRgmOptimal {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  IsClassicalRgmFeasible T x y theta phi ∧
    ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
      rgmObjective m s theta phi ≤ rgmObjective m s theta' phi'

/-- Definitional expansion of `IsClassicalRgmOptimal`. -/
theorem isClassicalRgmOptimal_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsClassicalRgmOptimal T x y theta phi =
      (IsClassicalRgmFeasible T x y theta phi ∧
        ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
          rgmObjective m s theta phi ≤ rgmObjective m s theta' phi') := by rfl

@[simp, grind =]
theorem isClassicalRgmOptimal_iff {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsClassicalRgmOptimal T x y theta phi ↔
      IsClassicalRgmFeasible T x y theta phi ∧
        ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
          rgmObjective m s theta phi ≤ rgmObjective m s theta' phi' := by rfl

/-- An optimal classical RGM gauge pair is feasible. -/
theorem IsClassicalRgmOptimal.feasible {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsClassicalRgmOptimal T x y theta phi) : IsClassicalRgmFeasible T x y theta phi :=
  (isClassicalRgmOptimal_iff.mp h).1

/-- An optimal classical RGM gauge pair attains an objective value at most that of every feasible
gauge pair. -/
theorem IsClassicalRgmOptimal.le_of_feasible {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsClassicalRgmOptimal T x y theta phi) {theta' : Fin m → ℝ} {phi' : Fin s → ℝ}
    (hfeas : IsClassicalRgmFeasible T x y theta' phi') :
    rgmObjective m s theta phi ≤ rgmObjective m s theta' phi' :=
  (isClassicalRgmOptimal_iff.mp h).2 theta' phi' hfeas

/-- The classical Russell graph measure efficiency score $H(x, y; T)$, defined as the infimum of
`rgmObjective` over all `IsClassicalRgmFeasible` gauge pairs $(\theta, \phi)$. -/
noncomputable def classicalRgmScore {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : ℝ :=
  sInf ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
    {tp | IsClassicalRgmFeasible T p.1 p.2 tp.1 tp.2})

/-- Definitional expansion of `classicalRgmScore`. -/
theorem classicalRgmScore_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) :
    classicalRgmScore T p =
      sInf ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
        {tp | IsClassicalRgmFeasible T p.1 p.2 tp.1 tp.2}) := by rfl

/-- The image of `rgmObjective` over `IsClassicalRgmFeasible` is bounded below by $0$. -/
theorem bddBelow_classicalRgmObjective_image {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    BddBelow ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
      {tp | IsClassicalRgmFeasible T x y tp.1 tp.2}) := by
  refine ⟨0, ?_⟩; rintro _ ⟨⟨theta, phi⟩, hfeas, rfl⟩; exact hfeas.gauge.rgmObjective_nonneg

/-- The classical RGM score $H(p; T)$ is always nonnegative. -/
theorem classicalRgmScore_nonneg {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : 0 ≤ classicalRgmScore T p := by
  rw [classicalRgmScore_def]
  rcases Set.eq_empty_or_nonempty ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦
      rgmObjective m s tp.1 tp.2) '' {tp | IsClassicalRgmFeasible T p.1 p.2 tp.1 tp.2}) with
    hemp | hne
  · rw [hemp, Real.sInf_empty]
  · refine le_csInf hne ?_
    rintro _ ⟨⟨theta, phi⟩, hfeas, rfl⟩; exact hfeas.gauge.rgmObjective_nonneg

/-- Whenever $p \in T$, the classical RGM score satisfies $H(p; T) \le 1$. -/
theorem classicalRgmScore_le_one {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {p : (Fin m → ℝ) × (Fin s → ℝ)} (hp : p ∈ T) : classicalRgmScore T p ≤ 1 := by
  rw [classicalRgmScore_def]
  have hmem : rgmObjective m s (onesVec m) (onesVec s) ∈
      (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
        {tp | IsClassicalRgmFeasible T p.1 p.2 tp.1 tp.2} :=
    ⟨(onesVec m, onesVec s), isClassicalRgmFeasible_onesVec hp, rfl⟩
  exact (csInf_le (bddBelow_classicalRgmObjective_image T p.1 p.2) hmem).trans
    (isRgmGauge_onesVec m s).rgmObjective_le_one

/-- An optimal RGM gauge pair attains the least value of `rgmObjective` over the feasible set. -/
theorem IsClassicalRgmOptimal.isLeast {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsClassicalRgmOptimal T x y theta phi) :
    IsLeast ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
      {tp | IsClassicalRgmFeasible T x y tp.1 tp.2}) (rgmObjective m s theta phi) := by
  refine ⟨⟨(theta, phi), h.feasible, rfl⟩, ?_⟩
  rintro _ ⟨⟨theta', phi'⟩, hfeas, rfl⟩
  exact h.le_of_feasible hfeas

/-- At any optimal RGM gauge pair $(\theta, \phi)$, `rgmObjective` equals `classicalRgmScore`. -/
theorem IsClassicalRgmOptimal.rgmObjective_eq_classicalRgmScore {m s : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin s → ℝ))} {x : Fin m → ℝ} {y : Fin s → ℝ}
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (h : IsClassicalRgmOptimal T x y theta phi) :
    rgmObjective m s theta phi = classicalRgmScore T (x, y) :=
  h.isLeast.csInf_eq.symm

/-- For $T \subseteq \mathbb{R}^m_+ \times \mathbb{R}^s_+$, $x \in \mathbb{R}^m_+$, and
$y \in \mathbb{R}^s_{++}$, every optimal classical RGM gauge pair $(\theta, \phi)$ projects
$(x, y)$ onto the strongly efficient frontier $\partial^s(T)$. -/
theorem IsClassicalRgmOptimal.hadamard_mem_strongEffFrontier_of_nonnegOrthant {m s : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin s → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant s)
    {x : Fin m → ℝ} (hx : x ∈ nonnegOrthant m) {y : Fin s → ℝ} (hy : y ∈ posOrthant s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (hopt : IsClassicalRgmOptimal T x y theta phi) :
    (hadamard theta x, hadamard phi y) ∈ strongEffFrontier T := by
  classical
  refine mem_strongEffFrontier_iff.mpr ⟨hopt.feasible.mem_technology, fun p' hle hne hp'T ↦ ?_⟩
  obtain ⟨hle_x, hle_y⟩ := inputOutputLe_iff.mp hle
  let theta' : Fin m → ℝ := fun i ↦ if x i = 0 then theta i else p'.1 i / x i
  let phi' : Fin s → ℝ := fun r ↦ p'.2 r / y r
  have hp'nn : p'.1 ∈ nonnegOrthant m := (hT hp'T).1
  have hx_had : hadamard theta' x = p'.1 := funext fun i ↦ by
    rw [hadamard_apply]; dsimp only [theta']; split_ifs with hxi
    · have hle_i : p'.1 i ≤ 0 := by simpa [hadamard_apply, hxi] using hle_x i
      have hge_i : 0 ≤ p'.1 i := mem_nonnegOrthant_iff.mp hp'nn i
      rw [hxi, mul_zero]; linarith
    · exact div_mul_cancel₀ (p'.1 i) hxi
  have hy_had : hadamard phi' y = p'.2 := funext fun r ↦ by
    rw [hadamard_apply]; exact div_mul_cancel₀ (p'.2 r) (mem_posOrthant_iff.mp hy r).ne'
  have hth_le : theta' ≤ theta := fun i ↦ by
    dsimp only [theta']; split_ifs with hxi
    · exact le_rfl
    · exact (div_le_iff₀ (lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hx i) (Ne.symm hxi))).mpr
        (by simpa [hadamard_apply] using hle_x i)
  have hph_le : phi ≤ phi' := fun r ↦
    (le_div_iff₀ (mem_posOrthant_iff.mp hy r)).mpr (by simpa [hadamard_apply] using hle_y r)
  have hgauge' : IsRgmGauge theta' phi' := isRgmGauge_iff.mpr
    ⟨fun i ↦ ⟨by dsimp only [theta']; split_ifs
                 · exact hopt.feasible.gauge.theta_nonneg i
                 · exact div_nonneg (mem_nonnegOrthant_iff.mp hp'nn i)
                     (mem_nonnegOrthant_iff.mp hx i),
               (hth_le i).trans (hopt.feasible.gauge.theta_le_one i)⟩,
     fun r ↦ (hopt.feasible.gauge.one_le_phi r).trans (hph_le r)⟩
  have htp_ne : (theta', phi') ≠ (theta, phi) := fun heq ↦ by
    obtain ⟨hth, hph⟩ := Prod.mk.inj heq
    rw [hth] at hx_had; rw [hph] at hy_had
    exact hne (Prod.ext hx_had.symm hy_had.symm)
  exact (not_lt_of_ge (hopt.le_of_feasible
    (isClassicalRgmFeasible_iff.mpr ⟨by rwa [hx_had, hy_had], hgauge'⟩)))
    (hopt.feasible.gauge.rgmObjective_lt_of_le_of_ne hth_le hph_le htp_ne)

/-- For $T \subseteq \mathbb{R}^m_+ \times \mathbb{R}^s_+$, $x \in \mathbb{R}^m_{++}$, and
$y \in \mathbb{R}^s_{++}$, every optimal classical RGM gauge pair $(\theta, \phi)$ satisfies
$(\theta \otimes x, \phi \otimes y) \in \partial^s(T)$. -/
theorem IsClassicalRgmOptimal.hadamard_mem_strongEffFrontier {m s : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin s → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant s)
    {x : Fin m → ℝ} (hx : x ∈ posOrthant m) {y : Fin s → ℝ} (hy : y ∈ posOrthant s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (hopt : IsClassicalRgmOptimal T x y theta phi) :
    (hadamard theta x, hadamard phi y) ∈ strongEffFrontier T :=
  hopt.hadamard_mem_strongEffFrontier_of_nonnegOrthant hT
    (posOrthant_subset_nonnegOrthant m hx) hy

/-- Direct `(minRM)` frontier reduction: whenever an optimal classical RGM gauge pair exists at
$(x, y) \in \mathbb{R}^m_{++} \times \mathbb{R}^s_{++}$ relative to $T \subseteq
\mathbb{R}^m_+ \times \mathbb{R}^s_+$, `classicalRgmScore T (x, y)` is attained as the least
RGM objective over gauge pairs projecting onto $\partial^s(T)$. -/
theorem IsClassicalRgmOptimal.isLeast_strongEffFrontier {m s : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin s → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant s)
    {x : Fin m → ℝ} (hx : x ∈ posOrthant m) {y : Fin s → ℝ} (hy : y ∈ posOrthant s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (hopt : IsClassicalRgmOptimal T x y theta phi) :
    IsLeast ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
      {tp | (hadamard tp.1 x, hadamard tp.2 y) ∈ strongEffFrontier T ∧
        IsRgmGauge tp.1 tp.2})
      (classicalRgmScore T (x, y)) := by
  refine ⟨⟨(theta, phi), ⟨hopt.hadamard_mem_strongEffFrontier hT hx hy, hopt.feasible.gauge⟩,
    hopt.rgmObjective_eq_classicalRgmScore⟩, ?_⟩
  rintro _ ⟨⟨theta', phi'⟩, ⟨hfront', hgauge'⟩, rfl⟩
  rw [← hopt.rgmObjective_eq_classicalRgmScore]
  exact hopt.le_of_feasible
    (isClassicalRgmFeasible_iff.mpr ⟨strongEffFrontier_subset _ hfront', hgauge'⟩)

/-- Direct `(minRM)` frontier reduction: whenever an optimal classical RGM gauge pair exists at
$(x, y) \in \mathbb{R}^m_{++} \times \mathbb{R}^s_{++}$ relative to
$T \subseteq \mathbb{R}^m_+ \times \mathbb{R}^s_+$, `classicalRgmScore T (x, y)` equals the
infimum of `rgmObjective` over gauge pairs projecting onto $\partial^s(T)$. -/
theorem IsClassicalRgmOptimal.classicalRgmScore_eq_sInf_strongEffFrontier {m s : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin s → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant s)
    {x : Fin m → ℝ} (hx : x ∈ posOrthant m) {y : Fin s → ℝ} (hy : y ∈ posOrthant s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (hopt : IsClassicalRgmOptimal T x y theta phi) :
    classicalRgmScore T (x, y) =
      sInf ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
        {tp | (hadamard tp.1 x, hadamard tp.2 y) ∈ strongEffFrontier T ∧
          IsRgmGauge tp.1 tp.2}) :=
  (hopt.isLeast_strongEffFrontier hT hx hy).csInf_eq.symm

private lemma continuous_hadamard_dotProduct {d : ℕ} (w z : Fin d → ℝ) :
    Continuous (fun a : Fin d → ℝ ↦ w ⬝ᵥ hadamard a z) := by
  have heq : (fun a : Fin d → ℝ ↦ w ⬝ᵥ hadamard a z) = fun a ↦ ∑ k, w k * (a k * z k) := by
    ext a; simp [dotProduct]
  rw [heq]
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((continuous_apply k).mul continuous_const)

private lemma continuousOn_rgmObjective {m s : ℕ} {S : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (hS : ∀ tp ∈ S, ∀ r, tp.2 r ≠ 0) :
    ContinuousOn (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) S := by
  have hth : ContinuousOn (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ ∑ i, tp.1 i) S :=
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_fst).continuousOn
  have hph : ContinuousOn (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ ∑ r, (tp.2 r)⁻¹) S :=
    continuousOn_finsetSum _ fun r _ ↦
      (((continuous_apply r).comp continuous_snd).continuousOn).inv₀ fun tp htp ↦ hS tp htp r
  have heq : (fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) =
      fun tp ↦ ((∑ i, tp.1 i) + ∑ r, (tp.2 r)⁻¹) / (m + s : ℝ) := by
    ext tp; rw [rgmObjective_def]
  rw [heq]; exact (hth.add hph).div_const _

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$ (`[NeZero m]`, `[NeZero s]`,
`[NeZero n]`), for every $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$ with $y \in \mathbb{R}^s_{++}$,
the classical RGM feasible gauge set is nonempty and compact, and an optimal solution exists. -/
theorem exists_isClassicalRgmOptimal_of_output_posOrthant {n m s K : ℕ}
    [NeZero m] [NeZero s] [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) (hy : y ∈ posOrthant s) :
    ∃ theta phi, IsClassicalRgmOptimal (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi := by
  let F := polyhedralFacets X Y Rminus Rplus
  let l₀ : Fin F.numFacets := ⟨0, F.numFacets_pos_iff_ne_univ.mpr hP⟩
  obtain ⟨hv₀, hu₀⟩ := (strongEffFrontier_eq_weakEffFrontier_iff_normals_pos F).mp hFront l₀
  let phiMax : Fin s → ℝ := fun r ↦
    (F.inputNormal l₀ ⬝ᵥ x - F.intercept l₀) / (F.outputNormal l₀ r * y r)
  let S : Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
    {tp | IsClassicalRgmFeasible (vrsTradeOffPPS X Y Rminus Rplus) x y tp.1 tp.2}
  have hS_ne : S.Nonempty := ⟨(onesVec m, onesVec s), isClassicalRgmFeasible_onesVec hxy⟩
  have hS_sub : S ⊆ Set.Icc (0, onesVec s) (onesVec m, phiMax) := by
    rintro ⟨theta, phi⟩ hfeas
    have hmem := hfeas.mem_technology; have hg := hfeas.gauge
    refine ⟨⟨hg.theta_nonneg, fun r ↦ by simp [hg.one_le_phi r]⟩,
      ⟨fun i ↦ by simp [hg.theta_le_one i], fun r ↦ ?_⟩⟩
    obtain ⟨_, hx_nn, _⟩ := mem_vrsTradeOffPPS_iff.mp hxy
    have hslack := F.eval_nonneg (mem_vrsTradeOffPPS_iff.mp hmem).1 l₀
    have hin_le : F.inputNormal l₀ ⬝ᵥ hadamard theta x ≤ F.inputNormal l₀ ⬝ᵥ x := by
      simp only [dotProduct, hadamard_apply]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
        (mem_posOrthant_iff.mp hv₀ i).le
      nlinarith [hg.theta_le_one i, mem_nonnegOrthant_iff.mp hx_nn i]
    have hout_ge : F.outputNormal l₀ r * (phi r * y r) ≤ F.outputNormal l₀ ⬝ᵥ hadamard phi y := by
      simp only [dotProduct, hadamard_apply]
      exact Finset.single_le_sum (f := fun r' ↦ F.outputNormal l₀ r' * (phi r' * y r'))
        (fun r' _ ↦ mul_nonneg (mem_posOrthant_iff.mp hu₀ r').le
          (mul_nonneg (hg.phi_pos r').le (mem_posOrthant_iff.mp hy r').le)) (Finset.mem_univ r)
    rw [le_div_iff₀ (mul_pos (mem_posOrthant_iff.mp hu₀ r) (mem_posOrthant_iff.mp hy r))]
    linarith
  have hS_eq : S =
      (⋂ i : Fin m, {tp : (Fin m → ℝ) × (Fin s → ℝ) | 0 ≤ tp.1 i} ∩ {tp | tp.1 i ≤ 1}) ∩
      (⋂ r : Fin s, {tp : (Fin m → ℝ) × (Fin s → ℝ) | 1 ≤ tp.2 r}) ∩
      (⋂ l : Fin F.numFacets, {tp : (Fin m → ℝ) × (Fin s → ℝ) |
        0 ≤ F.inputNormal l ⬝ᵥ hadamard tp.1 x -
          F.outputNormal l ⬝ᵥ hadamard tp.2 y - F.intercept l}) := by
    ext ⟨theta, phi⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      isClassicalRgmFeasible_iff, isRgmGauge_iff, mem_vrsTradeOffPPS_iff, F.mem_iff]
    obtain ⟨_, hx_nn, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hxy
    refine ⟨fun ⟨⟨hfl, _, _⟩, hth, hph⟩ ↦ ⟨⟨hth, hph⟩, hfl⟩, fun ⟨⟨hth, hph⟩, hfl⟩ ↦ ?_⟩
    have hg : IsRgmGauge theta phi := isRgmGauge_iff.mpr ⟨hth, hph⟩
    exact ⟨⟨hfl, hadamard_mem_nonnegOrthant hg.theta_mem_nonnegOrthant hx_nn,
      hadamard_mem_nonnegNonzero_of_posOrthant_left hg.phi_mem_posOrthant hy_nz⟩, hth, hph⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine ((isClosed_iInter fun i ↦ (isClosed_le continuous_const
        ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const)).inter
      (isClosed_iInter fun r ↦
        isClosed_le continuous_const ((continuous_apply r).comp continuous_snd))).inter
      (isClosed_iInter fun l ↦ isClosed_le continuous_const
        ((((continuous_hadamard_dotProduct (F.inputNormal l) x).comp continuous_fst).sub
          ((continuous_hadamard_dotProduct (F.outputNormal l) y).comp continuous_snd)).sub
            continuous_const))
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
  obtain ⟨⟨theta, phi⟩, hmem, hmin⟩ := hcomp.exists_isMinOn hS_ne
    (continuousOn_rgmObjective fun tp htp r ↦ (htp.gauge.phi_pos r).ne')
  exact ⟨theta, phi, isClassicalRgmOptimal_iff.mpr
    ⟨hmem, fun theta' phi' hfeas ↦ isMinOn_iff.mp hmin (theta', phi') hfeas⟩⟩

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$ (`[NeZero m]`, `[NeZero s]`,
`[NeZero n]`), every $(x, y) \in T_{\mathrm{VRS\text{-}TO}} \cap (\mathbb{R}^m_{++} \times
\mathbb{R}^s_{++})$ admits an optimal classical RGM gauge pair $(\theta, \phi)$ whose projection
$(\theta \otimes x, \phi \otimes y)$ lies in $\partial^s(T_{\mathrm{VRS\text{-}TO}})$. -/
theorem exists_isClassicalRgmOptimal_of_posOrthant {n m s K : ℕ}
    [NeZero m] [NeZero s] [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant s) :
    ∃ theta phi, IsClassicalRgmOptimal (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi ∧
      (hadamard theta x, hadamard phi y) ∈
        strongEffFrontier (vrsTradeOffPPS X Y Rminus Rplus) := by
  obtain ⟨theta, phi, hopt⟩ := exists_isClassicalRgmOptimal_of_output_posOrthant hP hFront hxy hy
  exact ⟨theta, phi, hopt, hopt.hadamard_mem_strongEffFrontier
    (vrsTradeOffPPS_subset_nonnegOrthant X Y Rminus Rplus) hx hy⟩

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$ (`[NeZero m]`, `[NeZero s]`,
`[NeZero n]`), for $(x, y) \in \mathbb{R}^m_+ \times \mathbb{R}^s_{++}$, every feasible gauge pair
$(\theta, \phi)$ is dominated by a gauge pair $(\theta', \phi')$ with
$(\theta' \otimes x, \phi' \otimes y) \in \partial^s(T_{\mathrm{VRS\text{-}TO}})$. -/
theorem exists_strongEffFrontier_dom_of_isClassicalRgmFeasible {n m s K : ℕ}
    [NeZero m] [NeZero s] [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} (hx : x ∈ nonnegOrthant m) {y : Fin s → ℝ} (hy : y ∈ posOrthant s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hfeas : IsClassicalRgmFeasible (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi) :
    ∃ theta' phi', IsRgmGauge theta' phi' ∧
      (hadamard theta' x, hadamard phi' y) ∈
        strongEffFrontier (vrsTradeOffPPS X Y Rminus Rplus) ∧
      InputOutputLe (hadamard theta' x, hadamard phi' y) (hadamard theta x, hadamard phi y) := by
  have hy_pos : hadamard phi y ∈ posOrthant s :=
    hadamard_mem_posOrthant hfeas.gauge.phi_mem_posOrthant hy
  obtain ⟨alpha, beta, hopt⟩ :=
    exists_isClassicalRgmOptimal_of_output_posOrthant hP hFront hfeas.mem_technology hy_pos
  have hfront := hopt.hadamard_mem_strongEffFrontier_of_nonnegOrthant
    (vrsTradeOffPPS_subset_nonnegOrthant X Y Rminus Rplus)
    (hadamard_mem_nonnegOrthant hfeas.gauge.theta_mem_nonnegOrthant hx) hy_pos
  have hg_ab := hopt.feasible.gauge; have hg_tp := hfeas.gauge
  refine ⟨hadamard alpha theta, hadamard beta phi,
    isRgmGauge_iff.mpr ⟨fun i ↦ ⟨?_, ?_⟩, fun r ↦ ?_⟩, ?_, ?_⟩
  · rw [hadamard_apply]; exact mul_nonneg (hg_ab.theta_nonneg i) (hg_tp.theta_nonneg i)
  · rw [hadamard_apply]
    nlinarith [hg_ab.theta_le_one i, hg_tp.theta_nonneg i, hg_tp.theta_le_one i]
  · rw [hadamard_apply]
    exact one_le_mul_of_one_le_of_one_le (hg_ab.one_le_phi r) (hg_tp.one_le_phi r)
  · rwa [hadamard_assoc, hadamard_assoc]
  · rw [hadamard_assoc, hadamard_assoc, inputOutputLe_iff]
    refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
    · simp only [hadamard_apply]
      nlinarith [hg_ab.theta_le_one i,
        mul_nonneg (hg_tp.theta_nonneg i) (mem_nonnegOrthant_iff.mp hx i)]
    · simp only [hadamard_apply]
      nlinarith [hg_ab.one_le_phi r,
        mul_nonneg (hg_tp.phi_pos r).le (mem_posOrthant_iff.mp hy r).le]

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$ (`[NeZero m]`, `[NeZero s]`,
`[NeZero n]`), for $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$ with $x \in \mathbb{R}^m_{++}$ and
$y \in \mathbb{R}^s_{++}$, `classicalRgmScore` is the attained minimum of `rgmObjective` over
gauge pairs projecting onto $\partial^s(T_{\mathrm{VRS\text{-}TO}})$. -/
theorem isLeast_strongEffFrontier_classicalRgmScore {n m s K : ℕ}
    [NeZero m] [NeZero s] [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant s) :
    IsLeast ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
      {tp | (hadamard tp.1 x, hadamard tp.2 y) ∈
        strongEffFrontier (vrsTradeOffPPS X Y Rminus Rplus) ∧ IsRgmGauge tp.1 tp.2})
      (classicalRgmScore (vrsTradeOffPPS X Y Rminus Rplus) (x, y)) := by
  obtain ⟨theta, phi, hopt⟩ := exists_isClassicalRgmOptimal_of_output_posOrthant hP hFront hxy hy
  exact hopt.isLeast_strongEffFrontier
    (vrsTradeOffPPS_subset_nonnegOrthant X Y Rminus Rplus) hx hy

/-- Equivalence of the classical RGM score $H(x, y; T_{\mathrm{VRS\text{-}TO}})$ with the frontier
minimization value over $(\theta \otimes x, \phi \otimes y) \in
\partial^s(T_{\mathrm{VRS\text{-}TO}})$ for $(x, y) \in T_{\mathrm{VRS\text{-}TO}} \cap
(\mathbb{R}^m_{++} \times \mathbb{R}^s_{++})$. -/
theorem classicalRgmScore_eq_sInf_strongEffFrontier {n m s K : ℕ}
    [NeZero m] [NeZero s] [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant s) :
    classicalRgmScore (vrsTradeOffPPS X Y Rminus Rplus) (x, y) =
      sInf ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ rgmObjective m s tp.1 tp.2) ''
        {tp | (hadamard tp.1 x, hadamard tp.2 y) ∈
          strongEffFrontier (vrsTradeOffPPS X Y Rminus Rplus) ∧ IsRgmGauge tp.1 tp.2}) :=
  (isLeast_strongEffFrontier_classicalRgmScore hP hFront hxy hx hy).csInf_eq.symm

/-- Boundary non-attainment of the classical RGM minimization problem: whenever $y_r = 0$ for some
output coordinate $r$, no optimal gauge pair $(\theta, \phi)$ exists. -/
theorem not_exists_isClassicalRgmOptimal_of_output_zero {m s : ℕ}
    (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) (x : Fin m → ℝ) (y : Fin s → ℝ)
    (hy : ∃ r, y r = 0) : ¬ ∃ theta phi, IsClassicalRgmOptimal T x y theta phi := by
  classical
  obtain ⟨r₀, hr₀⟩ := hy; rintro ⟨theta, phi, hopt⟩
  let phi' : Fin s → ℝ := Function.update phi r₀ (phi r₀ + 1)
  have hhad_eq : hadamard phi' y = hadamard phi y := funext fun r ↦ by
    simp only [hadamard_apply, phi', Function.update_apply]
    split_ifs with hrr₀ <;> simp [*]
  have hph_le : phi ≤ phi' := fun r ↦ by
    dsimp only [phi']; rw [Function.update_apply]; split_ifs with hrr₀
    · subst hrr₀; linarith
    · exact le_rfl
  have hgauge' : IsRgmGauge theta phi' := isRgmGauge_iff.mpr
    ⟨(isRgmGauge_iff.mp hopt.feasible.gauge).1,
     fun r ↦ (hopt.feasible.gauge.one_le_phi r).trans (hph_le r)⟩
  have hne : (theta, phi') ≠ (theta, phi) := fun heq ↦ by
    have hr := congrFun (congrArg Prod.snd heq) r₀
    simp only [phi', Function.update_self] at hr; linarith
  have hfeas' : IsClassicalRgmFeasible T x y theta phi' := isClassicalRgmFeasible_iff.mpr
    ⟨by rw [hhad_eq]; exact hopt.feasible.mem_technology, hgauge'⟩
  exact (not_lt_of_ge (hopt.le_of_feasible hfeas'))
    (hopt.feasible.gauge.rgmObjective_lt_of_le_of_ne le_rfl hph_le hne)

/-- When $(x, y) \in T$ and $y_r = 0$ for some $r$, the classical RGM minimization problem is
feasible yet admits no optimal solution. -/
theorem feasible_and_not_exists_isClassicalRgmOptimal_of_output_zero {m s : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin s → ℝ))} {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hxy : (x, y) ∈ T) (hy : ∃ r, y r = 0) :
    (∃ theta phi, IsClassicalRgmFeasible T x y theta phi) ∧
      ¬ ∃ theta phi, IsClassicalRgmOptimal T x y theta phi :=
  ⟨⟨onesVec m, onesVec s, isClassicalRgmFeasible_onesVec hxy⟩,
    not_exists_isClassicalRgmOptimal_of_output_zero T x y hy⟩

/-- Failure of strong monotonicity `(SM)` for `classicalRgmScore` on
$T_{\mathrm{VRS\text{-}TO}} \cap (\mathbb{R}^m_{++} \times \mathbb{R}^s_{++})$ when an optimal
gauge sets $\theta_i^* x_i = 0$ at $x_i > 0$. -/
theorem exists_vrsTradeOffPPS_not_isStronglyMonotoneEff_classicalRgmScore :
    ∃ (n m s K : ℕ) (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ),
      0 < n ∧ 0 < m ∧ 0 < s ∧ IsObservedData X Y ∧
      ¬ IsStronglyMonotoneEff
        (vrsTradeOffPPS X Y Rminus Rplus ∩ (posOrthant m ×ˢ posOrthant s))
        (classicalRgmScore (vrsTradeOffPPS X Y Rminus Rplus)) := by
  let X : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
  let Y : Fin 1 → Fin 1 → ℝ := fun _ ↦ onesVec 1
  let Rminus : Matrix (Fin 2) (Fin 0) ℝ := 0; let Rplus : Matrix (Fin 1) (Fin 0) ℝ := 0
  let Tvrs := vrsTradeOffPPS X Y Rminus Rplus
  refine ⟨1, 2, 1, 0, X, Y, Rminus, Rplus, zero_lt_one, by omega, zero_lt_one, ?_, ?_⟩
  · rw [isObservedData_iff]; intro _
    refine ⟨mem_nonnegNonzero_iff_exists_pos.mpr ⟨fun i ↦ ?_, 1, by simp [X]⟩,
      onesVec_mem_nonnegNonzero 1⟩
    dsimp only [X]; split_ifs <;> norm_num
  · rw [isStronglyMonotoneEff_iff]; push Not
    let p : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (onesVec 2, onesVec 1)
    let p' : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun i ↦ if i = 0 then 2 else 1, onesVec 1)
    have hmem_char : ∀ q : (Fin 2 → ℝ) × (Fin 1 → ℝ),
        q ∈ Tvrs ↔ 0 ≤ q.1 0 ∧ 1 ≤ q.1 1 ∧ 0 < q.2 0 ∧ q.2 0 ≤ 1 := by
      intro q; dsimp only [Tvrs, Rminus, Rplus]; rw [vrsTradeOffPPS_zero_eq_vrsPPS]
      simp only [mem_vrsPPS_iff, mem_nonnegOrthant_iff, mem_nonnegNonzero_iff_exists_pos,
        Fin.forall_fin_two, Fin.forall_fin_one, Fin.exists_fin_one, Fintype.sum_unique]
      constructor
      · rintro ⟨⟨lam, _, hlam1, hx_le, hy_le⟩, ⟨hx0, _⟩, ⟨_, hy0_pos⟩⟩
        have hlam0 : lam 0 = 1 := by simpa using hlam1
        exact ⟨hx0, by simpa [X, hlam0] using hx_le 1, hy0_pos, by simpa [Y, hlam0] using hy_le 0⟩
      · rintro ⟨hx0, hx1, hy0_pos, hy1⟩
        refine ⟨⟨fun _ ↦ 1, zero_le_one, by simp, fun i ↦ ?_, fun r ↦ ?_⟩,
          ⟨hx0, by linarith⟩, ⟨hy0_pos.le, hy0_pos⟩⟩
        · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simpa [X]
        · rw [Subsingleton.elim r 0]; simpa [Y] using hy1
    have hscore : ∀ q : (Fin 2 → ℝ) × (Fin 1 → ℝ),
        0 < q.1 0 → q.1 1 = 1 → q.2 0 = 1 → classicalRgmScore Tvrs q = 2 / 3 := by
      intro q _ hq1 hqy
      let theta₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1; let phi₀ : Fin 1 → ℝ := onesVec 1
      have hopt : IsClassicalRgmOptimal Tvrs q.1 q.2 theta₀ phi₀ := by
        refine isClassicalRgmOptimal_iff.mpr
          ⟨isClassicalRgmFeasible_iff.mpr ⟨(hmem_char _).mpr ?_, ?_⟩, fun theta' phi' hfeas ↦ ?_⟩
        · simp [theta₀, phi₀, hq1, hqy]
        · exact isRgmGauge_iff.mpr ⟨by simp [Fin.forall_fin_two, theta₀], fun _ ↦ by simp [phi₀]⟩
        · obtain ⟨_, hth1_ge, _, hph0_le⟩ := (hmem_char _).mp hfeas.mem_technology
          simp only [hadamard_apply, hq1, hqy, mul_one] at hth1_ge hph0_le
          have hth1_eq : theta' 1 = 1 := le_antisymm (hfeas.gauge.theta_le_one 1) hth1_ge
          have hph0_eq : phi' 0 = 1 := le_antisymm hph0_le (hfeas.gauge.one_le_phi 0)
          have hth0_nn : 0 ≤ theta' 0 := hfeas.gauge.theta_nonneg 0
          simp only [rgmObjective_def, Fin.sum_univ_two, Fintype.sum_unique, Fin.default_eq_zero,
            theta₀, phi₀, onesVec_apply, hth1_eq, hph0_eq]
          norm_num at *; linarith
      rw [← hopt.rgmObjective_eq_classicalRgmScore]
      simp [rgmObjective_def, Fin.sum_univ_two, theta₀, phi₀]; norm_num
    refine ⟨p, ⟨(hmem_char p).mpr ⟨by simp [p], by simp [p], by simp [p], by simp [p]⟩,
        onesVec_mem_posOrthant 2, onesVec_mem_posOrthant 1⟩,
      p', ⟨(hmem_char p').mpr ⟨by simp [p'], by simp [p'], by simp [p'], by simp [p']⟩,
        mem_posOrthant_iff.mpr (by simp [Fin.forall_fin_two, p']), onesVec_mem_posOrthant 1⟩,
      ?_, ?_, ?_⟩
    · rw [inputOutputLe_iff]; refine ⟨fun i ↦ ?_, le_rfl⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [p, p']
    · intro heq; have h0 := congrFun (congrArg Prod.fst heq) 0
      dsimp only [p, p'] at h0; rw [onesVec_apply] at h0; norm_num at h0
    · rw [hscore p (by simp [p]) (by simp [p]) (by simp [p]),
        hscore p' (by simp [p']) (by simp [p']) (by simp [p'])]

end Papers.arxiv_2605_05860
