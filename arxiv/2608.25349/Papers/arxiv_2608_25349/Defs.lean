module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Diophantine Approximation Sets, Gauges, and the Strong $\Psi$-Rapid Game

Core definitions and basic API for Mumtaz Hussain and David Simmons,
*Well and badly approximable sets, and rapid winning* (`arXiv:2608.25349`, Section 1):

- **$\psi$-approximable and badly approximable sets**:
  - `wellApproxSet ψ`: $\mathcal{W}(\psi) = \{x \in \mathbb{R} : \exists^\infty q \ge 1,\
    \|q x\|_{\mathbb{Z}} < \psi(q)\}$, together with power-law specialization `wellApproxRpow τ`
    ($\mathcal{W}(\tau)$) and embedding into `TauCeti.psiApproximableSet (Fin 1) ψ`.
  - `badSet` and `inhomBadSet γ` / `inhomBadCircleSet γ`: homogeneous badly approximable
    numbers $\Bad$ (proved equivalent to `TauCeti.BadlyApproximable`) and inhomogeneous badly
    approximable numbers $\Bad^\gamma$ for $\gamma \in \mathbb{R}$ and
    $\gamma \in \mathbb{R}/\mathbb{Z}$.
- **Denominator-window gauge**:
  - `denomWindowInf ψ a b Q` ($\Phi_\psi(Q) = \inf_{a Q \le q \le b Q} q \psi(q)$) and
    `rapidGaugeOfApprox ψ a b cStar ρ` ($\Psi_\psi(\rho) = c_* \Phi_\psi(\rho^{-1/2})$).
- **Strong $\Psi$-rapid game**:
  - `RapidBall`, `BobMove`, `AliceMove`, full-history `AliceStrategy` and `BobStrategy`,
    legal move/play predicates, Cantor nested-ball intersection uniqueness
    (`IsLegalPlay.existsUnique_iInter_toSet`), $\Psi$-rapid play condition `IsPsiRapidPlay`,
    winning condition `AliceWinsPlay`, and winning set predicates `IsStrongPsiRapidWinningOn`
    and `IsEventuallyStrongPsiRapidWinningOn`.

## Main declarations

- `wellApproxSet`, `wellApproxRpow`, `badSet`, `inhomBadSet`, `inhomBadCircleSet`
- `denomWindowInf`, `rapidGaugeOfApprox`
- `RapidBall`, `BobMove`, `AliceMove`, `AliceStrategy`, `BobStrategy`
- `IsLegalPlay`, `IsPsiRapidPlay`, `AliceWinsPlay`, `IsStrongPsiRapidWinningOn`,
  `IsEventuallyStrongPsiRapidWinningOn`

## Source correspondence

- Section 1 (`arXiv:2608.25349`): definitions of $\mathcal{W}(\psi)$, $\mathcal{W}(\tau)$, $\Bad$,
  $\Bad^\gamma$, $\Phi_\psi$, and $\Psi_\psi$.
- Subsection 1.1 (`\label{sec:game}`): `\label{def:game}` (`IsLegalPlay`, `IsPsiRapidPlay`,
  `AliceWinsPlay`) and `\label{def:winning}` (`IsStrongPsiRapidWinningOn`,
  `IsEventuallyStrongPsiRapidWinningOn`).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_25349

/-! ### $\psi$-Approximable and Badly Approximable Sets -/

section DiophantineSets

/-- The set $\mathcal{W}(\psi)$ of real numbers $x \in \mathbb{R}$ satisfying
$\|q x\|_{\mathbb{Z}} < \psi(q)$ for infinitely many positive integers $q \ge 1$. -/
def wellApproxSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x : ℝ | ∃ᶠ q : ℕ in atTop, 0 < q ∧ Real.distInt ((q : ℝ) * x) < ψ q}

/-- Definitional equality unfolding `wellApproxSet`. -/
theorem wellApproxSet_def (ψ : ℕ → ℝ) :
    wellApproxSet ψ =
      {x : ℝ | ∃ᶠ q : ℕ in atTop, 0 < q ∧ Real.distInt ((q : ℝ) * x) < ψ q} := by
  rfl

/-- Membership characterization for `wellApproxSet`. -/
@[simp, grind =]
theorem mem_wellApproxSet {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ wellApproxSet ψ ↔ ∃ᶠ q : ℕ in atTop, 0 < q ∧ Real.distInt ((q : ℝ) * x) < ψ q := by
  rfl

/-- Alternative infinite-set characterization of `wellApproxSet`. -/
theorem mem_wellApproxSet_iff_infinite {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ wellApproxSet ψ ↔ {q : ℕ | 0 < q ∧ Real.distInt ((q : ℝ) * x) < ψ q}.Infinite := by
  rw [mem_wellApproxSet, Nat.frequently_atTop_iff_infinite]

/-- Monotonicity of `wellApproxSet` in the approximation function $\psi$ on $q \ge 1$. -/
theorem wellApproxSet_mono {ψ₁ ψ₂ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → ψ₁ q ≤ ψ₂ q) :
    wellApproxSet ψ₁ ⊆ wellApproxSet ψ₂ := fun _ hx ↦
  (mem_wellApproxSet.mp hx).mono fun q ⟨hq, hlt⟩ ↦ ⟨hq, hlt.trans_le (hψ q hq)⟩

/-- Embedding of `wellApproxSet ψ` into `TauCeti.psiApproximableSet (Fin 1) ψ`. -/
theorem wellApproxSet_subset_psiApproximableSet (ψ : ℕ → ℝ) :
    wellApproxSet ψ ⊆
      (fun (x : ℝ) (_ : Fin 1) ↦ x) ⁻¹' TauCeti.psiApproximableSet (Fin 1) ψ := by
  intro x hx
  rw [mem_wellApproxSet] at hx
  rw [mem_preimage, TauCeti.mem_psiApproximableSet_iff_frequently]
  exact hx.mono fun q ⟨hq, hlt⟩ ↦
    ⟨hq, fun _ ↦ round ((q : ℝ) * x), fun _ ↦ by simpa [Real.distInt_def] using hlt.le⟩

/-- The set $\mathcal{W}(\tau) = \mathcal{W}(q \mapsto q^{-\tau})$ of $\tau$-approximable
real numbers. -/
noncomputable def wellApproxRpow (τ : ℝ) : Set ℝ :=
  wellApproxSet (fun q : ℕ ↦ (q : ℝ) ^ (-τ))

/-- Definitional equality unfolding `wellApproxRpow`. -/
theorem wellApproxRpow_def (τ : ℝ) :
    wellApproxRpow τ = wellApproxSet (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) := by
  rfl

/-- Membership characterization for `wellApproxRpow`. -/
@[simp, grind =]
theorem mem_wellApproxRpow {τ x : ℝ} :
    x ∈ wellApproxRpow τ ↔
      ∃ᶠ q : ℕ in atTop, 0 < q ∧ Real.distInt ((q : ℝ) * x) < (q : ℝ) ^ (-τ) := by
  rfl

/-- Antitonicity of $\mathcal{W}(\tau)$ in the exponent $\tau$. -/
theorem wellApproxRpow_anti {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    wellApproxRpow τ₂ ⊆ wellApproxRpow τ₁ :=
  wellApproxSet_mono fun q hq ↦
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (neg_le_neg hτ)

/-- The homogeneous set $\Bad = \{x \in \mathbb{R} : \inf_{q \ge 1} q \|q x\|_{\mathbb{Z}} > 0\}$
of badly approximable numbers. -/
def badSet : Set ℝ :=
  {x : ℝ | ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x)}

/-- Definitional equality unfolding `badSet`. -/
theorem badSet_def :
    badSet =
      {x : ℝ | ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x)} := by
  rfl

/-- Membership characterization for `badSet`. -/
@[simp, grind =]
theorem mem_badSet {x : ℝ} :
    x ∈ badSet ↔
      ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x) := by
  rfl

/-- `badSet` agrees with `TauCeti.BadlyApproximable`. -/
theorem mem_badSet_iff_badlyApproximable {x : ℝ} :
    x ∈ badSet ↔ TauCeti.BadlyApproximable x := by
  simp only [mem_badSet, TauCeti.badlyApproximable_iff, Real.distInt_def]

/-- The inhomogeneous set
$\Bad^\gamma = \{x \in \mathbb{R} : \inf_{q \ge 1} q \|q x - \gamma\|_{\mathbb{Z}} > 0\}$
for a shift parameter $\gamma \in \mathbb{R}$. -/
def inhomBadSet (γ : ℝ) : Set ℝ :=
  {x : ℝ | ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x - γ)}

/-- Definitional equality unfolding `inhomBadSet`. -/
theorem inhomBadSet_def (γ : ℝ) :
    inhomBadSet γ =
      {x : ℝ | ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x - γ)} := by
  rfl

/-- Membership characterization for `inhomBadSet`. -/
@[simp, grind =]
theorem mem_inhomBadSet {γ x : ℝ} :
    x ∈ inhomBadSet γ ↔
      ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x - γ) := by
  rfl

/-- At shift $\gamma = 0$, $\Bad^0 = \Bad$. -/
@[simp]
theorem inhomBadSet_zero : inhomBadSet 0 = badSet := by
  ext x
  simp [inhomBadSet, badSet]

/-- Integer-shift invariance $\Bad^{\gamma + m} = \Bad^\gamma$ for $m \in \mathbb{Z}$. -/
@[simp]
theorem inhomBadSet_add_intCast (γ : ℝ) (m : ℤ) :
    inhomBadSet (γ + (m : ℝ)) = inhomBadSet γ := by
  ext x
  simp only [mem_inhomBadSet]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ ?_
  rw [show (q : ℝ) * x - (γ + (m : ℝ)) = ((q : ℝ) * x - γ) - (m : ℝ) by ring,
    Real.distInt_sub_intCast]

/-- Integer-shift subtraction invariance $\Bad^{\gamma - m} = \Bad^\gamma$ for
$m \in \mathbb{Z}$. -/
@[simp]
theorem inhomBadSet_sub_intCast (γ : ℝ) (m : ℤ) :
    inhomBadSet (γ - (m : ℝ)) = inhomBadSet γ := by
  simpa [sub_eq_add_neg] using inhomBadSet_add_intCast γ (-m)

/-- At every integer shift $m \in \mathbb{Z}$, $\Bad^m = \Bad$. -/
@[simp]
theorem inhomBadSet_intCast (m : ℤ) : inhomBadSet (m : ℝ) = badSet := by
  simpa using inhomBadSet_add_intCast 0 m

/-- The inhomogeneous badly approximable set $\Bad^\gamma$ indexed by
$\gamma \in \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`). -/
def inhomBadCircleSet (γ : UnitAddCircle) : Set ℝ :=
  Quotient.liftOn' γ inhomBadSet fun a b hab ↦ by
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
    have hb : b = a + (k : ℝ) := by
      have hk' : (k : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hk
      linarith
    rw [hb, inhomBadSet_add_intCast]

/-- Evaluation of `inhomBadCircleSet` at a representative $\gamma \in \mathbb{R}$. -/
@[simp]
theorem inhomBadCircleSet_coe (γ : ℝ) :
    inhomBadCircleSet (γ : UnitAddCircle) = inhomBadSet γ := by
  rfl

/-- At $0 \in \mathbb{R}/\mathbb{Z}$, `inhomBadCircleSet 0 = badSet`. -/
@[simp]
theorem inhomBadCircleSet_zero :
    inhomBadCircleSet (0 : UnitAddCircle) = badSet := by
  change inhomBadCircleSet ((0 : ℝ) : UnitAddCircle) = badSet
  rw [inhomBadCircleSet_coe, inhomBadSet_zero]

/-- The inhomogeneous $\psi$-approximable set
$W^{\gamma_0}(\psi) = \{x \in \mathbb{R} : \exists^\infty q \ge 1,\
\|q x - \gamma_0\|_{\mathbb{Z}} < \psi(q)\}$ for $\gamma_0 \in \mathbb{R}$. -/
def inhomWellApproxSet (γ₀ : ℝ) (ψ : ℕ → ℝ) : Set ℝ :=
  {x : ℝ | ∃ᶠ q : ℕ in atTop, 0 < q ∧ Real.distInt ((q : ℝ) * x - γ₀) < ψ q}

/-- Definitional equality unfolding `inhomWellApproxSet`. -/
theorem inhomWellApproxSet_def (γ₀ : ℝ) (ψ : ℕ → ℝ) :
    inhomWellApproxSet γ₀ ψ =
      {x : ℝ | ∃ᶠ q : ℕ in atTop, 0 < q ∧ Real.distInt ((q : ℝ) * x - γ₀) < ψ q} := by
  rfl

/-- Membership characterization for `inhomWellApproxSet`. -/
@[simp, grind =]
theorem mem_inhomWellApproxSet {γ₀ : ℝ} {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ inhomWellApproxSet γ₀ ψ ↔
      ∃ᶠ q : ℕ in atTop, 0 < q ∧ Real.distInt ((q : ℝ) * x - γ₀) < ψ q := by
  rfl

/-- At $\gamma_0 = 0$, $W^0(\psi) = \mathcal{W}(\psi)$. -/
@[simp]
theorem inhomWellApproxSet_zero (ψ : ℕ → ℝ) :
    inhomWellApproxSet 0 ψ = wellApproxSet ψ := by
  ext x
  simp [inhomWellApproxSet, wellApproxSet]

/-- Integer-shift invariance $W^{\gamma_0 + m}(\psi) = W^{\gamma_0}(\psi)$ for
$m \in \mathbb{Z}$. -/
@[simp]
theorem inhomWellApproxSet_add_intCast (γ₀ : ℝ) (m : ℤ) (ψ : ℕ → ℝ) :
    inhomWellApproxSet (γ₀ + (m : ℝ)) ψ = inhomWellApproxSet γ₀ ψ := by
  ext x
  simp only [mem_inhomWellApproxSet]
  refine frequently_congr (Filter.Eventually.of_forall fun q ↦ and_congr_right fun _ ↦ ?_)
  rw [show (q : ℝ) * x - (γ₀ + (m : ℝ)) = ((q : ℝ) * x - γ₀) - (m : ℝ) by ring,
    Real.distInt_sub_intCast]

/-- The inhomogeneous $\psi$-approximable set $W^{\gamma_0}(\psi)$ indexed by
$\gamma_0 \in \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`). -/
def inhomWellApproxCircleSet (γ₀ : UnitAddCircle) (ψ : ℕ → ℝ) : Set ℝ :=
  Quotient.liftOn' γ₀ (fun a ↦ inhomWellApproxSet a ψ) fun a b hab ↦ by
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
    have hb : b = a + (k : ℝ) := by
      have hk' : (k : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hk
      linarith
    rw [hb, inhomWellApproxSet_add_intCast]

/-- Evaluation of `inhomWellApproxCircleSet` at a representative $\gamma_0 \in \mathbb{R}$. -/
@[simp]
theorem inhomWellApproxCircleSet_coe (γ₀ : ℝ) (ψ : ℕ → ℝ) :
    inhomWellApproxCircleSet (γ₀ : UnitAddCircle) ψ = inhomWellApproxSet γ₀ ψ := by
  rfl

/-- The inhomogeneous $\tau$-approximable set
$W^{\gamma_0}(\tau) = W^{\gamma_0}(q \mapsto q^{-\tau})$. -/
noncomputable def inhomWellApproxRpow (γ₀ : ℝ) (τ : ℝ) : Set ℝ :=
  inhomWellApproxSet γ₀ (fun q : ℕ ↦ (q : ℝ) ^ (-τ))

/-- Definitional equality unfolding `inhomWellApproxRpow`. -/
theorem inhomWellApproxRpow_def (γ₀ : ℝ) (τ : ℝ) :
    inhomWellApproxRpow γ₀ τ = inhomWellApproxSet γ₀ (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) := by
  rfl

/-- Membership characterization for `inhomWellApproxRpow`. -/
@[simp, grind =]
theorem mem_inhomWellApproxRpow {γ₀ τ x : ℝ} :
    x ∈ inhomWellApproxRpow γ₀ τ ↔
      ∃ᶠ q : ℕ in atTop, 0 < q ∧ Real.distInt ((q : ℝ) * x - γ₀) < (q : ℝ) ^ (-τ) := by
  rfl

end DiophantineSets

/-! ### Denominator-Window Regularization and Rapid Gauge -/

section Gauge

/-- The denominator-window infimum
$\Phi_\psi(Q) = \inf \{q \psi(q) : q \in \mathbb{N},\ 1 \le q,\ a Q \le q \le b Q\}$. -/
noncomputable def denomWindowInf (ψ : ℕ → ℝ) (a b Q : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ q : ℕ, 1 ≤ q ∧ a * Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ b * Q ∧ y = (q : ℝ) * ψ q}

/-- Definitional equality unfolding `denomWindowInf`. -/
theorem denomWindowInf_def (ψ : ℕ → ℝ) (a b Q : ℝ) :
    denomWindowInf ψ a b Q =
      sInf {y : ℝ |
        ∃ q : ℕ, 1 ≤ q ∧ a * Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ b * Q ∧ y = (q : ℝ) * ψ q} := by
  rfl

/-- Whenever $q \ge 1$ lies in $[a Q, b Q]$ and $\psi$ is nonnegative on positive integers,
$\Phi_\psi(Q) \le q \psi(q)$. -/
theorem denomWindowInf_le_mul_apply {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    {a b Q : ℝ} {q : ℕ} (hq1 : 1 ≤ q) (hqa : a * Q ≤ (q : ℝ)) (hqb : (q : ℝ) ≤ b * Q) :
    denomWindowInf ψ a b Q ≤ (q : ℝ) * ψ q := by
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq1, hqa, hqb, rfl⟩
  rintro _ ⟨m, hm1, _, _, rfl⟩
  exact mul_nonneg (Nat.cast_nonneg m) (hψ m hm1)

/-- If the denominator window $[a Q, b Q] \cap \mathbb{N}_{\ge 1}$ is nonempty and
$\psi(q) \ge \eta > 0$ on that window, then $\Phi_\psi(Q) \ge \eta$. -/
theorem le_denomWindowInf {ψ : ℕ → ℝ} {a b Q η : ℝ}
    (hne : ∃ q : ℕ, 1 ≤ q ∧ a * Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ b * Q)
    (hη : ∀ q : ℕ, 1 ≤ q → a * Q ≤ (q : ℝ) → (q : ℝ) ≤ b * Q → η ≤ (q : ℝ) * ψ q) :
    η ≤ denomWindowInf ψ a b Q := by
  obtain ⟨q₀, hq₀1, hq₀a, hq₀b⟩ := hne
  refine le_csInf ⟨(q₀ : ℝ) * ψ q₀, q₀, hq₀1, hq₀a, hq₀b, rfl⟩ ?_
  rintro _ ⟨q, hq1, hqa, hqb, rfl⟩
  exact hη q hq1 hqa hqb

/-- The rapid gauge $\Psi_\psi(\rho) = c_* \Phi_\psi(\rho^{-1/2})$ attached to an
approximation function $\psi$, window constants $0 < a < b$, and scale factor $c_* > 0$. -/
noncomputable def rapidGaugeOfApprox (ψ : ℕ → ℝ) (a b cStar ρ : ℝ) : ℝ :=
  cStar * denomWindowInf ψ a b (ρ ^ (-(1 / 2 : ℝ)))

/-- Definitional equality unfolding `rapidGaugeOfApprox`. -/
theorem rapidGaugeOfApprox_def (ψ : ℕ → ℝ) (a b cStar ρ : ℝ) :
    rapidGaugeOfApprox ψ a b cStar ρ =
      cStar * denomWindowInf ψ a b (ρ ^ (-(1 / 2 : ℝ))) := by
  rfl

end Gauge

/-! ### The Strong $\Psi$-Rapid Game -/

section StrongPsiRapidGame

/-- A closed ball $B(x, \rho)$ in a metric space $X$, represented by its center and radius. -/
@[ext]
structure RapidBall (X : Type*) where
  /-- Center of the ball. -/
  center : X
  /-- Radius of the ball. -/
  radius : ℝ

namespace RapidBall

/-- The underlying closed metric ball $\{y \in X : d(\mathrm{center}, y) \le \mathrm{radius}\}$. -/
def toSet {X : Type*} [PseudoMetricSpace X] (B : RapidBall X) : Set X :=
  Metric.closedBall B.center B.radius

/-- Definitional equality unfolding `RapidBall.toSet`. -/
theorem toSet_def {X : Type*} [PseudoMetricSpace X] (B : RapidBall X) :
    B.toSet = Metric.closedBall B.center B.radius := by
  rfl

/-- Membership characterization for `RapidBall.toSet`. -/
@[simp, grind =]
theorem mem_toSet_iff {X : Type*} [PseudoMetricSpace X] {B : RapidBall X} {y : X} :
    y ∈ B.toSet ↔ dist y B.center ≤ B.radius := by
  exact Metric.mem_closedBall

/-- When `0 ≤ B.radius`, `B.center` belongs to `B.toSet`. -/
theorem center_mem_toSet {X : Type*} [PseudoMetricSpace X] {B : RapidBall X}
    (hr : 0 ≤ B.radius) : B.center ∈ B.toSet := by
  simp [hr]

/-- When `0 ≤ B.radius`, `B.toSet` is nonempty. -/
theorem nonempty_toSet {X : Type*} [PseudoMetricSpace X] {B : RapidBall X}
    (hr : 0 ≤ B.radius) : B.toSet.Nonempty :=
  ⟨B.center, B.center_mem_toSet hr⟩

/-- `B.toSet` is always closed. -/
theorem isClosed_toSet {X : Type*} [PseudoMetricSpace X] (B : RapidBall X) :
    IsClosed B.toSet := by
  exact Metric.isClosed_closedBall

/-- `B.toSet` is always bounded. -/
theorem isBounded_toSet {X : Type*} [PseudoMetricSpace X] (B : RapidBall X) :
    Bornology.IsBounded B.toSet := by
  exact Metric.isBounded_closedBall

end RapidBall

/-- A move by Bob at stage $n$, consisting of a closed ball $B_n$ and a contraction parameter
$\alpha_n \in (0, \alpha)$. -/
@[ext]
structure BobMove (X : Type*) where
  /-- Closed ball $B_n$ chosen by Bob. -/
  ball : RapidBall X
  /-- Contraction parameter $\alpha_n$ announced by Bob. -/
  alpha : ℝ

/-- Convenience projection for the center of Bob's ball. -/
abbrev BobMove.center {X : Type*} (bm : BobMove X) : X := bm.ball.center

/-- Convenience projection for the radius of Bob's ball. -/
abbrev BobMove.radius {X : Type*} (bm : BobMove X) : ℝ := bm.ball.radius

/-- Convenience projection for the underlying closed ball set of Bob's move. -/
def BobMove.toSet {X : Type*} [PseudoMetricSpace X] (bm : BobMove X) : Set X :=
  bm.ball.toSet

/-- Definitional equality unfolding `BobMove.toSet`. -/
theorem BobMove.toSet_def {X : Type*} [PseudoMetricSpace X] (bm : BobMove X) :
    bm.toSet = bm.ball.toSet := by
  rfl

/-- Membership characterization for `BobMove.toSet`. -/
@[simp, grind =]
theorem BobMove.mem_toSet_iff {X : Type*} [PseudoMetricSpace X] {bm : BobMove X} {y : X} :
    y ∈ bm.toSet ↔ dist y bm.center ≤ bm.radius := by
  exact Metric.mem_closedBall

/-- A move by Alice at stage $n$, consisting of a closed ball $A_n$. -/
@[ext]
structure AliceMove (X : Type*) where
  /-- Closed ball $A_n$ chosen by Alice. -/
  ball : RapidBall X

/-- Convenience projection for the center of Alice's ball. -/
abbrev AliceMove.center {X : Type*} (am : AliceMove X) : X := am.ball.center

/-- Convenience projection for the radius of Alice's ball. -/
abbrev AliceMove.radius {X : Type*} (am : AliceMove X) : ℝ := am.ball.radius

/-- Convenience projection for the underlying closed ball set of Alice's move. -/
def AliceMove.toSet {X : Type*} [PseudoMetricSpace X] (am : AliceMove X) : Set X :=
  am.ball.toSet

/-- Definitional equality unfolding `AliceMove.toSet`. -/
theorem AliceMove.toSet_def {X : Type*} [PseudoMetricSpace X] (am : AliceMove X) :
    am.toSet = am.ball.toSet := by
  rfl

/-- Membership characterization for `AliceMove.toSet`. -/
@[simp, grind =]
theorem AliceMove.mem_toSet_iff {X : Type*} [PseudoMetricSpace X] {am : AliceMove X} {y : X} :
    y ∈ am.toSet ↔ dist y am.center ≤ am.radius := by
  exact Metric.mem_closedBall

/-- Full-history strategy for Alice: at stage $n$, given Bob's moves $B_0, \dots, B_n$ and
Alice's prior moves $A_0, \dots, A_{n-1}$, produces Alice's move $A_n$. -/
abbrev AliceStrategy (X : Type*) : Type _ :=
  (n : ℕ) → (Fin (n + 1) → BobMove X) → (Fin n → AliceMove X) → AliceMove X

/-- Full-history strategy for Bob: produces $B_0$ at stage $0$, and at stage $n + 1$, given
$B_0, \dots, B_n$ and $A_0, \dots, A_n$, produces $B_{n+1}$. -/
structure BobStrategy (X : Type*) where
  /-- Initial move $B_0$ chosen by Bob at stage $0$. -/
  init : BobMove X
  /-- Response move $B_{n+1}$ chosen by Bob after $n + 1$ rounds. -/
  step : (n : ℕ) → (Fin (n + 1) → BobMove X) → (Fin (n + 1) → AliceMove X) → BobMove X

/-- Initial legality condition for Bob's opening move $(B_0, \alpha_0)$ inside $I_0$:
$B_0 \subseteq I_0$, $\rho_0 > 0$, and $0 < \alpha_0 < \alpha$. -/
def IsLegalBobInit {X : Type*} [PseudoMetricSpace X] (α : ℝ) (I₀ : Set X)
    (bm₀ : BobMove X) : Prop :=
  bm₀.toSet ⊆ I₀ ∧ 0 < bm₀.radius ∧ 0 < bm₀.alpha ∧ bm₀.alpha < α

/-- Unfolding equivalence for `IsLegalBobInit`. -/
@[simp, grind =]
theorem isLegalBobInit_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ} {I₀ : Set X}
    {bm₀ : BobMove X} :
    IsLegalBobInit α I₀ bm₀ ↔
      bm₀.toSet ⊆ I₀ ∧ 0 < bm₀.radius ∧ 0 < bm₀.alpha ∧ bm₀.alpha < α := by
  rfl

/-- Legality of Alice's stage-$n$ reply $A_n$ to Bob's move $B_n$:
$A_n \subseteq B_n$, $\rho'_n \ge \alpha_n \rho_n$, and $\rho'_n > 0$. -/
def IsLegalAliceStep {X : Type*} [PseudoMetricSpace X] (bm : BobMove X)
    (am : AliceMove X) : Prop :=
  am.toSet ⊆ bm.toSet ∧ bm.alpha * bm.radius ≤ am.radius ∧ 0 < am.radius

/-- Unfolding equivalence for `IsLegalAliceStep`. -/
@[simp, grind =]
theorem isLegalAliceStep_iff {X : Type*} [PseudoMetricSpace X] {bm : BobMove X}
    {am : AliceMove X} :
    IsLegalAliceStep bm am ↔
      am.toSet ⊆ bm.toSet ∧ bm.alpha * bm.radius ≤ am.radius ∧ 0 < am.radius := by
  rfl

/-- Legality of Bob's stage-$(n + 1)$ reply $B_{n+1}$ to Alice's move $A_n$:
$B_{n+1} \subseteq A_n$, $\rho_{n+1} \ge \beta \rho'_n$, $\rho_{n+1} > 0$, and
$0 < \alpha_{n+1} < \alpha$. -/
def IsLegalBobNext {X : Type*} [PseudoMetricSpace X] (α β : ℝ) (am : AliceMove X)
    (bm' : BobMove X) : Prop :=
  bm'.toSet ⊆ am.toSet ∧ β * am.radius ≤ bm'.radius ∧ 0 < bm'.radius ∧
    0 < bm'.alpha ∧ bm'.alpha < α

/-- Unfolding equivalence for `IsLegalBobNext`. -/
@[simp, grind =]
theorem isLegalBobNext_iff {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {am : AliceMove X}
    {bm' : BobMove X} :
    IsLegalBobNext α β am bm' ↔
      bm'.toSet ⊆ am.toSet ∧ β * am.radius ≤ bm'.radius ∧ 0 < bm'.radius ∧
        0 < bm'.alpha ∧ bm'.alpha < α := by
  rfl

/-- Full legality of an infinite play $(B_n, A_n)_{n \ge 0}$ in the strong $(\alpha, \beta)$ game
on $I_0$. -/
def IsLegalPlay {X : Type*} [PseudoMetricSpace X] (α β : ℝ) (I₀ : Set X)
    (B : ℕ → BobMove X) (A : ℕ → AliceMove X) : Prop :=
  IsLegalBobInit α I₀ (B 0) ∧
    (∀ n : ℕ, IsLegalAliceStep (B n) (A n)) ∧
    (∀ n : ℕ, IsLegalBobNext α β (A n) (B (n + 1)))

/-- Unfolding equivalence for `IsLegalPlay`. -/
theorem isLegalPlay_iff {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {I₀ : Set X}
    {B : ℕ → BobMove X} {A : ℕ → AliceMove X} :
    IsLegalPlay α β I₀ B A ↔
      IsLegalBobInit α I₀ (B 0) ∧
        (∀ n : ℕ, IsLegalAliceStep (B n) (A n)) ∧
        (∀ n : ℕ, IsLegalBobNext α β (A n) (B (n + 1))) := by
  rfl

/-- A strategy $\sigma$ for Alice is legal on $I_0$ if whenever $(B_0, \dots, B_n)$ and
$(A_0, \dots, A_{n-1})$ satisfy the game rules up to stage $n$, $\sigma_n$ produces a legal
move $A_n$. -/
def IsLegalAliceStrategy {X : Type*} [PseudoMetricSpace X] (α β : ℝ) (I₀ : Set X)
    (σ : AliceStrategy X) : Prop :=
  ∀ (n : ℕ) (B : Fin (n + 1) → BobMove X) (A : Fin n → AliceMove X),
    IsLegalBobInit α I₀ (B 0) →
    (∀ k : Fin n, IsLegalAliceStep (B k.castSucc) (A k)) →
    (∀ k : Fin n, IsLegalBobNext α β (A k) (B k.succ)) →
    IsLegalAliceStep (B (Fin.last n)) (σ n B A)

/-- Unfolding equivalence for `IsLegalAliceStrategy`. -/
theorem isLegalAliceStrategy_iff {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {I₀ : Set X}
    {σ : AliceStrategy X} :
    IsLegalAliceStrategy α β I₀ σ ↔
      ∀ (n : ℕ) (B : Fin (n + 1) → BobMove X) (A : Fin n → AliceMove X),
        IsLegalBobInit α I₀ (B 0) →
        (∀ k : Fin n, IsLegalAliceStep (B k.castSucc) (A k)) →
        (∀ k : Fin n, IsLegalBobNext α β (A k) (B k.succ)) →
        IsLegalAliceStep (B (Fin.last n)) (σ n B A) := by
  rfl

/-- Alice's move sequence generated against a fixed sequence
$B : \mathbb{N} \to \mathrm{BobMove}\ X$. -/
def aliceMovesOfSeq {X : Type*} (σ : AliceStrategy X) (B : ℕ → BobMove X) :
    (n : ℕ) → AliceMove X
  | 0 => σ 0 (fun i ↦ B i) Fin.elim0
  | n + 1 => σ (n + 1) (fun i ↦ B i) (fun k : Fin (n + 1) ↦ aliceMovesOfSeq σ B k)

/-- Stage-$0$ equation for `aliceMovesOfSeq`. -/
@[simp]
theorem aliceMovesOfSeq_zero {X : Type*} (σ : AliceStrategy X) (B : ℕ → BobMove X) :
    aliceMovesOfSeq σ B 0 = σ 0 (fun i ↦ B i) Fin.elim0 := by
  simp [aliceMovesOfSeq]

/-- Stage-$(n + 1)$ equation for `aliceMovesOfSeq`. -/
@[simp]
theorem aliceMovesOfSeq_succ {X : Type*} (σ : AliceStrategy X) (B : ℕ → BobMove X) (n : ℕ) :
    aliceMovesOfSeq σ B (n + 1) =
      σ (n + 1) (fun i ↦ B i) (fun k : Fin (n + 1) ↦ aliceMovesOfSeq σ B k) := by
  simp [aliceMovesOfSeq]

/-- General stage-$n$ equation for `aliceMovesOfSeq`. -/
theorem aliceMovesOfSeq_apply {X : Type*} (σ : AliceStrategy X) (B : ℕ → BobMove X) (n : ℕ) :
    aliceMovesOfSeq σ B n =
      σ n (fun i ↦ B i) (fun k : Fin n ↦ aliceMovesOfSeq σ B k) := by
  rcases n with _ | n
  · rw [aliceMovesOfSeq_zero]
    exact congrArg (σ 0 (fun i ↦ B i)) (funext fun k ↦ Fin.elim0 k)
  · exact aliceMovesOfSeq_succ σ B n

/-- Joint play generated by a Bob strategy $\tau$ and an Alice strategy $\sigma$. -/
def playGame {X : Type*} (τ : BobStrategy X) (σ : AliceStrategy X) :
    (n : ℕ) → BobMove X × AliceMove X
  | 0 =>
      let b₀ := τ.init
      let a₀ := σ 0 (fun _ ↦ b₀) Fin.elim0
      (b₀, a₀)
  | n + 1 =>
      let prevB : Fin (n + 1) → BobMove X := fun k ↦ (playGame τ σ k).1
      let prevA : Fin (n + 1) → AliceMove X := fun k ↦ (playGame τ σ k).2
      let bNext := τ.step n prevB prevA
      let allB : Fin (n + 2) → BobMove X := Fin.snoc prevB bNext
      let aNext := σ (n + 1) allB prevA
      (bNext, aNext)

/-- Along any legal play, Bob's closed balls form an antitone nested sequence
$B_0 \supseteq B_1 \supseteq B_2 \supseteq \cdots$. -/
theorem IsLegalPlay.antitone_bob {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {I₀ : Set X}
    {B : ℕ → BobMove X} {A : ℕ → AliceMove X} (hplay : IsLegalPlay α β I₀ B A) :
    Antitone (fun n ↦ (B n).toSet) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  exact (hplay.2.2 n).1.trans (hplay.2.1 n).1

/-- Cantor's nested closed-ball theorem for the strong game: on a complete metric space $X$,
if $(B_n, A_n)$ is a legal play whose radii tend to $0$, then $\bigcap_{n=0}^\infty B_n$
consists of a unique point $x_\infty$. -/
theorem IsLegalPlay.existsUnique_iInter_toSet {X : Type*} [MetricSpace X] [CompleteSpace X]
    {α β : ℝ} {I₀ : Set X} {B : ℕ → BobMove X} {A : ℕ → AliceMove X}
    (hplay : IsLegalPlay α β I₀ B A)
    (hr : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0)) :
    ∃! x : X, x ∈ ⋂ n : ℕ, (B n).toSet := by
  have hr_nonneg : ∀ n : ℕ, 0 ≤ (B n).radius := fun n ↦ by
    rcases n with _ | n
    · exact hplay.1.2.1.le
    · exact (hplay.2.2 n).2.2.1.le
  have hcenter_mem : ∀ n : ℕ, (B n).center ∈ (B n).toSet := fun n ↦
    (B n).ball.center_mem_toSet (hr_nonneg n)
  have hcauchy : CauchySeq (fun n ↦ (B n).center) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_mem : (B m).center ∈ (B N).toSet := hplay.antitone_bob hm (hcenter_mem m)
    have hn_mem : (B n).center ∈ (B N).toSet := hplay.antitone_bob hn (hcenter_mem n)
    have hN_rad : (B N).radius < ε / 2 := by
      have := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nonneg N)] at this
    calc dist (B m).center (B n).center
        ≤ dist (B m).center (B N).center + dist (B n).center (B N).center :=
          dist_triangle_right _ _ _
      _ ≤ (B N).radius + (B N).radius :=
          add_le_add ((B N).mem_toSet_iff.mp hm_mem) ((B N).mem_toSet_iff.mp hn_mem)
      _ = 2 * (B N).radius := by ring
      _ < ε := by linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_all : x ∈ ⋂ n : ℕ, (B n).toSet := mem_iInter.mpr fun n ↦
    (B n).ball.isClosed_toSet.mem_of_tendsto hx
      (eventually_atTop.mpr ⟨n, fun k hk ↦ hplay.antitone_bob hk (hcenter_mem k)⟩)
  refine ⟨x, hx_all, fun y hy ↦ ?_⟩
  rw [← dist_le_zero]
  refine ge_of_tendsto' (by simpa using hr.const_mul 2) fun n ↦ ?_
  have hyb : dist y (B n).center ≤ (B n).radius :=
    (B n).mem_toSet_iff.mp (mem_iInter.mp hy n)
  have hxb : dist x (B n).center ≤ (B n).radius :=
    (B n).mem_toSet_iff.mp (mem_iInter.mp hx_all n)
  calc dist y x ≤ dist y (B n).center + dist x (B n).center := dist_triangle_right y x _
    _ ≤ (B n).radius + (B n).radius := add_le_add hyb hxb
    _ = 2 * (B n).radius := by ring

/-- Bob's $\Psi$-rapidness condition: $\liminf_{n \to \infty} \alpha_n / \Psi(\rho_n) = 0$ in
the extended reals $\overline{\mathbb{R}} = [-\infty, +\infty]$ (avoiding the conditionally
complete lattice totalization $\sup \mathbb{R} = 0$ when $\alpha_n / \Psi(\rho_n) \to +\infty$). -/
def IsPsiRapidPlay {X : Type*} (Ψ : ℝ → ℝ) (B : ℕ → BobMove X) : Prop :=
  Filter.liminf (fun n : ℕ ↦ (((B n).alpha / Ψ (B n).radius : ℝ) : EReal)) atTop = 0

/-- Unfolding equivalence for `IsPsiRapidPlay`. -/
@[simp, grind =]
theorem isPsiRapidPlay_iff {X : Type*} {Ψ : ℝ → ℝ} {B : ℕ → BobMove X} :
    IsPsiRapidPlay Ψ B ↔
      Filter.liminf (fun n : ℕ ↦ (((B n).alpha / Ψ (B n).radius : ℝ) : EReal)) atTop = 0 := by
  rfl

/-- Characterization of `IsPsiRapidPlay` for eventually nonnegative ratio sequences:
$\liminf_{n \to \infty} \alpha_n / \Psi(\rho_n) = 0$ in $\overline{\mathbb{R}}$ iff for every
$\varepsilon > 0$ there are infinitely many stages with
$\alpha_n / \Psi(\rho_n) \le \varepsilon$. -/
theorem isPsiRapidPlay_iff_of_eventually_nonneg {X : Type*} {Ψ : ℝ → ℝ} {B : ℕ → BobMove X}
    (hnn : ∀ᶠ n : ℕ in atTop, 0 ≤ (B n).alpha / Ψ (B n).radius) :
    IsPsiRapidPlay Ψ B ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, (B n).alpha / Ψ (B n).radius ≤ ε := by
  rw [isPsiRapidPlay_iff]
  let u : ℕ → EReal := fun n ↦ (((B n).alpha / Ψ (B n).radius : ℝ) : EReal)
  have h0_le : (0 : EReal) ≤ Filter.liminf u atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault)
      (hnn.mono fun n hn ↦ EReal.coe_nonneg.mpr hn)
  constructor
  · intro hlim ε hε
    by_contra hnot
    have hev : ∀ᶠ n : ℕ in atTop, ε ≤ (B n).alpha / Ψ (B n).radius := by
      have h1 : ∀ᶠ n : ℕ in atTop, ¬ ((B n).alpha / Ψ (B n).radius ≤ ε) :=
        Filter.not_frequently.mp hnot
      exact h1.mono fun _ hn ↦ le_of_not_ge hn
    have hge : (ε : EReal) ≤ Filter.liminf u atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ EReal.coe_le_coe h)
    rw [hlim] at hge
    exact not_lt_of_ge (EReal.coe_le_coe_iff.mp (by simpa using hge)) hε
  · intro hfreq
    refine le_antisymm ?_ h0_le
    refine EReal.le_of_forall_lt_iff_le.mp fun ε hε ↦ ?_
    have hε' : 0 < ε := by exact_mod_cast hε
    exact Filter.liminf_le_of_frequently_le'
      ((hfreq ε hε').mono fun _ h ↦ EReal.coe_le_coe h)

/-- If $\alpha_n / \Psi(\rho_n) \ge c > 0$ for all sufficiently large $n$, then Bob fails the
$\Psi$-rapidness condition. -/
theorem not_isPsiRapidPlay_of_eventually_ge {X : Type*} {Ψ : ℝ → ℝ} {B : ℕ → BobMove X}
    {c : ℝ} (hc : 0 < c) (hge : ∀ᶠ n : ℕ in atTop, c ≤ (B n).alpha / Ψ (B n).radius) :
    ¬ IsPsiRapidPlay Ψ B := by
  rw [isPsiRapidPlay_iff]
  intro hlim
  have hle : (c : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (((B n).alpha / Ψ (B n).radius : ℝ) : EReal)) atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) (hge.mono fun _ h ↦ EReal.coe_le_coe h)
  rw [hlim] at hle
  exact not_lt_of_ge (EReal.coe_le_coe_iff.mp (by simpa using hle)) hc

/-- Alice's winning condition for a legal play $(B_n, A_n)$ with target $S \subseteq X$:
either Bob loses by default because the radii fail to converge to $0$ or because
$\liminf_{n \to \infty} \alpha_n / \Psi(\rho_n) \ne 0$, or the nested balls intersect at a
point of $S$. -/
def AliceWinsPlay {X : Type*} [MetricSpace X] (Ψ : ℝ → ℝ) (S : Set X)
    (B : ℕ → BobMove X) : Prop :=
  (¬ Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0)) ∨
    (¬ IsPsiRapidPlay Ψ B) ∨
    (∃ x ∈ ⋂ n : ℕ, (B n).toSet, x ∈ S)

/-- Unfolding equivalence for `AliceWinsPlay`. -/
@[simp, grind =]
theorem aliceWinsPlay_iff {X : Type*} [MetricSpace X] {Ψ : ℝ → ℝ} {S : Set X}
    {B : ℕ → BobMove X} :
    AliceWinsPlay Ψ S B ↔
      (¬ Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0)) ∨
        (¬ IsPsiRapidPlay Ψ B) ∨
        (∃ x ∈ ⋂ n : ℕ, (B n).toSet, x ∈ S) := by
  rfl

/-- A target set $S \subseteq X$ is *strong $(\Psi, \alpha, \beta)$-rapid winning on $I_0$* if
Alice has a legal strategy on $I_0$ that wins against every legal play of Bob. -/
def IsStrongPsiRapidWinningOn {X : Type*} [MetricSpace X] (Ψ : ℝ → ℝ) (α β : ℝ)
    (I₀ : Set X) (S : Set X) : Prop :=
  ∃ σ : AliceStrategy X, IsLegalAliceStrategy α β I₀ σ ∧
    ∀ B : ℕ → BobMove X,
      IsLegalPlay α β I₀ B (aliceMovesOfSeq σ B) → AliceWinsPlay Ψ S B

/-- Unfolding equivalence for `IsStrongPsiRapidWinningOn`. -/
theorem isStrongPsiRapidWinningOn_iff {X : Type*} [MetricSpace X] {Ψ : ℝ → ℝ} {α β : ℝ}
    {I₀ S : Set X} :
    IsStrongPsiRapidWinningOn Ψ α β I₀ S ↔
      ∃ σ : AliceStrategy X, IsLegalAliceStrategy α β I₀ σ ∧
        ∀ B : ℕ → BobMove X,
          IsLegalPlay α β I₀ B (aliceMovesOfSeq σ B) → AliceWinsPlay Ψ S B := by
  rfl

/-- A target set $S \subseteq X$ is *strong $\Psi$-rapid winning on $I_0$* if there exists
$\alpha > 0$ (with $\alpha < 1$) such that for every sufficiently small $\beta > 0$, $S$ is
strong $(\Psi, \alpha, \beta)$-rapid winning on $I_0$. -/
def IsEventuallyStrongPsiRapidWinningOn {X : Type*} [MetricSpace X] (Ψ : ℝ → ℝ)
    (I₀ : Set X) (S : Set X) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, 0 < β → β < β₀ → IsStrongPsiRapidWinningOn Ψ α β I₀ S

/-- Unfolding equivalence for `IsEventuallyStrongPsiRapidWinningOn`. -/
theorem isEventuallyStrongPsiRapidWinningOn_iff {X : Type*} [MetricSpace X] {Ψ : ℝ → ℝ}
    {I₀ S : Set X} :
    IsEventuallyStrongPsiRapidWinningOn Ψ I₀ S ↔
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
        ∀ β : ℝ, 0 < β → β < β₀ → IsStrongPsiRapidWinningOn Ψ α β I₀ S := by
  rfl

end StrongPsiRapidGame

end Papers.arxiv_2608_25349
