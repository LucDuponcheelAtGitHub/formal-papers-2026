/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SimplexViscosity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Definitions and Basic Properties for the Nonlocal Evolutionary Infinity Laplacian

This file introduces the domain geometry, semicontinuous envelopes, nonlocal infinity Laplace
operator $(\mathcal{L}_\infty)^\alpha$, sub-$\alpha$ growth condition, and Crandall–Lions
viscosity subsolutions, supersolutions, and solutions for the evolutionary equation
$\partial_t u = (\mathcal{L}_\infty)^\alpha u$ and its stationary counterpart
$(\mathcal{L}_\infty)^\alpha u = \tilde{K}$.

## Main declarations

* **Domain geometry**: `timeInf`, `timeSup`, `parabolicDomain`, `spatialProj`, `parabolicCyl`,
  `nbhdCyl`, `reducedBoundary`, `atSpatialInf`.
* **Semicontinuous envelopes**: `uscEnv`, `lscEnv`.
* **Nonlocal infinity Laplacian**: `nonlocalInfLapPos`, `nonlocalInfLapNeg`, `nonlocalInfLap`,
  `HasSubAlphaGrowth`, `nonlocalInfLapNeg_nonpos`, `nonlocalInfLapPos_nonneg`,
  `nonlocalInfLap_neg`.
* **Viscosity solutions**: `patchTestFun`, `IsViscositySubsol`, `IsViscositySupersol`,
  `IsViscositySol`, `isViscositySubsol_iff_strict`, `patchTestFunSpace`,
  `IsStationaryViscositySubsol`, `IsStationaryViscositySupersol`, `IsStationaryViscositySol`.

## Source correspondence (`main.tex`, `arXiv:2609.11311`)

* Section 2.1: `timeInf`, `timeSup`, `parabolicDomain`,
  `spatialProj`, `parabolicCyl`, `nbhdCyl`, `uscEnv`, `lscEnv`, `nonlocalInfLapPos`,
  `nonlocalInfLapNeg`, `nonlocalInfLap`.
* Definition 2.1: `HasSubAlphaGrowth`, `patchTestFun`, `IsViscositySubsol`,
  `IsViscositySupersol`, `IsViscositySol`.
* Remark 2.2: `nonlocalInfLapNeg_nonpos`, `nonlocalInfLapPos_nonneg`.
* Remark 2.3: `isViscositySubsol_iff_strict`.
* Definition 2.4: `patchTestFunSpace`, `IsStationaryViscositySubsol`,
  `IsStationaryViscositySupersol`, `IsStationaryViscositySol`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_11311

section DomainGeometry

variable {n : ℕ}

/-- Initial time $T_0 = \inf \{ t \in \mathbb{R} : (x, t) \in \Omega \}$ of a space-time set
$\Omega \subset \mathbb{R}^n \times \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] def timeInf (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) : ℝ :=
  sInf (Prod.snd '' Ω)

/-- Terminal time $T = \sup \{ t \in \mathbb{R} : (x, t) \in \Omega \}$ of a space-time set
$\Omega \subset \mathbb{R}^n \times \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] def timeSup (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) : ℝ :=
  sSup (Prod.snd '' Ω)

/-- Ambient parabolic slab $D_\Omega = \mathbb{R}^n \times [T_0, T]$. -/
@[expose, nolint defsWithUnderscore]
def parabolicDomain (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Set.univ ×ˢ Set.Icc (timeInf Ω) (timeSup Ω)

/-- Spatial projection $\Omega_E = \{ x \in \mathbb{R}^n : \exists t \in \mathbb{R},\
(x, t) \in \Omega \}$. -/
@[expose, nolint defsWithUnderscore]
def spatialProj (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Prod.fst '' Ω

/-- Space-time cylinder $\mathcal{Q}_T = E \times (T_0, T)$. -/
@[expose, nolint defsWithUnderscore]
def parabolicCyl (E : Set (EuclideanSpace ℝ (Fin n))) (T₀ T : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  E ×ˢ Set.Ioo T₀ T

/-- Local cylindrical neighborhood $Q_r(x, t) = B_r(x) \times (t - r, t + r)$. -/
@[expose, nolint defsWithUnderscore]
def nbhdCyl (x : EuclideanSpace ℝ (Fin n)) (t r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Metric.ball x r ×ˢ Set.Ioo (t - r) (t + r)

/-- Parabolic boundary $\partial \tilde{\Omega} = \partial \Omega \cap
(\mathbb{R}^n \times [T_0, T))$ excluding the top cap $\{t = T\}$. -/
@[expose, nolint defsWithUnderscore]
def reducedBoundary (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  frontier Ω ∩ (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω))

theorem reducedBoundary_def (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    reducedBoundary Ω = frontier Ω ∩ (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)) := rfl

/-- Filter on $\mathbb{R}^n \times \mathbb{R}$ corresponding to $\|x\| \to \infty$ with
$t \in [T_0, T]$. -/
@[expose, nolint defsWithUnderscore]
def atSpatialInf (T₀ T : ℝ) : Filter (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Filter.comap norm Filter.atTop ×ˢ Filter.principal (Set.Icc T₀ T)

theorem atSpatialInf_def (T₀ T : ℝ) :
    atSpatialInf (n := n) T₀ T =
      Filter.comap norm Filter.atTop ×ˢ Filter.principal (Set.Icc T₀ T) := rfl

theorem timeInf_def (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    timeInf Ω = sInf (Prod.snd '' Ω) := rfl

theorem timeSup_def (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    timeSup Ω = sSup (Prod.snd '' Ω) := rfl

theorem parabolicDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    parabolicDomain Ω = Set.univ ×ˢ Set.Icc (timeInf Ω) (timeSup Ω) := rfl

theorem spatialProj_def (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    spatialProj Ω = Prod.fst '' Ω := rfl

theorem parabolicCyl_def (E : Set (EuclideanSpace ℝ (Fin n))) (T₀ T : ℝ) :
    parabolicCyl E T₀ T = E ×ˢ Set.Ioo T₀ T := rfl

theorem nbhdCyl_def (x : EuclideanSpace ℝ (Fin n)) (t r : ℝ) :
    nbhdCyl x t r = Metric.ball x r ×ˢ Set.Ioo (t - r) (t + r) := rfl

private lemma bddBelow_snd_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hbdd : Bornology.IsBounded Ω) : BddBelow (Prod.snd '' Ω) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)
  refine ⟨-R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 : dist p.2 0 ≤ dist p 0 := le_max_right _ _
  have h2 : |p.2| ≤ R := by simpa [Real.dist_eq] using h1.trans (hR hp)
  exact (abs_le.1 h2).1

private lemma bddAbove_snd_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hbdd : Bornology.IsBounded Ω) : BddAbove (Prod.snd '' Ω) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 : dist p.2 0 ≤ dist p 0 := le_max_right _ _
  have h2 : |p.2| ≤ R := by simpa [Real.dist_eq] using h1.trans (hR hp)
  exact (abs_le.1 h2).2

/-- For a nonempty bounded open set $\Omega \subset \mathbb{R}^n \times \mathbb{R}$,
$T_0 < T$. -/
theorem timeInf_lt_timeSup {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    timeInf Ω < timeSup Ω := by
  obtain ⟨⟨x₀, t₀⟩, h₀⟩ := hne
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨r, hr, hball⟩ := hopen (x₀, t₀) h₀
  have hm : (x₀, t₀ - r / 2) ∈ Metric.ball (x₀, t₀) r := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have : t₀ - r / 2 - t₀ = -(r / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hr)]
    linarith
  have hp : (x₀, t₀ + r / 2) ∈ Metric.ball (x₀, t₀) r := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have : t₀ + r / 2 - t₀ = r / 2 := by ring
    rw [this, abs_of_pos (half_pos hr)]
    linarith
  have hle1 : timeInf Ω ≤ t₀ - r / 2 :=
    csInf_le (bddBelow_snd_of_isBounded hbdd) ⟨(x₀, t₀ - r / 2), hball hm, rfl⟩
  have hle2 : t₀ + r / 2 ≤ timeSup Ω :=
    le_csSup (bddAbove_snd_of_isBounded hbdd) ⟨(x₀, t₀ + r / 2), hball hp, rfl⟩
  linarith

/-- Any bounded open set $\Omega$ satisfies $\Omega \subseteq \Omega_E \times (T_0, T)$. -/
theorem subset_spatialProj_prod_Ioo {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    Ω ⊆ spatialProj Ω ×ˢ Set.Ioo (timeInf Ω) (timeSup Ω) := by
  intro ⟨x, t⟩ hxt
  refine ⟨⟨(x, t), hxt, rfl⟩, ?_, ?_⟩
  · rw [Metric.isOpen_iff] at hopen
    obtain ⟨r, hr, hball⟩ := hopen (x, t) hxt
    have hm : (x, t - r / 2) ∈ Metric.ball (x, t) r := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have : t - r / 2 - t = -(r / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hr)]
      linarith
    have hle : timeInf Ω ≤ t - r / 2 :=
      csInf_le (bddBelow_snd_of_isBounded hbdd) ⟨(x, t - r / 2), hball hm, rfl⟩
    linarith
  · rw [Metric.isOpen_iff] at hopen
    obtain ⟨r, hr, hball⟩ := hopen (x, t) hxt
    have hp : (x, t + r / 2) ∈ Metric.ball (x, t) r := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have : t + r / 2 - t = r / 2 := by ring
      rw [this, abs_of_pos (half_pos hr)]
      linarith
    have hle : t + r / 2 ≤ timeSup Ω :=
      le_csSup (bddAbove_snd_of_isBounded hbdd) ⟨(x, t + r / 2), hball hp, rfl⟩
    linarith

/-- Any bounded open set $\Omega$ is contained in $D_\Omega$. -/
theorem subset_parabolicDomain {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    Ω ⊆ parabolicDomain Ω := by
  intro p hp
  have h := subset_spatialProj_prod_Ioo hopen hbdd hp
  exact ⟨trivial, Set.Ioo_subset_Icc_self h.2⟩

/-- For a nonempty open cylinder $\mathcal{Q}_T = E \times (T_0, T)$ with $T_0 < T$,
`timeInf` equals $T_0$. -/
theorem timeInf_parabolicCyl {E : Set (EuclideanSpace ℝ (Fin n))} (hne : E.Nonempty)
    {T₀ T : ℝ} (hT : T₀ < T) :
    timeInf (parabolicCyl E T₀ T) = T₀ := by
  have hsnd : Prod.snd '' parabolicCyl E T₀ T = Set.Ioo T₀ T := by
    ext t
    simp only [parabolicCyl, Set.mem_image, Set.mem_prod, Prod.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨hne, ht⟩⟩
  rw [timeInf_def, hsnd, csInf_Ioo hT]

/-- For a nonempty open cylinder $\mathcal{Q}_T = E \times (T_0, T)$ with $T_0 < T$,
`timeSup` equals $T$. -/
theorem timeSup_parabolicCyl {E : Set (EuclideanSpace ℝ (Fin n))} (hne : E.Nonempty)
    {T₀ T : ℝ} (hT : T₀ < T) :
    timeSup (parabolicCyl E T₀ T) = T := by
  have hsnd : Prod.snd '' parabolicCyl E T₀ T = Set.Ioo T₀ T := by
    ext t
    simp only [parabolicCyl, Set.mem_image, Set.mem_prod, Prod.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨hne, ht⟩⟩
  rw [timeSup_def, hsnd, csSup_Ioo hT]

end DomainGeometry

section EnvelopesAndOperator

variable {n : ℕ}

/-- Upper semicontinuous envelope $u^*$ on $D_\Omega$. -/
@[expose, nolint defsWithUnderscore]
def uscEnv (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  PDE.uscEnvelopeOn (parabolicDomain Ω) u

/-- Lower semicontinuous envelope $v_*$ on $D_\Omega$. -/
@[expose, nolint defsWithUnderscore]
def lscEnv (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  PDE.lscEnvelopeOn (parabolicDomain Ω) v

theorem uscEnv_def (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    uscEnv Ω u p = PDE.uscEnvelopeOn (parabolicDomain Ω) u p := rfl

theorem lscEnv_def (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    lscEnv Ω v p = PDE.lscEnvelopeOn (parabolicDomain Ω) v p := rfl

/-- Positive part $(\mathcal{L}_\infty^+)^\alpha u(x, t) = \sup_{y \ne x}
\frac{u(y, t) - u(x, t)}{\|x - y\|^\alpha}$ of the nonlocal infinity Laplacian. -/
@[expose, nolint defsWithUnderscore]
def nonlocalInfLapPos (α : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  sSup ((fun y ↦ (u (y, t) - u (x, t)) / ‖x - y‖ ^ α) '' {y | y ≠ x})

/-- Negative part $(\mathcal{L}_\infty^-)^\alpha u(x, t) = \inf_{y \ne x}
\frac{u(y, t) - u(x, t)}{\|x - y\|^\alpha}$ of the nonlocal infinity Laplacian. -/
@[expose, nolint defsWithUnderscore]
def nonlocalInfLapNeg (α : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  sInf ((fun y ↦ (u (y, t) - u (x, t)) / ‖x - y‖ ^ α) '' {y | y ≠ x})

/-- Nonlocal infinity Laplacian $(\mathcal{L}_\infty)^\alpha u(x, t) =
(\mathcal{L}_\infty^+)^\alpha u(x, t) + (\mathcal{L}_\infty^-)^\alpha u(x, t)$. -/
@[expose, nolint defsWithUnderscore]
def nonlocalInfLap (α : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  nonlocalInfLapPos α u x t + nonlocalInfLapNeg α u x t

theorem nonlocalInfLapPos_def (α : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nonlocalInfLapPos α u x t =
      sSup ((fun y ↦ (u (y, t) - u (x, t)) / ‖x - y‖ ^ α) '' {y | y ≠ x}) := rfl

theorem nonlocalInfLapNeg_def (α : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nonlocalInfLapNeg α u x t =
      sInf ((fun y ↦ (u (y, t) - u (x, t)) / ‖x - y‖ ^ α) '' {y | y ≠ x}) := rfl

theorem nonlocalInfLap_def (α : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nonlocalInfLap α u x t = nonlocalInfLapPos α u x t + nonlocalInfLapNeg α u x t := rfl

/-- Sub-$\alpha$ growth condition $|u(x, t)| \le C(1 + \|x\|^\beta)$ for all $x \in \mathbb{R}^n$
and $t \in [T_0, T]$ with $C > 0$ and $0 \le \beta < \alpha$. -/
@[expose, nolint defsWithUnderscore]
def HasSubAlphaGrowth (α T₀ T : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧ ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc T₀ T,
    |u (x, t)| ≤ C * (1 + ‖x‖ ^ β)

theorem hasSubAlphaGrowth_iff (α T₀ T : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    HasSubAlphaGrowth α T₀ T u ↔
      ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧ ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc T₀ T,
        |u (x, t)| ≤ C * (1 + ‖x‖ ^ β) := Iff.rfl

/-- Any bounded function on $\mathbb{R}^n \times [T_0, T]$ satisfies `HasSubAlphaGrowth` for every
$\alpha > 0$. -/
theorem hasSubAlphaGrowth_of_bdd {α T₀ T : ℝ} (hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hbdd : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc T₀ T, |u (x, t)| ≤ M) :
    HasSubAlphaGrowth α T₀ T u := by
  refine ⟨max M 1, by positivity, 0, le_rfl, hα, fun x t ht ↦ ?_⟩
  rw [Real.rpow_zero]
  have h1 : |u (x, t)| ≤ max M 1 := (hbdd x t ht).trans (le_max_left M 1)
  have h3 : 1 ≤ max M 1 := le_max_right M 1
  nlinarith

/-- Away from $x$, the difference quotients of a function with sub-$\alpha$ growth are bounded
above and below at any fixed time $t \in [T_0, T]$. -/
theorem bdd_diffQuot_outside_ball {α T₀ T : ℝ} (hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hgrowth : HasSubAlphaGrowth α T₀ T u) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Set.Icc T₀ T) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), r ≤ ‖x - y‖ →
      |(u (y, t) - u (x, t)) / ‖x - y‖ ^ α| ≤ M := by
  obtain ⟨C, hC, β, hβ0, hβα, hbound⟩ := hgrowth
  have hβα_nonpos : β - α ≤ 0 := sub_nonpos.2 hβα.le
  refine ⟨(C + |u (x, t)|) / r ^ α + C * (‖x‖ / r + 1) ^ β * r ^ (β - α),
    fun y hy ↦ ?_⟩
  have hxy_pos : 0 < ‖x - y‖ := hr.trans_le hy
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)]
  have hnum : |u (y, t) - u (x, t)| ≤ C * (1 + ‖y‖ ^ β) + |u (x, t)| :=
    (abs_sub _ _).trans (add_le_add_left (hbound y t ht) _)
  have hny : ‖y‖ ≤ (‖x‖ / r + 1) * ‖x - y‖ := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have h0 := norm_add_le x (y - x)
      rwa [add_sub_cancel, norm_sub_rev] at h0
    have hxr : ‖x‖ ≤ (‖x‖ / r) * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg x)
    linarith
  have hpow : ‖y‖ ^ β ≤ (‖x‖ / r + 1) ^ β * ‖x - y‖ ^ β := by
    rw [← Real.mul_rpow (by positivity) hxy_pos.le]
    exact Real.rpow_le_rpow (norm_nonneg y) hny hβ0
  have hnum2 : C * (1 + ‖y‖ ^ β) + |u (x, t)| ≤
      (C + |u (x, t)|) + C * (‖x‖ / r + 1) ^ β * ‖x - y‖ ^ β := by
    nlinarith
  calc |u (y, t) - u (x, t)| / ‖x - y‖ ^ α
      ≤ ((C + |u (x, t)|) + C * (‖x‖ / r + 1) ^ β * ‖x - y‖ ^ β) / ‖x - y‖ ^ α :=
        div_le_div_of_nonneg_right (hnum.trans hnum2) (Real.rpow_nonneg hxy_pos.le α)
    _ = (C + |u (x, t)|) / ‖x - y‖ ^ α +
          C * (‖x‖ / r + 1) ^ β * (‖x - y‖ ^ β / ‖x - y‖ ^ α) := by ring
    _ = (C + |u (x, t)|) / ‖x - y‖ ^ α +
          C * (‖x‖ / r + 1) ^ β * ‖x - y‖ ^ (β - α) := by
        rw [← Real.rpow_sub hxy_pos]
    _ ≤ (C + |u (x, t)|) / r ^ α +
          C * (‖x‖ / r + 1) ^ β * r ^ (β - α) := by
        have hd1 : (C + |u (x, t)|) / ‖x - y‖ ^ α ≤ (C + |u (x, t)|) / r ^ α :=
          div_le_div₀ (by positivity) le_rfl (Real.rpow_pos_of_pos hr α)
            (Real.rpow_le_rpow hr.le hy hα.le)
        have hd2 : ‖x - y‖ ^ (β - α) ≤ r ^ (β - α) :=
          Real.rpow_le_rpow_of_nonpos hr hy hβα_nonpos
        have hcoeff : 0 ≤ C * (‖x‖ / r + 1) ^ β := by positivity
        nlinarith

private lemma tendsto_sub_alpha_envelope_atTop {α β C a : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβα : β < α) (xnorm : ℝ) (hxnorm : 0 ≤ xnorm) :
    Tendsto (fun R : ℝ ↦ (C * (1 + (xnorm + R) ^ β) + a) / R ^ α) atTop (𝓝 0) := by
  have hβα_neg : β - α < 0 := sub_neg.2 hβα
  have h1 : Tendsto (fun R : ℝ ↦ C * R ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul C
  have h2 : Tendsto (fun R : ℝ ↦ a * R ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul a
  have h3 : Tendsto (fun R : ℝ ↦ (C * 2 ^ β) * R ^ (β - α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (neg_pos.2 hβα_neg)).const_mul (C * 2 ^ β)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun R : ℝ ↦ (-|C|) * R ^ (-α) + a * R ^ (-α) + (-|C| * 2 ^ β) * R ^ (β - α))
    (h := fun R : ℝ ↦ |C| * R ^ (-α) + a * R ^ (-α) + (|C| * 2 ^ β) * R ^ (β - α))
    ?_ ?_ ?_ ?_
  · have h1' : Tendsto (fun R : ℝ ↦ (-|C|) * R ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα).const_mul (-|C|)
    have h3' : Tendsto (fun R : ℝ ↦ (-|C| * 2 ^ β) * R ^ (β - α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (neg_pos.2 hβα_neg)).const_mul (-|C| * 2 ^ β)
    simpa using (h1'.add h2).add h3'
  · have h1'' : Tendsto (fun R : ℝ ↦ |C| * R ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα).const_mul |C|
    have h3'' : Tendsto (fun R : ℝ ↦ (|C| * 2 ^ β) * R ^ (β - α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (neg_pos.2 hβα_neg)).const_mul (|C| * 2 ^ β)
    simpa using (h1''.add h2).add h3''
  · filter_upwards [eventually_ge_atTop (max 1 xnorm)] with R hR
    have hR1 : 1 ≤ R := (le_max_left 1 xnorm).trans hR
    have hxR : xnorm ≤ R := (le_max_right 1 xnorm).trans hR
    have hRpos : 0 < R := by linarith
    have hpow_nonneg : 0 ≤ (xnorm + R) ^ β := Real.rpow_nonneg (by linarith) β
    have hpow : (xnorm + R) ^ β ≤ 2 ^ β * R ^ β := by
      rw [← Real.mul_rpow (by positivity) hRpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hβ0
    have hC1 : -|C| ≤ C := neg_abs_le C
    have hnum : (-|C|) * 1 + a + (-|C| * 2 ^ β) * R ^ β ≤ C * (1 + (xnorm + R) ^ β) + a := by
      nlinarith [abs_nonneg C, show (0 : ℝ) ≤ 2 ^ β by positivity]
    calc (-|C|) * R ^ (-α) + a * R ^ (-α) + (-|C| * 2 ^ β) * R ^ (β - α)
        = ((-|C|) * 1 + a + (-|C| * 2 ^ β) * R ^ β) / R ^ α := by
          rw [Real.rpow_neg hRpos.le, Real.rpow_sub hRpos]; ring
      _ ≤ (C * (1 + (xnorm + R) ^ β) + a) / R ^ α :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hRpos.le α)
  · filter_upwards [eventually_ge_atTop (max 1 xnorm)] with R hR
    have hR1 : 1 ≤ R := (le_max_left 1 xnorm).trans hR
    have hxR : xnorm ≤ R := (le_max_right 1 xnorm).trans hR
    have hRpos : 0 < R := by linarith
    have hpow_nonneg : 0 ≤ (xnorm + R) ^ β := Real.rpow_nonneg (by linarith) β
    have hpow : (xnorm + R) ^ β ≤ 2 ^ β * R ^ β := by
      rw [← Real.mul_rpow (by positivity) hRpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hβ0
    have hC2 : C ≤ |C| := le_abs_self C
    have hnum : C * (1 + (xnorm + R) ^ β) + a ≤ |C| * 1 + a + (|C| * 2 ^ β) * R ^ β := by
      nlinarith [abs_nonneg C, show (0 : ℝ) ≤ 2 ^ β by positivity]
    calc (C * (1 + (xnorm + R) ^ β) + a) / R ^ α
        ≤ (|C| * 1 + a + (|C| * 2 ^ β) * R ^ β) / R ^ α :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hRpos.le α)
      _ = |C| * R ^ (-α) + a * R ^ (-α) + (|C| * 2 ^ β) * R ^ (β - α) := by
          rw [Real.rpow_neg hRpos.le, Real.rpow_sub hRpos]; ring

/-- Slice-wise sub-$\alpha$ growth implies $(\mathcal{L}_\infty^+)^\alpha u(x, t) \ge 0$. -/
theorem nonlocalInfLapPos_nonneg_at_time {α : ℝ} (hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hslice : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
      ∀ y : EuclideanSpace ℝ (Fin n), |u (y, t)| ≤ C * (1 + ‖y‖ ^ β)) :
    0 ≤ nonlocalInfLapPos α u x t := by
  by_cases hn : n = 0
  · subst hn
    have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x} = ∅ := by
      ext y; simp [Subsingleton.elim y x]
    simp [nonlocalInfLapPos_def, hemp]
  · have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
    obtain ⟨i₀⟩ := hne
    have he₁ : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
    set S := (fun y ↦ (u (y, t) - u (x, t)) / ‖x - y‖ ^ α) '' {y | y ≠ x}
    by_cases hbdd : BddAbove S
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨C, hC, β, hβ0, hβα, hbound⟩ := hslice
      have ht_inf := tendsto_sub_alpha_envelope_atTop (C := -C) (a := -u (x, t))
        hα hβ0 hβα ‖x‖ (norm_nonneg x)
      obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 ht_inf ε hε
      let R₀ := max R 1
      have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      let y := x + R₀ • EuclideanSpace.single i₀ (1 : ℝ)
      have hxy : ‖x - y‖ = R₀ := by
        simp [y, norm_smul, he₁, abs_of_pos hR₀_pos]
      have hy_ne : y ≠ x := by
        intro h; rw [h, sub_self, norm_zero] at hxy; linarith
      have hny : ‖y‖ ≤ ‖x‖ + R₀ := by
        simpa [y, norm_smul, he₁, abs_of_pos hR₀_pos] using
          norm_add_le x (R₀ • EuclideanSpace.single i₀ (1 : ℝ))
      have hpowy : ‖y‖ ^ β ≤ (‖x‖ + R₀) ^ β :=
        Real.rpow_le_rpow (norm_nonneg y) hny hβ0
      have hbound_y : (-C) * (1 + (‖x‖ + R₀) ^ β) + (-u (x, t)) ≤ u (y, t) - u (x, t) := by
        have := (abs_le.1 (hbound y)).1
        nlinarith
      have hR₀_lt := hR R₀ (le_max_left R 1)
      rw [Real.dist_eq, sub_zero] at hR₀_lt
      have hquot_ge : 0 ≤ (u (y, t) - u (x, t)) / ‖x - y‖ ^ α + ε := by
        rw [hxy]
        have h1 : (-C * (1 + (‖x‖ + R₀) ^ β) + -u (x, t)) / R₀ ^ α ≤
            (u (y, t) - u (x, t)) / R₀ ^ α :=
          div_le_div_of_nonneg_right hbound_y (Real.rpow_nonneg hR₀_pos.le α)
        have h2 : -ε < (-C * (1 + (‖x‖ + R₀) ^ β) + -u (x, t)) / R₀ ^ α :=
          (abs_lt.1 hR₀_lt).1
        linarith
      have hcs : (u (y, t) - u (x, t)) / ‖x - y‖ ^ α ≤ nonlocalInfLapPos α u x t :=
        le_csSup hbdd ⟨y, hy_ne, rfl⟩
      linarith
    · rw [nonlocalInfLapPos_def, Real.sSup_of_not_bddAbove hbdd]

/-- Remark `rmk:posneg` (part 1): under sub-$\alpha$ growth,
$(\mathcal{L}_\infty^-)^\alpha u(x, t) \le 0$. -/
theorem nonlocalInfLapNeg_nonpos {α T₀ T : ℝ} (hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hgrowth : HasSubAlphaGrowth α T₀ T u)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Set.Icc T₀ T) :
    nonlocalInfLapNeg α u x t ≤ 0 := by
  by_cases hn : n = 0
  · subst hn
    have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x} = ∅ := by
      ext y; simp [Subsingleton.elim y x]
    simp [nonlocalInfLapNeg_def, hemp]
  · have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
    obtain ⟨i₀⟩ := hne
    have he₁ : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
    set S := (fun y ↦ (u (y, t) - u (x, t)) / ‖x - y‖ ^ α) '' {y | y ≠ x}
    by_cases hbdd : BddBelow S
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨C, hC, β, hβ0, hβα, hbound⟩ := hgrowth
      have ht_inf := tendsto_sub_alpha_envelope_atTop (C := C) (a := -u (x, t))
        hα hβ0 hβα ‖x‖ (norm_nonneg x)
      obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 ht_inf ε hε
      let R₀ := max R 1
      have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      let y := x + R₀ • EuclideanSpace.single i₀ (1 : ℝ)
      have hxy : ‖x - y‖ = R₀ := by
        simp [y, norm_smul, he₁, abs_of_pos hR₀_pos]
      have hy_ne : y ≠ x := by
        intro h; rw [h, sub_self, norm_zero] at hxy; linarith
      have hny : ‖y‖ ≤ ‖x‖ + R₀ := by
        simpa [y, norm_smul, he₁, abs_of_pos hR₀_pos] using
          norm_add_le x (R₀ • EuclideanSpace.single i₀ (1 : ℝ))
      have hpowy : ‖y‖ ^ β ≤ (‖x‖ + R₀) ^ β :=
        Real.rpow_le_rpow (norm_nonneg y) hny hβ0
      have hbound_y : u (y, t) - u (x, t) ≤ C * (1 + (‖x‖ + R₀) ^ β) + (-u (x, t)) := by
        have := (abs_le.1 (hbound y t ht)).2
        nlinarith
      have hR₀_lt := hR R₀ (le_max_left R 1)
      rw [Real.dist_eq, sub_zero] at hR₀_lt
      have hquot_le : (u (y, t) - u (x, t)) / ‖x - y‖ ^ α ≤ 0 + ε := by
        rw [hxy]
        calc (u (y, t) - u (x, t)) / R₀ ^ α
            ≤ (C * (1 + (‖x‖ + R₀) ^ β) + (-u (x, t))) / R₀ ^ α :=
              div_le_div_of_nonneg_right hbound_y (Real.rpow_nonneg hR₀_pos.le α)
          _ ≤ |(C * (1 + (‖x‖ + R₀) ^ β) + (-u (x, t))) / R₀ ^ α| := le_abs_self _
          _ ≤ 0 + ε := by linarith
      exact (csInf_le hbdd ⟨y, hy_ne, rfl⟩).trans hquot_le
    · rw [nonlocalInfLapNeg_def, Real.sInf_of_not_bddBelow hbdd]

/-- Remark `rmk:posneg` (part 2): under sub-$\alpha$ growth,
$0 \le (\mathcal{L}_\infty^+)^\alpha u(x, t)$. -/
theorem nonlocalInfLapPos_nonneg {α T₀ T : ℝ} (hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hgrowth : HasSubAlphaGrowth α T₀ T u)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Set.Icc T₀ T) :
    0 ≤ nonlocalInfLapPos α u x t := by
  obtain ⟨C, hC, β, hβ0, hβα, hbound⟩ := hgrowth
  exact nonlocalInfLapPos_nonneg_at_time hα x t ⟨C, hC, β, hβ0, hβα, fun y ↦ hbound y t ht⟩

/-- Negation identity
$(\mathcal{L}_\infty)^\alpha (-u)(x, t) = -(\mathcal{L}_\infty)^\alpha u(x, t)$. -/
theorem nonlocalInfLap_neg (α : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nonlocalInfLap α (-u) x t = -nonlocalInfLap α u x t := by
  have himg : ((fun y ↦ ((-u) (y, t) - (-u) (x, t)) / ‖x - y‖ ^ α) '' {y | y ≠ x}) =
      -((fun y ↦ (u (y, t) - u (x, t)) / ‖x - y‖ ^ α) '' {y | y ≠ x}) := by
    rw [← Set.image_neg_eq_neg]
    ext z; simp only [Set.mem_image, Pi.neg_apply]; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by ring⟩
  have hpos : nonlocalInfLapPos α (-u) x t = -nonlocalInfLapNeg α u x t := by
    rw [nonlocalInfLapPos_def, nonlocalInfLapNeg_def, himg, Real.sSup_neg]
  have hneg : nonlocalInfLapNeg α (-u) x t = -nonlocalInfLapPos α u x t := by
    rw [nonlocalInfLapNeg_def, nonlocalInfLapPos_def, himg, Real.sInf_neg]
  rw [nonlocalInfLap_def, nonlocalInfLap_def, hpos, hneg]
  ring

/-- Patched test function $\varphi_N(x, t) = \varphi(x, t)$ on $N \times I$ and $u(x, t)$
elsewhere (Eq. (2.8)). -/
@[expose, nolint defsWithUnderscore]
def patchTestFun (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (N : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  @ite _ (p ∈ N ×ˢ I) (Classical.propDecidable _) (φ p) (u p)

theorem patchTestFun_def (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (N : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    patchTestFun u N I φ p = @ite _ (p ∈ N ×ˢ I) (Classical.propDecidable _) (φ p) (u p) := rfl

/-- Stationary patched test function $\varphi_N(x) = \varphi(x)$ on $N$ and $u(x)$ elsewhere. -/
@[expose, nolint defsWithUnderscore]
def patchTestFunSpace (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @ite _ (x ∈ N) (Classical.propDecidable _) (φ x) (u x)

theorem patchTestFun_of_mem {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hp : (x, t) ∈ N ×ˢ I) :
    patchTestFun u N I φ (x, t) = φ (x, t) :=
  ite_eq_left hp

theorem patchTestFun_of_notMem {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hp : (x, t) ∉ N ×ˢ I) :
    patchTestFun u N I φ (x, t) = u (x, t) :=
  ite_eq_right (fun h ↦ False.elim (absurd h hp))

theorem patchTestFunSpace_of_mem {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ N) :
    patchTestFunSpace u N φ x = φ x :=
  ite_eq_left hx

theorem patchTestFunSpace_of_notMem {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ N) :
    patchTestFunSpace u N φ x = u x :=
  ite_eq_right (fun h ↦ False.elim (absurd h hx))

/-- Definition `def:viscsol` (subsolution): $u$ is a viscosity subsolution of
$\partial_t u - (\mathcal{L}_\infty)^\alpha u = K$ in $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def IsViscositySubsol (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (K : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
  HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) u ∧
  ∀ x₀ t₀, (x₀, t₀) ∈ Ω →
    ∀ (N : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ),
      IsOpen N → IsOpen I → (x₀, t₀) ∈ N ×ˢ I → N ×ˢ I ⊆ Ω →
      ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        ContDiffOn ℝ 1 φ (N ×ˢ I) →
        φ (x₀, t₀) = u (x₀, t₀) →
        (∀ p ∈ N ×ˢ I, u p ≤ φ p) →
        BddAbove ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
          patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) →
        deriv (fun t ↦ φ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ ≤ K

/-- Definition `def:viscsol` (supersolution): $u$ is a viscosity supersolution of
$\partial_t u - (\mathcal{L}_\infty)^\alpha u = K$ in $\Omega$ iff $-u$ is a viscosity subsolution
with right-hand side $-K$. -/
@[expose, nolint defsWithUnderscore]
def IsViscositySupersol (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (K : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  IsViscositySubsol α Ω (-K) (-u)

theorem isViscositySupersol_def (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (K : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsViscositySupersol α Ω K u = IsViscositySubsol α Ω (-K) (-u) := rfl

/-- Definition `def:viscsol` (solution): $u$ is a viscosity solution of
$\partial_t u - (\mathcal{L}_\infty)^\alpha u = K$ in $\Omega$ iff it is both a viscosity
subsolution and a viscosity supersolution. -/
@[expose, nolint defsWithUnderscore]
def IsViscositySol (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (K : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  IsViscositySubsol α Ω K u ∧ IsViscositySupersol α Ω K u

/-- Definition `def:viscsolspace` (stationary subsolution): $u$ is a viscosity subsolution of
$(\mathcal{L}_\infty)^\alpha u = \tilde{K}$ in $E \subset \mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore]
def IsStationaryViscositySubsol (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  UpperSemicontinuousOn u E ∧
  (∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧ ∀ x : EuclideanSpace ℝ (Fin n), |u x| ≤ C * (1 + ‖x‖ ^ β)) ∧
  ∀ x₀ ∈ E, ∀ N : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen N → x₀ ∈ N → N ⊆ E →
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 φ N →
      φ x₀ = u x₀ →
      (∀ x ∈ N, u x ≤ φ x) →
      BddAbove ((fun y ↦ (patchTestFunSpace u N φ y -
        patchTestFunSpace u N φ x₀) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) →
      K ≤ nonlocalInfLap α (fun p ↦ patchTestFunSpace u N φ p.1) x₀ 0

/-- Definition `def:viscsolspace` (stationary supersolution). -/
@[expose, nolint defsWithUnderscore]
def IsStationaryViscositySupersol (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsStationaryViscositySubsol α E (-K) (-u)

/-- Definition `def:viscsolspace` (stationary solution). -/
@[expose, nolint defsWithUnderscore]
def IsStationaryViscositySol (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsStationaryViscositySubsol α E K u ∧ IsStationaryViscositySupersol α E K u

/-- Finiteness (`BddAbove` and `BddBelow`) of the difference quotients of `patchTestFun` on a
ball neighborhood `Metric.ball x₀ r ×ˢ I` when $\varphi$ is $C^1$ on `Metric.closedBall x₀ r ×ˢ I`,
$\varphi(x_0, t_0) = u(x_0, t_0)$, and $u$ has sub-$\alpha$ growth. -/
theorem bdd_diffQuot_patchTestFun_of_closedBall {α T₀ T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hgrowth : HasSubAlphaGrowth α T₀ T u)
    {I : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r : ℝ} (hr : 0 < r) (ht₀ : t₀ ∈ I)
    (ht₀_slab : t₀ ∈ Set.Icc T₀ T)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Metric.closedBall x₀ r ×ˢ I))
    (htouch : φ (x₀, t₀) = u (x₀, t₀)) :
    BddAbove ((fun y ↦
      (patchTestFun u (Metric.ball x₀ r) I φ (y, t₀) -
        patchTestFun u (Metric.ball x₀ r) I φ (x₀, t₀)) /
      ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) ∧
    BddBelow ((fun y ↦
      (patchTestFun u (Metric.ball x₀ r) I φ (y, t₀) -
        patchTestFun u (Metric.ball x₀ r) I φ (x₀, t₀)) /
      ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
  have hcomp : ContDiffOn ℝ 1 (fun y ↦ φ (y, t₀)) (Metric.closedBall x₀ r) :=
    hφ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy ↦ ⟨hy, ht₀⟩)
  have hdiff : DifferentiableAt ℝ (fun y ↦ φ (y, t₀)) x₀ :=
    (hcomp.differentiableOn one_ne_zero x₀ (Metric.mem_closedBall_self hr.le)).differentiableAt
      (Metric.closedBall_mem_nhds x₀ hr)
  obtain ⟨K₀, hev_lip⟩ := hdiff.hasFDerivAt.isBigO_sub.bound
  let K := max K₀ 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  obtain ⟨r₂, hr₂, hball_lip⟩ := Metric.eventually_nhds_iff.1 hev_lip
  let ρ := min (min r r₂) 1
  have hρ : 0 < ρ := lt_min (lt_min hr hr₂) zero_lt_one
  obtain ⟨Mout, hMout⟩ := bdd_diffQuot_outside_ball hα0 hgrowth x₀ ht₀_slab hρ
  obtain ⟨Mball, hMball⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    hcomp.continuousOn
  let M := max (max Mout K) ((Mball + |φ (x₀, t₀)|) / ρ ^ α)
  have hM : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ x₀ →
      |(patchTestFun u (Metric.ball x₀ r) I φ (y, t₀) -
        patchTestFun u (Metric.ball x₀ r) I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α| ≤ M := by
    intro y hy
    have hxy_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
    have hpatch_x₀ : patchTestFun u (Metric.ball x₀ r) I φ (x₀, t₀) = φ (x₀, t₀) :=
      patchTestFun_of_mem ⟨Metric.mem_ball_self hr, ht₀⟩
    by_cases hy_ball : y ∈ Metric.ball x₀ r
    · have hpatch_y : patchTestFun u (Metric.ball x₀ r) I φ (y, t₀) = φ (y, t₀) :=
        patchTestFun_of_mem ⟨hy_ball, ht₀⟩
      rw [hpatch_y, hpatch_x₀]
      by_cases hyρ : ‖x₀ - y‖ < ρ
      · have hyr₂ : dist y x₀ < r₂ := by
          rw [dist_eq_norm, norm_sub_rev]
          exact hyρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hlip₀ : |φ (y, t₀) - φ (x₀, t₀)| ≤ K₀ * ‖x₀ - y‖ := by
          simpa [Real.norm_eq_abs, norm_sub_rev, abs_sub_comm] using hball_lip hyr₂
        have hlip_y : |φ (y, t₀) - φ (x₀, t₀)| ≤ K * ‖x₀ - y‖ :=
          hlip₀.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (norm_nonneg _))
        have hxy_le1 : ‖x₀ - y‖ ≤ 1 := (hyρ.trans_le (min_le_right _ _)).le
        have hpow_ge : ‖x₀ - y‖ ≤ ‖x₀ - y‖ ^ α := by
          calc ‖x₀ - y‖ = ‖x₀ - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ‖x₀ - y‖ ^ α := Real.rpow_le_rpow_of_exponent_ge hxy_pos hxy_le1 hα1
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)]
        calc |φ (y, t₀) - φ (x₀, t₀)| / ‖x₀ - y‖ ^ α
            ≤ (K * ‖x₀ - y‖) / ‖x₀ - y‖ ^ α :=
              div_le_div_of_nonneg_right hlip_y (Real.rpow_nonneg hxy_pos.le α)
          _ ≤ (K * ‖x₀ - y‖) / ‖x₀ - y‖ :=
              div_le_div_of_nonneg_left (mul_nonneg hKpos.le hxy_pos.le) hxy_pos hpow_ge
          _ = K := mul_div_cancel_right₀ _ hxy_pos.ne'
          _ ≤ max Mout K := le_max_right _ _
          _ ≤ M := le_max_left _ _
      · push Not at hyρ
        have hy_cb : y ∈ Metric.closedBall x₀ r := Metric.ball_subset_closedBall hy_ball
        have hby : |φ (y, t₀)| ≤ Mball := by
          simpa [Real.norm_eq_abs] using hMball y hy_cb
        have hMball0 : 0 ≤ Mball := (abs_nonneg _).trans hby
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)]
        have hnum : |φ (y, t₀) - φ (x₀, t₀)| ≤ Mball + |φ (x₀, t₀)| :=
          (abs_sub _ _).trans (add_le_add_left hby _)
        calc |φ (y, t₀) - φ (x₀, t₀)| / ‖x₀ - y‖ ^ α
            ≤ (Mball + |φ (x₀, t₀)|) / ρ ^ α :=
              div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hρ α)
                (Real.rpow_le_rpow hρ.le hyρ hα0.le)
          _ ≤ M := le_max_right _ _
    · have hpatch_y : patchTestFun u (Metric.ball x₀ r) I φ (y, t₀) = u (y, t₀) :=
        patchTestFun_of_notMem (fun h ↦ hy_ball h.1)
      have hyρ : ρ ≤ ‖x₀ - y‖ := by
        have h1 : r ≤ ‖x₀ - y‖ := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy_ball
          exact hy_ball
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans h1
      rw [hpatch_y, hpatch_x₀, htouch]
      exact (hMout y hyρ).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.1 (hM y hy)).2⟩,
    ⟨-M, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.1 (hM y hy)).1⟩⟩

private lemma nonlocalInfLap_mono_patchTestFun_ball {α T₀ T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hgrowth : HasSubAlphaGrowth α T₀ T u)
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r : ℝ} (hr : 0 < r) (hxI : (x₀, t₀) ∈ N ×ˢ I)
    (ht₀_slab : t₀ ∈ Set.Icc T₀ T)
    (hcb_sub : Metric.closedBall x₀ r ×ˢ Metric.ball t₀ r ⊆ N ×ˢ I)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I))
    (heq : φ (x₀, t₀) = u (x₀, t₀)) (hle : ∀ p ∈ N ×ˢ I, u p ≤ φ p)
    (hSN : BddAbove ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
      patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀})) :
    nonlocalInfLap α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ ≤
      nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ := by
  by_cases hn : n = 0
  · subst hn
    have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x₀} = ∅ := by
      ext y; simp [Subsingleton.elim y x₀]
    simp [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def, hemp]
  · have hne : ({y : EuclideanSpace ℝ (Fin n) | y ≠ x₀}).Nonempty := by
      have hpos : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
      obtain ⟨i₀⟩ := hpos
      refine ⟨x₀ + EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
      intro h; have := congr_arg (fun z ↦ z i₀) h; simp at this
    have hBJ_sub_NI : Metric.ball x₀ r ×ˢ Metric.ball t₀ r ⊆ N ×ˢ I :=
      (Set.prod_mono Metric.ball_subset_closedBall subset_rfl).trans hcb_sub
    have hbnd0 := bdd_diffQuot_patchTestFun_of_closedBall hα0 hα1 hgrowth hr
      (Metric.mem_ball_self hr) ht₀_slab (hφ.mono hcb_sub) heq
    have hle_pt : ∀ y : EuclideanSpace ℝ (Fin n),
        patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) ≤
          patchTestFun u N I φ (y, t₀) := by
      intro y
      by_cases hyB : y ∈ Metric.ball x₀ r
      · have hyN : y ∈ N :=
          (Set.mem_prod.1 (hBJ_sub_NI (Set.mk_mem_prod hyB (Metric.mem_ball_self hr)))).1
        have h1 := patchTestFun_of_mem (u := u) (φ := φ) (x := y) (t := t₀)
          (Set.mk_mem_prod hyB (Metric.mem_ball_self hr))
        have h2 := patchTestFun_of_mem (u := u) (φ := φ) (x := y) (t := t₀)
          (Set.mk_mem_prod hyN hxI.2)
        rw [h1, h2]
      · have h1 := patchTestFun_of_notMem (u := u) (φ := φ) (x := y) (t := t₀)
          (I := Metric.ball t₀ r) (fun h ↦ hyB h.1)
        by_cases hyN : y ∈ N
        · have h2 := patchTestFun_of_mem (u := u) (φ := φ) (x := y) (t := t₀)
            (Set.mk_mem_prod hyN hxI.2)
          rw [h1, h2]
          exact hle (y, t₀) (Set.mk_mem_prod hyN hxI.2)
        · have h2 := patchTestFun_of_notMem (u := u) (φ := φ) (x := y) (t := t₀)
            (I := I) (fun h ↦ hyN h.1)
          rw [h1, h2]
    have heq_pt : patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀) =
        patchTestFun u N I φ (x₀, t₀) := by
      have h1 := patchTestFun_of_mem (u := u) (φ := φ) (x := x₀) (t := t₀)
        (Set.mk_mem_prod (Metric.mem_ball_self hr) (Metric.mem_ball_self hr))
      have h2 := patchTestFun_of_mem (u := u) (φ := φ) (x := x₀) (t := t₀) hxI
      rw [h1, h2]
    have hneg_le : nonlocalInfLapNeg α
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ ≤
        nonlocalInfLapNeg α (patchTestFun u N I φ) x₀ t₀ := by
      rw [nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
      refine le_csInf (hne.image (fun y ↦ (patchTestFun u N I φ (y, t₀) -
        patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α)) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      have hq : (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀)) /
          ‖x₀ - y‖ ^ α ≤
          (patchTestFun u N I φ (y, t₀) - patchTestFun u N I φ (x₀, t₀)) /
          ‖x₀ - y‖ ^ α := by
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) α)
        linarith [hle_pt y]
      exact (csInf_le hbnd0.2 ⟨y, hy, rfl⟩).trans hq
    have hpos_le : nonlocalInfLapPos α
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ ≤
        nonlocalInfLapPos α (patchTestFun u N I φ) x₀ t₀ := by
      rw [nonlocalInfLapPos_def, nonlocalInfLapPos_def]
      refine csSup_le (hne.image (fun y ↦
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀)) /
          ‖x₀ - y‖ ^ α)) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      have hq : (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀)) /
          ‖x₀ - y‖ ^ α ≤
          (patchTestFun u N I φ (y, t₀) - patchTestFun u N I φ (x₀, t₀)) /
          ‖x₀ - y‖ ^ α := by
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) α)
        linarith [hle_pt y]
      exact hq.trans (le_csSup hSN ⟨y, hy, rfl⟩)
    exact add_le_add hpos_le hneg_le

private lemma nonlocalInfLap_patchTestFun_add_quartic_le {α T₀ T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hgrowth : HasSubAlphaGrowth α T₀ T u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r ε : ℝ} (hr : 0 < r) (hr_lt1 : r < 1) (hε : 0 < ε)
    (ht₀_slab : t₀ ∈ Set.Icc T₀ T)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Metric.closedBall x₀ r ×ˢ Metric.ball t₀ r))
    (heq : φ (x₀, t₀) = u (x₀, t₀)) :
    nonlocalInfLap α
      (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r)
        (fun p ↦ φ p + ε * (‖p.1 - x₀‖ ^ 2) ^ 2 + ε * (p.2 - t₀) ^ 2)) x₀ t₀ ≤
      nonlocalInfLap α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ +
        2 * ε := by
  let φε : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ φ p + ε * (‖p.1 - x₀‖ ^ 2) ^ 2 + ε * (p.2 - t₀) ^ 2
  have hnorm_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hφε_cd : ContDiffOn ℝ 1 φε (Metric.closedBall x₀ r ×ˢ Metric.ball t₀ r) :=
    (hφ.add (contDiff_const.contDiffOn.mul ((hnorm_cd.comp contDiff_fst).pow 2).contDiffOn)).add
      (contDiff_const.contDiffOn.mul ((contDiff_snd.sub contDiff_const).pow 2).contDiffOn)
  have hφε_eq : φε (x₀, t₀) = u (x₀, t₀) := by simp [φε, heq]
  have hbnd0 := bdd_diffQuot_patchTestFun_of_closedBall hα0 hα1 hgrowth hr
    (Metric.mem_ball_self hr) ht₀_slab hφ heq
  have hbnd_φε := bdd_diffQuot_patchTestFun_of_closedBall hα0 hα1 hgrowth hr
    (Metric.mem_ball_self hr) ht₀_slab hφε_cd hφε_eq
  by_cases hn : n = 0
  · subst hn
    have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x₀} = ∅ := by
      ext y; simp [Subsingleton.elim y x₀]
    simp [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def, hemp]
    linarith
  · have hne : ({y : EuclideanSpace ℝ (Fin n) | y ≠ x₀}).Nonempty := by
      have hpos : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
      obtain ⟨i₀⟩ := hpos
      refine ⟨x₀ + EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
      intro h; have := congr_arg (fun z ↦ z i₀) h; simp at this
    have hpt_le_eps : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ x₀ →
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (x₀, t₀)) /
          ‖x₀ - y‖ ^ α ≤
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀)) /
          ‖x₀ - y‖ ^ α + ε := by
      intro y hy
      have hpt_x : patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (x₀, t₀) =
          φ (x₀, t₀) := by
        have h := patchTestFun_of_mem (u := u) (φ := φε) (x := x₀) (t := t₀)
          ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
        simpa [φε] using h
      have hpt0_x : patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀) =
          φ (x₀, t₀) :=
        patchTestFun_of_mem (x := x₀) (t := t₀)
          ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
      by_cases hyB : y ∈ Metric.ball x₀ r
      · have hpt_y : patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (y, t₀) =
            φ (y, t₀) + ε * (‖y - x₀‖ ^ 2) ^ 2 := by
          have h := patchTestFun_of_mem (u := u) (φ := φε) (x := y) (t := t₀)
            ⟨hyB, Metric.mem_ball_self hr⟩
          simpa [φε] using h
        have hpt0_y : patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) =
            φ (y, t₀) :=
          patchTestFun_of_mem (x := y) (t := t₀) ⟨hyB, Metric.mem_ball_self hr⟩
        rw [hpt_y, hpt_x, hpt0_y, hpt0_x]
        have hxy_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
        have hxy_lt1 : ‖x₀ - y‖ < 1 := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hyB
          exact hyB.trans hr_lt1
        have h4_le : (‖y - x₀‖ ^ 2) ^ 2 ≤ ‖x₀ - y‖ ^ α := by
          rw [norm_sub_rev]
          calc (‖x₀ - y‖ ^ 2) ^ 2 = ‖x₀ - y‖ ^ (4 : ℕ) := by ring
            _ = ‖x₀ - y‖ ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
            _ ≤ ‖x₀ - y‖ ^ α :=
                Real.rpow_le_rpow_of_exponent_ge hxy_pos hxy_lt1.le (by linarith)
        have herr : ε * (‖y - x₀‖ ^ 2) ^ 2 / ‖x₀ - y‖ ^ α ≤ ε := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hxy_pos α)]
          nlinarith
        have hsplit : (φ (y, t₀) + ε * (‖y - x₀‖ ^ 2) ^ 2 - φ (x₀, t₀)) / ‖x₀ - y‖ ^ α =
            (φ (y, t₀) - φ (x₀, t₀)) / ‖x₀ - y‖ ^ α +
              ε * (‖y - x₀‖ ^ 2) ^ 2 / ‖x₀ - y‖ ^ α := by ring
        linarith
      · have hpt_y : patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (y, t₀) =
            patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) := by
          have h1 := patchTestFun_of_notMem (u := u) (φ := φε) (x := y) (t := t₀)
            (I := Metric.ball t₀ r) (fun h ↦ hyB h.1)
          have h2 := patchTestFun_of_notMem (u := u) (φ := φ) (x := y) (t := t₀)
            (I := Metric.ball t₀ r) (fun h ↦ hyB h.1)
          linarith
        rw [hpt_y, hpt_x, hpt0_x]
        linarith
    have hpos_le : nonlocalInfLapPos α
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε) x₀ t₀ ≤
        nonlocalInfLapPos α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ + ε := by
      rw [nonlocalInfLapPos_def, nonlocalInfLapPos_def]
      refine csSup_le (hne.image (fun y ↦
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (x₀, t₀)) /
          ‖x₀ - y‖ ^ α)) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      have hbase : (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀)) /
          ‖x₀ - y‖ ^ α ≤
          sSup ((fun z ↦ (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (z, t₀) -
            patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀)) /
            ‖x₀ - z‖ ^ α) '' {z | z ≠ x₀}) :=
        le_csSup hbnd0.1 ⟨y, hy, rfl⟩
      linarith [hpt_le_eps y hy]
    have hneg_le : nonlocalInfLapNeg α
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε) x₀ t₀ ≤
        nonlocalInfLapNeg α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ + ε := by
      rw [nonlocalInfLapNeg_def, nonlocalInfLapNeg_def, ← sub_le_iff_le_add]
      refine le_csInf (hne.image (fun y ↦
        (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (x₀, t₀)) /
          ‖x₀ - y‖ ^ α)) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      have hbase : sInf ((fun z ↦ (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (z, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (x₀, t₀)) /
          ‖x₀ - z‖ ^ α) '' {z | z ≠ x₀}) ≤
          (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (y, t₀) -
          patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε (x₀, t₀)) /
          ‖x₀ - y‖ ^ α :=
        csInf_le hbnd_φε.2 ⟨y, hy, rfl⟩
      linarith [hpt_le_eps y hy]
    have hsum1 := add_le_add_left hpos_le
      (nonlocalInfLapNeg α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε) x₀ t₀)
    have hsum2 := add_le_add_right hneg_le
      (nonlocalInfLapPos α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ + ε)
    rw [nonlocalInfLap_def, nonlocalInfLap_def]
    linarith

/-- Remark `rmk:strict_touching` (forward direction): any viscosity subsolution satisfies the
subsolution inequality for all strictly touching $C^1$ test functions. -/
theorem isViscositySubsol_imp_strict {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (K : ℝ) {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub : IsViscositySubsol α Ω K u) {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hΩ : (x₀, t₀) ∈ Ω) {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I) (hxI : (x₀, t₀) ∈ N ×ˢ I) (hsubΩ : N ×ˢ I ⊆ Ω)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I))
    (heq : φ (x₀, t₀) = u (x₀, t₀))
    (hstrict : ∀ p ∈ N ×ˢ I, p ≠ (x₀, t₀) → u p < φ p)
    (hSN : BddAbove ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
      patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀})) :
    deriv (fun t ↦ φ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ ≤ K := by
  refine hsub.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq (fun p hp ↦ ?_) hSN
  by_cases hp0 : p = (x₀, t₀)
  · subst hp0; exact heq.ge
  · exact (hstrict p hp hp0).le

/-- Remark `rmk:strict_touching`: for $C^1$ test functions whose nonlocal difference quotients are
bounded above, touching from above is equivalent to strict touching from above. -/
theorem isViscositySubsol_iff_strict {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (K : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsViscositySubsol α Ω K u ↔
      (UpperSemicontinuousOn u Ω ∧
      HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) u ∧
      ∀ x₀ t₀, (x₀, t₀) ∈ Ω →
        ∀ (N : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ),
          IsOpen N → IsOpen I → (x₀, t₀) ∈ N ×ˢ I → N ×ˢ I ⊆ Ω →
          ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
            ContDiffOn ℝ 1 φ (N ×ˢ I) →
            φ (x₀, t₀) = u (x₀, t₀) →
            (∀ p ∈ N ×ˢ I, p ≠ (x₀, t₀) → u p < φ p) →
            BddAbove ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
              patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) →
            deriv (fun t ↦ φ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ ≤ K) := by
  refine ⟨fun ⟨husc, hgrowth, hsub⟩ ↦ ⟨husc, hgrowth,
      fun x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hstrict hSN ↦
        hsub x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq (fun p hp ↦ ?_) hSN⟩, ?_⟩
  · by_cases hp0 : p = (x₀, t₀)
    · subst hp0; exact heq.ge
    · exact (hstrict p hp hp0).le
  rintro ⟨husc, hgrowth, hstrict⟩
  refine ⟨husc, hgrowth, fun x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN ↦ ?_⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hN x₀ hxI.1
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hI t₀ hxI.2
  let m := min (min r₁ r₂) 1
  have hm : 0 < m := lt_min (lt_min hr₁ hr₂) zero_lt_one
  let r := m / 2
  have hr : 0 < r := half_pos hm
  have hr_lt1 : r < 1 := by
    have : m ≤ 1 := min_le_right _ _
    dsimp [r]; linarith
  have hcb_sub : Metric.closedBall x₀ r ×ˢ Metric.ball t₀ r ⊆ N ×ˢ I := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    refine ⟨hball₁ ?_, hball₂ ?_⟩
    · rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]
      have hm1 : m ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [r] at hy; linarith
    · rw [Metric.mem_ball] at hs ⊢
      have hm2 : m ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [r] at hs; linarith
  have hBJ_sub_NI : Metric.ball x₀ r ×ˢ Metric.ball t₀ r ⊆ N ×ˢ I :=
    (Set.prod_mono Metric.ball_subset_closedBall subset_rfl).trans hcb_sub
  have ht₀_slab : t₀ ∈ Set.Icc (timeInf Ω) (timeSup Ω) :=
    (subset_parabolicDomain hopen hbdd hΩ).2
  have hmono0 := nonlocalInfLap_mono_patchTestFun_ball hα0 hα1 hgrowth hr hxI ht₀_slab hcb_sub
    hφ heq hle hSN
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let φε : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ φ p + (ε / 2) * (‖p.1 - x₀‖ ^ 2) ^ 2 + (ε / 2) * (p.2 - t₀) ^ 2
  have hnorm_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hφε_cd : ContDiffOn ℝ 1 φε (Metric.ball x₀ r ×ˢ Metric.ball t₀ r) :=
    ((hφ.mono hBJ_sub_NI).add
      (contDiff_const.contDiffOn.mul ((hnorm_cd.comp contDiff_fst).pow 2).contDiffOn)).add
      (contDiff_const.contDiffOn.mul ((contDiff_snd.sub contDiff_const).pow 2).contDiffOn)
  have hφε_eq : φε (x₀, t₀) = u (x₀, t₀) := by simp [φε, heq]
  have hφε_strict : ∀ p ∈ Metric.ball x₀ r ×ˢ Metric.ball t₀ r, p ≠ (x₀, t₀) → u p < φε p := by
    rintro ⟨y, s⟩ hys hne_p
    have h1 : u (y, s) ≤ φ (y, s) := hle (y, s) (hBJ_sub_NI hys)
    have h2 : 0 < (‖y - x₀‖ ^ 2) ^ 2 + (s - t₀) ^ 2 := by
      by_cases hyx : y = x₀
      · subst hyx
        have hst : s ≠ t₀ := fun h ↦ hne_p (Prod.ext rfl h)
        have hpos_s : 0 < (s - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hst)
        simp [hpos_s]
      · have hpos_y : 0 < ‖y - x₀‖ ^ 2 :=
          sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hyx))
        have hpos_y4 : 0 < (‖y - x₀‖ ^ 2) ^ 2 := pow_pos hpos_y 2
        have hnonneg_s : 0 ≤ (s - t₀) ^ 2 := sq_nonneg _
        linarith
    have : φ (y, s) < φε (y, s) := by dsimp [φε]; nlinarith
    exact h1.trans_lt this
  have hderiv_eq : deriv (fun t ↦ φε (x₀, t)) t₀ = deriv (fun t ↦ φ (x₀, t)) t₀ := by
    have h1 : deriv (fun t ↦ φε (x₀, t)) t₀ =
        deriv (fun t ↦ φ (x₀, t) + (ε / 2) * (t - t₀) ^ 2) t₀ := by
      congr 1; ext t; simp [φε]
    rw [h1]
    have hdiff_t : DifferentiableAt ℝ (fun t ↦ φ (x₀, t)) t₀ := by
      have hcomp : ContDiffOn ℝ 1 (fun t ↦ φ (x₀, t)) (Metric.ball t₀ r) :=
        (hφ.mono hBJ_sub_NI).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun t ht ↦ ⟨Metric.mem_ball_self hr, ht⟩)
      exact (hcomp.differentiableOn one_ne_zero t₀ (Metric.mem_ball_self hr)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hpert : HasDerivAt (fun t : ℝ ↦ (ε / 2) * (t - t₀) ^ 2) 0 t₀ := by
      have hd : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2) ((2 : ℕ) * (t₀ - t₀) ^ (2 - 1) * 1) t₀ :=
        ((hasDerivAt_id t₀).sub_const t₀).pow 2
      have h0 : ((2 : ℕ) : ℝ) * (t₀ - t₀) ^ (2 - 1) * 1 = 0 := by norm_num
      rw [h0] at hd
      simpa using hd.const_mul (ε / 2)
    exact (hdiff_t.hasDerivAt.add hpert).deriv.trans (add_zero _)
  have hbnd_φε_strict := (bdd_diffQuot_patchTestFun_of_closedBall hα0 hα1 hgrowth hr
    (Metric.mem_ball_self hr) ht₀_slab
    (((hφ.mono hcb_sub).add
      (contDiff_const.contDiffOn.mul ((hnorm_cd.comp contDiff_fst).pow 2).contDiffOn)).add
      (contDiff_const.contDiffOn.mul ((contDiff_snd.sub contDiff_const).pow 2).contDiffOn))
    hφε_eq).1
  have hstrict_BJ := hstrict x₀ t₀ hΩ (Metric.ball x₀ r) (Metric.ball t₀ r)
    Metric.isOpen_ball Metric.isOpen_ball
    ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩ (hBJ_sub_NI.trans hsubΩ)
    φε hφε_cd hφε_eq hφε_strict hbnd_φε_strict
  have hlap_le := nonlocalInfLap_patchTestFun_add_quartic_le hα0 hα1 hgrowth hr hr_lt1
    (half_pos hε) ht₀_slab (hφ.mono hcb_sub) heq
  have hlap_le' :
      nonlocalInfLap α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φε) x₀ t₀ ≤
        nonlocalInfLap α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ + ε := by
    linarith
  linarith

private example : ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ,
    u 0 ≠ u (EuclideanSpace.single 0 2) ∧
    IsStationaryViscositySubsol (1 / 2) (Metric.ball 0 1) 0 u := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if ‖x‖ < 1 then 0 else 1
  have hu_ne : u 0 ≠ u (EuclideanSpace.single 0 2) := by
    dsimp [u]
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ = 0 := norm_zero
    have h2 : ‖(EuclideanSpace.single 0 2 : EuclideanSpace ℝ (Fin 1))‖ = 2 := by simp
    simp [h0, h2]
  refine ⟨u, hu_ne, ?_, ⟨1, one_pos, 0, le_rfl, by norm_num, fun x ↦ ?_⟩, ?_⟩
  · exact ((continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hx; dsimp [u]; simp [hx]).upperSemicontinuousOn
  · dsimp [u]; split_ifs <;> norm_num
  · intro x₀ hx₀ N hN hx₀N hNE φ hφ heq hle hbdd
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    have hu_nonneg : ∀ y, 0 ≤ u y := fun y ↦ by dsimp [u]; split_ifs <;> norm_num
    have hquot_nonneg : ∀ y, 0 ≤ (patchTestFunSpace u N φ y -
        patchTestFunSpace u N φ x₀) / ‖x₀ - y‖ ^ (1 / 2 : ℝ) := fun y ↦ by
      rw [patchTestFunSpace_of_mem hx₀N, heq]
      have hx₀_eq : u x₀ = 0 := by dsimp [u]; simp [hx₀]
      rw [hx₀_eq, sub_zero]
      refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      by_cases hyN : y ∈ N
      · rw [patchTestFunSpace_of_mem hyN]
        exact (hu_nonneg y).trans (hle y hyN)
      · rw [patchTestFunSpace_of_notMem hyN]
        exact hu_nonneg y
    let y₀ : EuclideanSpace ℝ (Fin 1) := x₀ + EuclideanSpace.single 0 1
    have hy₀ : y₀ ≠ x₀ := fun h ↦ by
      have h1 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := by
        simpa [y₀] using sub_eq_zero.2 h
      have := congr_arg norm h1
      simp at this
    rw [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def]
    have hpos : 0 ≤ sSup ((fun y ↦ (patchTestFunSpace u N φ y -
        patchTestFunSpace u N φ x₀) / ‖x₀ - y‖ ^ (1 / 2 : ℝ)) '' {y | y ≠ x₀}) :=
      (hquot_nonneg y₀).trans (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
    have hneg : 0 ≤ sInf ((fun y ↦ (patchTestFunSpace u N φ y -
        patchTestFunSpace u N φ x₀) / ‖x₀ - y‖ ^ (1 / 2 : ℝ)) '' {y | y ≠ x₀}) := by
      refine le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨y, _, rfl⟩
      exact hquot_nonneg y
    linarith

end EnvelopesAndOperator

end Papers.arxiv_2609_11311
