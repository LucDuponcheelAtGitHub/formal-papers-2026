module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Definitions and Basic Properties for the Two-Component Becker--Döring System

This module formalizes the foundational phase space, discrete difference operators, finite-mass
cone $X^+$, reaction fluxes, mild solutions, entropy and dissipation functionals, equilibrium region
of existence $\mathcal{E}$, relative entropy, and kinetic/thermodynamic coefficient hypotheses for
the two-component Becker--Döring coagulation--fragmentation system studied in Jens Scholten,
*Long Time Behaviour of the Two-Component Becker--Döring System*, `arXiv:2609.29891v2`.

Weak formulation (`mcBD_weak_form`), mass conservation
(`typeIMass_eq_of_isMildSolution`, `typeIIMass_eq_of_isMildSolution`),
and the pure-fragmentation counterexample to the literal `mcBDSolutions` condition
(`not_exists_isLiteralMildSolution_pureFrag`) live in the companion module
`Papers.arxiv_2609_29891.MildSolutions`.

## Main declarations

* `Omega`, `omegaLe`, `omegaEq`,
  `extOmega`, `delr`, `dels`: cluster index space
  $\Omega = \{(r, s) \in \mathbb{N}^2 \mid r + s \ge 1\}$, finite total-size slices, zero-extension
  outside $\Omega$, and discrete backward difference operators $\Delta_r, \Delta_s$.
* `bdNorm`, `typeIMass`, `typeIIMass`,
  `typeIMassTrunc`, `typeIIMassTrunc`, `tailMass`,
  `InXPlus`, `InXPlusMass`: cluster norm, component masses, truncated
  and tail masses, positive finite-mass cone $X^+$, and mass fibers $X^+_{\rho,\sigma}$.
* `fluxR`, `fluxS`, `timeDom`,
  `IsMildSolution`, `IsGlobalMildSolution`,
  `IsLiteralMildSolution`: monomer reaction fluxes $J_{r,s}, \dot{J}_{r,s}$ and mild
  solutions on $[0, T)$.
* `SatisfiesDetailedBalance`, `freeEnergy`,
  `logDissKernel`, `dissipation`, `cbar`,
  `dnlin`, `dnlin_eq_sum_cbar`, `dissipation_ge_dnlin`:
  detailed balance, free energy $V$, extended-real dissipation $D$, and truncated linear
  dissipation $D^{N,1}$.
* `equil`, `regionOfExistence`, `psi`,
  `relEntropy`, `relEntropyOn`, `relEntropyTrunc`:
  equilibria $\bar{c}^{z,w}$, region of existence $\mathcal{E}$, and relative entropy functionals.
* `HasSublinearCoag`, `HasIsotropicKinetics`,
  `HasRootBounds`, `HasBoundaryCombBounds`,
  `IsLogConcaveLevel`, `IsLiteralLogConcaveLevel`,
  `levelSumRatio`, `levelMax`,
  `levelMaxRatio`, `HasLevelSumRatioLimit`,
  `HasLevelMaxRatioLimit`, `IsSteadyStateLimit`,
  `phiGibbs`, `psiGibbs`, `bindingEnergy`,
  `HasGibbsFreeEnergyDecomp`: standing kinetic and thermodynamic assumptions.

## Source correspondence

* Phase space $\Omega$, $\Delta_r, \Delta_s$, fluxes (`Introduction.tex:59–63`), $X^+$,
  masses $\rho, \sigma$: `Introduction.tex` §1.2–1.3.
* Mild solutions (`mcBDSolutions`, Definition 1.1): `definitions/mcBDSolutions.tex`,
  `Introduction.tex` §1.3.
* Detailed balance (`detailedBalanceBasic`, `assumption:detailedBalance`), entropy and dissipation
  (`defVD`), quasi-steady state (`defCbarU`), truncated dissipation (`defDnlin`), region of
  existence (`regionOfExistence`, Definition 1.4), steady-state selection (`steadyStateLimitEq`),
  and relative entropy (`relativeEntropy`, Definition 1.6): `Introduction.tex` §1.3–1.5,
  `definitions/regionOfExistence.tex`, `definitions/relativeEntropy.tex`.
* Coefficient assumptions (`assCoeff`, `assumption:coagulationGrowth`, `assumption:boundaryComb`,
  `concavityAss:old`, `assumptionMn`, `assumptionQn`, `assumption:thermo`--
  `assumption:thermo:higherOrder`, `defBindingEnergy`): `Introduction.tex` §1.3–1.4,
  `DissipationEstimates.tex` §2.1, `LogSobolevInequality.tex` §2.2.2, `mInfty.tex` §2.3,
  `Supercriticality.tex` §2.4.3.

## Formalization Notes

* **Statement discrepancy in Definition 1.1 (`definitions/mcBDSolutions.tex`, line 6,
  `arXiv:2609.29891v2`)**: condition ii) prints the local integrability requirement as
  $\int_0^t \sum_{r+s\ge 1} (a_{r,s} + \dot{a}_{r,s} + b_{r+1,s} + \dot{b}_{r,s+1}) c_{r,s}(\tau)
  \,\mathrm{d}\tau < \infty$, multiplying $b_{r+1,s}$ and $\dot{b}_{r,s+1}$ by $c_{r,s}(\tau)$
  instead of $c_{r+1,s}(\tau)$ and $c_{r,s+1}(\tau)$ as in the fluxes (`Introduction.tex:59–63`).
  `IsMildSolution` uses the flux-matched transition sum
  $(a_{r,s} + \dot{a}_{r,s}) c_{r,s} + b_{r+1,s} c_{r+1,s} + \dot{b}_{r,s+1} c_{r,s+1}$; the
  literal reading (`IsLiteralMildSolution`) is refuted in
  `Papers.arxiv_2609_29891.MildSolutions`.
* **Statement discrepancy in Equation `(2.6)` (`LogSobolevInequality.tex`, line 73,
  `arXiv:2609.29891v2`)**: the second fraction prints $Q_{r+1,n-r-1} Q_{k,n-k} /
  (Q_{r,n-r} Q_{k+1,n-k-1}) \le 1$ (`\rpn`, `\kpn`) for $0 \le k < r < n + 1$, rather than
  $Q_{r+1,n-r} Q_{k,n-k} / (Q_{r,n-r} Q_{k+1,n-k}) \le 1$ (`\rpnp`, `\kpnp`, matching line 77,
  `Supercriticality.tex` Equation `(2.16)`, and `proofs/eres.tex` line 20).
  `IsLogConcaveLevel` formalizes the repaired condition; the literal reading
  (`IsLiteralLogConcaveLevel`) is refuted for Lemma `eres` in
  `Papers.arxiv_2609_29891.LogSobolev`.
* **Formalization note on Equation `(1.21)` (`Introduction.tex`, line 201,
  `arXiv:2609.29891v2`)**: in the second limit, the subscript $\rpn = (r + 1, n - r - 1)$ requires
  $0 \le r < n$ ($s = n - r > 0$, matching `proofs/mainAssumptions.tex`, line 52) rather than
  $0 < r \le n$ (at $r = n$, $(n + 1, -1) \notin \Omega$).
-/

public section

open scoped ENNReal Interval

namespace Papers.arxiv_2609_29891

/-! ### Phase Space, Finite Slices, and Difference Operators -/

/-- The cluster phase space $\Omega = \{(r, s) \in \mathbb{N}^2 \mid 1 \le r + s\}$. -/
@[expose] def Omega : Set (ℕ × ℕ) := {p | 1 ≤ p.1 + p.2}

lemma Omega_def : Omega = {p : ℕ × ℕ | 1 ≤ p.1 + p.2} := rfl
@[simp, grind =] lemma mem_Omega_iff {p : ℕ × ℕ} : p ∈ Omega ↔ 1 ≤ p.1 + p.2 := Iff.rfl
lemma zero_notMem_Omega : (0, 0) ∉ Omega := by simp
lemma one_zero_mem_Omega : (1, 0) ∈ Omega := by simp
lemma zero_one_mem_Omega : (0, 1) ∈ Omega := by simp
lemma succ_fst_mem_Omega (p : ℕ × ℕ) : (p.1 + 1, p.2) ∈ Omega := by simp; omega
lemma succ_snd_mem_Omega (p : ℕ × ℕ) : (p.1, p.2 + 1) ∈ Omega := by simp; omega

/-- Finite truncation $\{(r, s) \in \Omega \mid r + s \le N\}$ up to total cluster size $N$. -/
@[expose] def omegaLe (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun p ↦ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ N)

lemma omegaLe_def (N : ℕ) :
    omegaLe N = ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
      (fun p ↦ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ N) := rfl

@[simp, grind =]
lemma mem_omegaLe_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ omegaLe N ↔ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ N := by
  simp only [omegaLe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

@[simp]
lemma omegaLe_zero : omegaLe 0 = ∅ := by
  ext p; simp only [mem_omegaLe_iff, Finset.notMem_empty, iff_false]; omega

lemma mem_Omega_of_mem_omegaLe {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ omegaLe N) : p ∈ Omega :=
  (mem_omegaLe_iff.mp hp).1

/-- Homogeneous slice $\{(r, s) \in \mathbb{N}^2 \mid r + s = n\}$ of clusters of total size $n$. -/
@[expose] def omegaEq (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1)).image (fun r ↦ (r, n - r))

lemma omegaEq_def (n : ℕ) :
    omegaEq n = (Finset.range (n + 1)).image (fun r ↦ (r, n - r)) := rfl

@[simp, grind =]
lemma mem_omegaEq_iff {n : ℕ} {p : ℕ × ℕ} : p ∈ omegaEq n ↔ p.1 + p.2 = n := by
  simp only [omegaEq, Finset.mem_image, Finset.mem_range, Prod.ext_iff]
  exact ⟨fun ⟨_, _, h1, h2⟩ ↦ by omega, fun hp ↦ ⟨p.1, by omega, rfl, by omega⟩⟩

@[simp] lemma omegaEq_nonempty (n : ℕ) : (omegaEq n).Nonempty := ⟨(0, n), by simp⟩

/-- Summation over `omegaEq n` rewrites as a one-dimensional sum over $0 \le r \le n$. -/
lemma sum_omegaEq {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ omegaEq n, f p = ∑ r ∈ Finset.range (n + 1), f (r, n - r) :=
  Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.fst h

/-- Zero-extension of a cluster function $f : \mathbb{N}^2 \to \mathbb{R}$ outside $\Omega$. -/
@[expose] def extOmega (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := if 1 ≤ p.1 + p.2 then f p else 0

lemma extOmega_def (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    extOmega f p = if 1 ≤ p.1 + p.2 then f p else 0 := rfl

@[simp, grind =]
lemma extOmega_of_mem {f : ℕ × ℕ → ℝ} {p : ℕ × ℕ} (hp : 1 ≤ p.1 + p.2) : extOmega f p = f p :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

@[simp, grind =]
lemma extOmega_zero_zero (f : ℕ × ℕ → ℝ) : extOmega f (0, 0) = 0 := by simp [extOmega]

/-- Backward difference $\Delta_r f_{r,s} = f_{r,s} - f_{r-1,s}$, zero outside $\Omega$ or $r=0$. -/
@[expose] def delr (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  extOmega f p - if p.1 = 0 then 0 else extOmega f (p.1 - 1, p.2)

lemma delr_def (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    delr f p = extOmega f p - if p.1 = 0 then 0 else extOmega f (p.1 - 1, p.2) := rfl

/-- Backward difference $\Delta_s f_{r,s} = f_{r,s} - f_{r,s-1}$, zero outside $\Omega$ or $s=0$. -/
@[expose] def dels (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  extOmega f p - if p.2 = 0 then 0 else extOmega f (p.1, p.2 - 1)

lemma dels_def (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    dels f p = extOmega f p - if p.2 = 0 then 0 else extOmega f (p.1, p.2 - 1) := rfl

@[simp, grind =]
lemma delr_zero_fst (f : ℕ × ℕ → ℝ) (s : ℕ) : delr f (0, s) = extOmega f (0, s) := by simp [delr]

@[simp, grind =]
lemma dels_zero_snd (f : ℕ × ℕ → ℝ) (r : ℕ) : dels f (r, 0) = extOmega f (r, 0) := by simp [dels]

lemma delr_zero_fst_of_pos (f : ℕ × ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) : delr f (0, s) = f (0, s) := by
  simp [hs]

lemma dels_zero_snd_of_pos (f : ℕ × ℕ → ℝ) {r : ℕ} (hr : 1 ≤ r) : dels f (r, 0) = f (r, 0) := by
  simp [hr]

@[simp, grind =] lemma delr_one_zero (f : ℕ × ℕ → ℝ) : delr f (1, 0) = f (1, 0) := by simp [delr]
@[simp, grind =] lemma dels_zero_one (f : ℕ × ℕ → ℝ) : dels f (0, 1) = f (0, 1) := by simp [dels]

@[simp, grind =]
lemma delr_succ_fst (f : ℕ × ℕ → ℝ) {r s : ℕ} (hrs : 1 ≤ r + s) :
    delr f (r + 1, s) = f (r + 1, s) - f (r, s) := by
  have hrs' : 1 ≤ (r + 1) + s := by omega
  simp [delr, hrs, hrs']

@[simp, grind =]
lemma dels_succ_snd (f : ℕ × ℕ → ℝ) {r s : ℕ} (hrs : 1 ≤ r + s) :
    dels f (r, s + 1) = f (r, s + 1) - f (r, s) := by
  have hrs' : 1 ≤ r + (s + 1) := by omega
  simp [dels, hrs, hrs']

/-! ### Solution Space $X^+$, Masses, and Reaction Fluxes -/

/-- Weighted $\ell^1$ cluster norm $\|c\| = \sum_{(r,s) \in \Omega} (r + s) |c_{r,s}|$. -/
@[expose] noncomputable def bdNorm (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑' p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |c p.1|

lemma bdNorm_def (c : ℕ × ℕ → ℝ) :
    bdNorm c = ∑' p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) * |c p.1| := rfl

/-- Total Type I monomer mass $\rho(c) = \sum_{(r,s) \in \Omega} r c_{r,s}$. -/
@[expose] noncomputable def typeIMass (c : ℕ × ℕ → ℝ) : ℝ := ∑' p : Omega, (p.1.1 : ℝ) * c p.1
lemma typeIMass_def (c : ℕ × ℕ → ℝ) : typeIMass c = ∑' p : Omega, (p.1.1 : ℝ) * c p.1 := rfl

/-- Total Type II monomer mass $\sigma(c) = \sum_{(r,s) \in \Omega} s c_{r,s}$. -/
@[expose] noncomputable def typeIIMass (c : ℕ × ℕ → ℝ) : ℝ := ∑' p : Omega, (p.1.2 : ℝ) * c p.1
lemma typeIIMass_def (c : ℕ × ℕ → ℝ) : typeIIMass c = ∑' p : Omega, (p.1.2 : ℝ) * c p.1 := rfl

/-- Truncated Type I mass $\rho^N(c) = \sum_{1 \le r + s \le N} r c_{r,s}$. -/
@[expose] def typeIMassTrunc (N : ℕ) (c : ℕ × ℕ → ℝ) : ℝ := ∑ p ∈ omegaLe N, (p.1 : ℝ) * c p
lemma typeIMassTrunc_def (N : ℕ) (c : ℕ × ℕ → ℝ) :
    typeIMassTrunc N c = ∑ p ∈ omegaLe N, (p.1 : ℝ) * c p := rfl

/-- Truncated Type II mass $\sigma^N(c) = \sum_{1 \le r + s \le N} s c_{r,s}$. -/
@[expose] def typeIIMassTrunc (N : ℕ) (c : ℕ × ℕ → ℝ) : ℝ := ∑ p ∈ omegaLe N, (p.2 : ℝ) * c p
lemma typeIIMassTrunc_def (N : ℕ) (c : ℕ × ℕ → ℝ) :
    typeIIMassTrunc N c = ∑ p ∈ omegaLe N, (p.2 : ℝ) * c p := rfl

/-- Tail cluster mass $\sum_{r + s \ge \max(1, M)} (r + s) c_{r,s}$. -/
@[expose] noncomputable def tailMass (M : ℕ) (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑' p : {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ M ≤ p.1 + p.2}, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1

lemma tailMass_def (M : ℕ) (c : ℕ × ℕ → ℝ) :
    tailMass M c = ∑' p : {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ M ≤ p.1 + p.2},
      ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1 := rfl

/-- Membership in the positive finite-mass cone $X^+$ on $\Omega$; `c (0, 0)` is unconstrained. -/
@[expose]
def InXPlus (c : ℕ × ℕ → ℝ) : Prop :=
  (∀ p ∈ Omega, 0 ≤ c p) ∧ Summable (fun p : Omega ↦ (p.1.1 : ℝ) * c p.1) ∧
    Summable (fun p : Omega ↦ (p.1.2 : ℝ) * c p.1)

lemma inXPlus_def {c : ℕ × ℕ → ℝ} : InXPlus c ↔ (∀ p ∈ Omega, 0 ≤ c p) ∧
    Summable (fun p : Omega ↦ (p.1.1 : ℝ) * c p.1) ∧
    Summable (fun p : Omega ↦ (p.1.2 : ℝ) * c p.1) := Iff.rfl

/-- Membership in the prescribed-mass fiber $X^+_{\rho,\sigma}$ of $X^+$. -/
@[expose]
def InXPlusMass (ρ σ : ℝ) (c : ℕ × ℕ → ℝ) : Prop :=
  InXPlus c ∧ typeIMass c = ρ ∧ typeIIMass c = σ

lemma inXPlusMass_def {ρ σ : ℝ} {c : ℕ × ℕ → ℝ} :
    InXPlusMass ρ σ c ↔ InXPlus c ∧ typeIMass c = ρ ∧ typeIIMass c = σ := Iff.rfl

lemma InXPlus.nonneg {c : ℕ × ℕ → ℝ} (hc : InXPlus c) {p : ℕ × ℕ} (hp : p ∈ Omega) : 0 ≤ c p :=
  hc.1 p hp

lemma InXPlus.summable_fst {c : ℕ × ℕ → ℝ} (hc : InXPlus c) :
    Summable (fun p : Omega ↦ (p.1.1 : ℝ) * c p.1) := hc.2.1

lemma InXPlus.summable_snd {c : ℕ × ℕ → ℝ} (hc : InXPlus c) :
    Summable (fun p : Omega ↦ (p.1.2 : ℝ) * c p.1) := hc.2.2

/-- Total size-weighted summability for configurations in $X^+$. -/
lemma InXPlus.summable_weighted {c : ℕ × ℕ → ℝ} (hc : InXPlus c) :
    Summable (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1) :=
  (hc.summable_fst.add hc.summable_snd).congr fun _ ↦ by push_cast; ring

/-- Absolute size-weighted summability for configurations in $X^+$. -/
lemma InXPlus.summable_norm {c : ℕ × ℕ → ℝ} (hc : InXPlus c) :
    Summable (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * |c p.1|) :=
  hc.summable_weighted.congr fun p ↦ by rw [abs_of_nonneg (hc.nonneg p.2)]

lemma bdNorm_nonneg (c : ℕ × ℕ → ℝ) : 0 ≤ bdNorm c :=
  tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

lemma typeIMass_nonneg {c : ℕ × ℕ → ℝ} (hc : InXPlus c) : 0 ≤ typeIMass c :=
  tsum_nonneg fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc.nonneg p.2)

lemma typeIIMass_nonneg {c : ℕ × ℕ → ℝ} (hc : InXPlus c) : 0 ≤ typeIIMass c :=
  tsum_nonneg fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hc.nonneg p.2)

/-- For $c \in X^+$, the cluster norm equals the sum of Type I and Type II masses. -/
theorem bdNorm_eq_add_masses {c : ℕ × ℕ → ℝ} (hc : InXPlus c) :
    bdNorm c = typeIMass c + typeIIMass c := by
  rw [bdNorm, typeIMass, typeIIMass, ← hc.summable_fst.tsum_add hc.summable_snd]
  exact tsum_congr fun p ↦ by rw [abs_of_nonneg (hc.nonneg p.2)]; push_cast; ring

/-- For $c \in X^+$, the Type I monomer density is bounded by the Type I mass. -/
theorem monomer_fst_le_typeIMass {c : ℕ × ℕ → ℝ} (hc : InXPlus c) : c (1, 0) ≤ typeIMass c := by
  have hle := hc.summable_fst.le_tsum (⟨(1, 0), one_zero_mem_Omega⟩ : Omega)
    fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc.nonneg q.2)
  change ((1 : ℕ) : ℝ) * c (1, 0) ≤ typeIMass c at hle; simpa using hle

/-- For $c \in X^+$, the Type II monomer density is bounded by the Type II mass. -/
theorem monomer_snd_le_typeIIMass {c : ℕ × ℕ → ℝ} (hc : InXPlus c) : c (0, 1) ≤ typeIIMass c := by
  have hle := hc.summable_snd.le_tsum (⟨(0, 1), zero_one_mem_Omega⟩ : Omega)
    fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc.nonneg q.2)
  change ((1 : ℕ) : ℝ) * c (0, 1) ≤ typeIIMass c at hle; simpa using hle

/-- Every single cluster moment $(r + s) c_{r,s}$ on $\Omega$ is bounded by `bdNorm c`. -/
theorem weighted_le_bdNorm {c : ℕ × ℕ → ℝ} (hc : InXPlus c) {r s : ℕ} (hrs : 1 ≤ r + s) :
    ((r + s : ℕ) : ℝ) * c (r, s) ≤ bdNorm c := by
  have hrs_om : (r, s) ∈ Omega := mem_Omega_iff.mpr hrs
  have hle := hc.summable_norm.le_tsum (⟨(r, s), hrs_om⟩ : Omega)
    fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  change ((r + s : ℕ) : ℝ) * |c (r, s)| ≤ bdNorm c at hle
  simpa [abs_of_nonneg (hc.nonneg hrs_om)] using hle

/-- Embedding of `omegaLe N` as a finite subset of `Omega`. -/
@[expose]
def omegaSubFinset (N : ℕ) : Finset Omega :=
  (omegaLe N).attach.map
    ⟨fun p ↦ ⟨p.1, mem_Omega_of_mem_omegaLe p.2⟩, by
      rintro ⟨p, _⟩ ⟨q, _⟩ h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h⟩

@[simp]
lemma mem_omegaSubFinset_iff {N : ℕ} {p : Omega} :
    p ∈ omegaSubFinset N ↔ p.1.1 + p.1.2 ≤ N := by
  simp only [omegaSubFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.ext_iff]
  exact ⟨fun ⟨⟨_, hq⟩, h⟩ ↦ h ▸ (mem_omegaLe_iff.mp hq).2,
    fun hp ↦ ⟨⟨p.1, mem_omegaLe_iff.mpr ⟨p.2, hp⟩⟩, rfl⟩⟩

/-- Summation over `omegaSubFinset N` equals summation over `omegaLe N`. -/
lemma sum_omegaSubFinset {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ omegaSubFinset N, f p.1 = ∑ p ∈ omegaLe N, f p := by
  simp only [omegaSubFinset, Finset.sum_map]; exact Finset.sum_attach (omegaLe N) f

/-- Decomposition of `bdNorm c` into truncated component masses up to $N$ and tail mass from
$N + 1$. -/
theorem bdNorm_eq_trunc_add_tail {c : ℕ × ℕ → ℝ} (hc : InXPlus c) (N : ℕ) :
    bdNorm c = typeIMassTrunc N c + typeIIMassTrunc N c + tailMass (N + 1) c := by
  have hsplit := hc.summable_weighted.sum_add_tsum_compl (s := omegaSubFinset N)
  have hnorm : bdNorm c = ∑' p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c p.1 :=
    tsum_congr fun p ↦ by rw [abs_of_nonneg (hc.nonneg p.2)]
  rw [hnorm, ← hsplit]
  congr 1
  · rw [sum_omegaSubFinset N (fun q ↦ ((q.1 + q.2 : ℕ) : ℝ) * c q),
      typeIMassTrunc, typeIIMassTrunc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  · let e : {p : Omega // p ∉ (omegaSubFinset N : Set Omega)} ≃
        {p : ℕ × ℕ // 1 ≤ p.1 + p.2 ∧ N + 1 ≤ p.1 + p.2} :=
      { toFun := fun q ↦ ⟨q.1.1, q.1.2, by
          have hq : ¬ q.1.1.1 + q.1.1.2 ≤ N := by simpa using q.2
          omega⟩
        invFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, by
          simp only [Finset.mem_coe, mem_omegaSubFinset_iff]; omega⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [tailMass, ← e.tsum_eq]; rfl

/-- Type I monomer reaction flux $J_{r,s}(c) = a_{r,s} c_{1,0} c_{r,s} - b_{r+1,s} c_{r+1,s}$. -/
@[expose] def fluxR (a b c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  a p * c (1, 0) * c p - b (p.1 + 1, p.2) * c (p.1 + 1, p.2)

lemma fluxR_def (a b c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    fluxR a b c p = a p * c (1, 0) * c p - b (p.1 + 1, p.2) * c (p.1 + 1, p.2) := rfl
@[simp, grind =] lemma fluxR_apply (a b c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    fluxR a b c p = a p * c (1, 0) * c p - b (p.1 + 1, p.2) * c (p.1 + 1, p.2) := rfl

/-- Type II monomer reaction flux
$\dot{J}_{r,s}(c) = \dot{a}_{r,s} c_{0,1} c_{r,s} - \dot{b}_{r,s+1} c_{r,s+1}$. -/
@[expose] def fluxS (aDot bDot c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  aDot p * c (0, 1) * c p - bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1)

lemma fluxS_def (aDot bDot c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    fluxS aDot bDot c p = aDot p * c (0, 1) * c p - bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1) := rfl
@[simp, grind =] lemma fluxS_apply (aDot bDot c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    fluxS aDot bDot c p = aDot p * c (0, 1) * c p - bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1) := rfl

/-! ### Mild Solutions -/

/-- Half-open time interval $[0, T) \subseteq \mathbb{R}$ for $T \in [0, \infty]$. -/
@[expose] def timeDom (T : ℝ≥0∞) : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}
lemma timeDom_def (T : ℝ≥0∞) : timeDom T = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} := rfl
@[simp, grind =] lemma mem_timeDom_iff {T : ℝ≥0∞} {t : ℝ} :
    t ∈ timeDom T ↔ 0 ≤ t ∧ ENNReal.ofReal t < T := Iff.rfl
@[simp] lemma timeDom_top : timeDom ⊤ = Set.Ici 0 := by ext t; simp [ENNReal.ofReal_lt_top]
lemma zero_mem_timeDom {T : ℝ≥0∞} (hT : 0 < T) : (0 : ℝ) ∈ timeDom T := by simp [hT]
lemma Icc_subset_timeDom {T : ℝ≥0∞} {t : ℝ} (ht : t ∈ timeDom T) : Set.Icc 0 t ⊆ timeDom T :=
  fun _ hτ ↦ ⟨hτ.1, (ENNReal.ofReal_le_ofReal hτ.2).trans_lt ht.2⟩

/-- Mild solution on $[0, T)$ to the two-component Becker--Döring system with flux-matched
$L^1_{\mathrm{loc}}$ transition summability and integrability. -/
@[expose]
def IsMildSolution (a aDot b bDot : ℕ × ℕ → ℝ) (T : ℝ≥0∞)
    (c0 : ℕ × ℕ → ℝ) (c : ℝ → ℕ × ℕ → ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ timeDom T, InXPlus (c t)) ∧ (∀ p ∈ Omega, c 0 p = c0 p) ∧
  (∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (timeDom T)) ∧
  (∃ B : ℝ, ∀ t ∈ timeDom T, bdNorm (c t) ≤ B) ∧
  (∀ t ∈ timeDom T,
    (∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
      Summable (fun p : Omega ↦ (a p.1 + aDot p.1) * c τ p.1 +
        b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
        bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) ∧
    MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega, ((a p.1 + aDot p.1) * c τ p.1 +
      b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
      bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) (Set.Icc 0 t) MeasureTheory.volume) ∧
  (∀ t ∈ timeDom T,
    c t (1, 0) = c0 (1, 0) - ∫ τ in (0 : ℝ)..t,
      (fluxR a b (c τ) (1, 0) + fluxS aDot bDot (c τ) (1, 0) + ∑' p : Omega, fluxR a b (c τ) p.1) ∧
    c t (0, 1) = c0 (0, 1) - ∫ τ in (0 : ℝ)..t,
      (fluxR a b (c τ) (0, 1) + fluxS aDot bDot (c τ) (0, 1) +
        ∑' p : Omega, fluxS aDot bDot (c τ) p.1) ∧
    ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 →
      c t p = c0 p - ∫ τ in (0 : ℝ)..t, (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p))

lemma isMildSolution_def {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ} :
    IsMildSolution a aDot b bDot T c0 c ↔
      0 < T ∧ (∀ t ∈ timeDom T, InXPlus (c t)) ∧ (∀ p ∈ Omega, c 0 p = c0 p) ∧
      (∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (timeDom T)) ∧
      (∃ B : ℝ, ∀ t ∈ timeDom T, bdNorm (c t) ≤ B) ∧
      (∀ t ∈ timeDom T,
        (∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
          Summable (fun p : Omega ↦ (a p.1 + aDot p.1) * c τ p.1 +
            b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
            bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) ∧
        MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega, ((a p.1 + aDot p.1) * c τ p.1 +
          b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
          bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) (Set.Icc 0 t) MeasureTheory.volume) ∧
      (∀ t ∈ timeDom T,
        c t (1, 0) = c0 (1, 0) - ∫ τ in (0 : ℝ)..t,
          (fluxR a b (c τ) (1, 0) + fluxS aDot bDot (c τ) (1, 0) +
            ∑' p : Omega, fluxR a b (c τ) p.1) ∧
        c t (0, 1) = c0 (0, 1) - ∫ τ in (0 : ℝ)..t,
          (fluxR a b (c τ) (0, 1) + fluxS aDot bDot (c τ) (0, 1) +
            ∑' p : Omega, fluxS aDot bDot (c τ) p.1) ∧
        ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 → c t p = c0 p -
          ∫ τ in (0 : ℝ)..t, (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p)) := Iff.rfl

/-- Global mild solution on $[0, \infty)$ to the two-component Becker--Döring system. -/
@[expose]
def IsGlobalMildSolution (a aDot b bDot c0 : ℕ × ℕ → ℝ) (c : ℝ → ℕ × ℕ → ℝ) : Prop :=
  IsMildSolution a aDot b bDot ⊤ c0 c

lemma isGlobalMildSolution_def {a aDot b bDot c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ} :
    IsGlobalMildSolution a aDot b bDot c0 c ↔ IsMildSolution a aDot b bDot ⊤ c0 c := Iff.rfl

/-- Literal transcription of the mild solution predicate from `mcBDSolutions`, where
$b_{r+1,s}, \dot{b}_{r,s+1}$ in condition ii) multiply $c_{r,s}(\tau)$. -/
@[expose]
def IsLiteralMildSolution (a aDot b bDot : ℕ × ℕ → ℝ) (T : ℝ≥0∞)
    (c0 : ℕ × ℕ → ℝ) (c : ℝ → ℕ × ℕ → ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ timeDom T, InXPlus (c t)) ∧ (∀ p ∈ Omega, c 0 p = c0 p) ∧
  (∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (timeDom T)) ∧
  (∃ B : ℝ, ∀ t ∈ timeDom T, bdNorm (c t) ≤ B) ∧
  (∀ t ∈ timeDom T,
    (∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
      Summable (fun p : Omega ↦
        (a p.1 + aDot p.1 + b (p.1.1 + 1, p.1.2) + bDot (p.1.1, p.1.2 + 1)) * c τ p.1)) ∧
    MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega,
      (a p.1 + aDot p.1 + b (p.1.1 + 1, p.1.2) + bDot (p.1.1, p.1.2 + 1)) * c τ p.1)
      (Set.Icc 0 t) MeasureTheory.volume) ∧
  (∀ t ∈ timeDom T,
    c t (1, 0) = c0 (1, 0) - ∫ τ in (0 : ℝ)..t,
      (fluxR a b (c τ) (1, 0) + fluxS aDot bDot (c τ) (1, 0) + ∑' p : Omega, fluxR a b (c τ) p.1) ∧
    c t (0, 1) = c0 (0, 1) - ∫ τ in (0 : ℝ)..t,
      (fluxR a b (c τ) (0, 1) + fluxS aDot bDot (c τ) (0, 1) +
        ∑' p : Omega, fluxS aDot bDot (c τ) p.1) ∧
    ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 →
      c t p = c0 p - ∫ τ in (0 : ℝ)..t, (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p))

lemma isLiteralMildSolution_def {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ} :
    IsLiteralMildSolution a aDot b bDot T c0 c ↔
      0 < T ∧ (∀ t ∈ timeDom T, InXPlus (c t)) ∧ (∀ p ∈ Omega, c 0 p = c0 p) ∧
      (∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (timeDom T)) ∧
      (∃ B : ℝ, ∀ t ∈ timeDom T, bdNorm (c t) ≤ B) ∧
      (∀ t ∈ timeDom T,
        (∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
          Summable (fun p : Omega ↦
            (a p.1 + aDot p.1 + b (p.1.1 + 1, p.1.2) + bDot (p.1.1, p.1.2 + 1)) * c τ p.1)) ∧
        MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega,
          (a p.1 + aDot p.1 + b (p.1.1 + 1, p.1.2) + bDot (p.1.1, p.1.2 + 1)) * c τ p.1)
          (Set.Icc 0 t) MeasureTheory.volume) ∧
      (∀ t ∈ timeDom T,
        c t (1, 0) = c0 (1, 0) - ∫ τ in (0 : ℝ)..t,
          (fluxR a b (c τ) (1, 0) + fluxS aDot bDot (c τ) (1, 0) +
            ∑' p : Omega, fluxR a b (c τ) p.1) ∧
        c t (0, 1) = c0 (0, 1) - ∫ τ in (0 : ℝ)..t,
          (fluxR a b (c τ) (0, 1) + fluxS aDot bDot (c τ) (0, 1) +
            ∑' p : Omega, fluxS aDot bDot (c τ) p.1) ∧
        ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 → c t p = c0 p -
          ∫ τ in (0 : ℝ)..t, (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p)) := Iff.rfl

/-- Sublinear growth $a_{r,s} + \dot{a}_{r,s} \in \mathcal{O}(r + s)$ of non-negative coagulation
kernels on $\Omega$. -/
@[expose]
def HasSublinearCoag (a aDot : ℕ × ℕ → ℝ) : Prop :=
  (∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p) ∧
    ∃ C : ℝ, ∀ p ∈ Omega, a p + aDot p ≤ C * ((p.1 + p.2 : ℕ) : ℝ)

lemma hasSublinearCoag_def {a aDot : ℕ × ℕ → ℝ} : HasSublinearCoag a aDot ↔
    (∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p) ∧
      ∃ C : ℝ, ∀ p ∈ Omega, a p + aDot p ≤ C * ((p.1 + p.2 : ℕ) : ℝ) := Iff.rfl

/-- Initial data of any mild solution automatically lies in $X^+$. -/
lemma IsMildSolution.inXPlus_init {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ} (hSol : IsMildSolution a aDot b bDot T c0 c) :
    InXPlus c0 := by
  have hc0 := hSol.2.1 0 (zero_mem_timeDom hSol.1)
  have heq := hSol.2.2.1
  exact ⟨fun p hp ↦ heq p hp ▸ hc0.nonneg hp, hc0.summable_fst.congr fun p ↦ by rw [heq p.1 p.2],
    hc0.summable_snd.congr fun p ↦ by rw [heq p.1 p.2]⟩

/-! ### Detailed Balance, Free Energy, Dissipation, Equilibria, and Relative Entropy -/

/-- Detailed balance condition with normalized partition function $Q_{1,0} = Q_{0,1} = 1$ and
$Q_{r,s} > 0$ on $\Omega$. -/
@[expose]
def SatisfiesDetailedBalance (a aDot b bDot Q : ℕ × ℕ → ℝ) : Prop :=
  (∀ p ∈ Omega, 0 < Q p) ∧ Q (1, 0) = 1 ∧ Q (0, 1) = 1 ∧
    ∀ p ∈ Omega, b (p.1 + 1, p.2) = a p * Q p / Q (p.1 + 1, p.2) ∧
      bDot (p.1, p.2 + 1) = aDot p * Q p / Q (p.1, p.2 + 1)

lemma satisfiesDetailedBalance_def {a aDot b bDot Q : ℕ × ℕ → ℝ} :
    SatisfiesDetailedBalance a aDot b bDot Q ↔
      (∀ p ∈ Omega, 0 < Q p) ∧ Q (1, 0) = 1 ∧ Q (0, 1) = 1 ∧
        ∀ p ∈ Omega, b (p.1 + 1, p.2) = a p * Q p / Q (p.1 + 1, p.2) ∧
          bDot (p.1, p.2 + 1) = aDot p * Q p / Q (p.1, p.2 + 1) := Iff.rfl

/-- Equivalence between detailed balance and vanishing fluxes at $Q$. -/
theorem satisfiesDetailedBalance_iff_flux_zero {a aDot b bDot Q : ℕ × ℕ → ℝ} :
    SatisfiesDetailedBalance a aDot b bDot Q ↔
      (∀ p ∈ Omega, 0 < Q p) ∧ Q (1, 0) = 1 ∧ Q (0, 1) = 1 ∧
        ∀ p ∈ Omega, fluxR a b Q p = 0 ∧ fluxS aDot bDot Q p = 0 := by
  constructor
  · rintro ⟨hQ, h10, h01, hdb⟩
    refine ⟨hQ, h10, h01, fun p hp ↦ ?_⟩
    obtain ⟨hb, hbDot⟩ := hdb p hp
    have hQp1 := (hQ (p.1 + 1, p.2) (succ_fst_mem_Omega p)).ne'
    have hQp2 := (hQ (p.1, p.2 + 1) (succ_snd_mem_Omega p)).ne'
    rw [fluxR_apply, fluxS_apply, h10, h01, hb, hbDot]
    exact ⟨by field_simp [hQp1]; ring, by field_simp [hQp2]; ring⟩
  · rintro ⟨hQ, h10, h01, hflux⟩
    refine ⟨hQ, h10, h01, fun p hp ↦ ?_⟩
    obtain ⟨hR, hS⟩ := hflux p hp
    have hQp1 := (hQ (p.1 + 1, p.2) (succ_fst_mem_Omega p)).ne'
    have hQp2 := (hQ (p.1, p.2 + 1) (succ_snd_mem_Omega p)).ne'
    rw [fluxR_apply, h10, mul_one, sub_eq_zero] at hR
    rw [fluxS_apply, h01, mul_one, sub_eq_zero] at hS
    exact ⟨(eq_div_iff hQp1).mpr hR.symm, (eq_div_iff hQp2).mpr hS.symm⟩

/-- Free energy functional $V(c) = \sum_{(r,s)\in\Omega} c_{r,s}(\ln(c_{r,s}/Q_{r,s}) - 1)$. -/
@[expose] noncomputable def freeEnergy (Q c : ℕ × ℕ → ℝ) : ℝ :=
  ∑' p : Omega, c p.1 * (Real.log (c p.1 / Q p.1) - 1)

lemma freeEnergy_def (Q c : ℕ × ℕ → ℝ) :
    freeEnergy Q c = ∑' p : Omega, c p.1 * (Real.log (c p.1 / Q p.1) - 1) := rfl

/-- Extended-real logarithmic dissipation kernel $(x - y) \ln(x / y) \in [0, \infty]$. -/
@[expose] noncomputable def logDissKernel (x y : ℝ) : ℝ≥0∞ :=
  if x ≤ 0 ∧ y ≤ 0 then 0
  else if 0 < x ∧ 0 < y then ENNReal.ofReal ((x - y) * Real.log (x / y)) else ⊤

lemma logDissKernel_def (x y : ℝ) : logDissKernel x y =
    if x ≤ 0 ∧ y ≤ 0 then 0
    else if 0 < x ∧ 0 < y then ENNReal.ofReal ((x - y) * Real.log (x / y)) else ⊤ := rfl

@[simp]
lemma logDissKernel_self_nonneg {x : ℝ} (hx : 0 ≤ x) : logDissKernel x x = 0 := by
  rw [logDissKernel]
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · simp [hpos]

lemma logDissKernel_symm (x y : ℝ) : logDissKernel x y = logDissKernel y x := by
  rw [logDissKernel, logDissKernel]
  by_cases h0 : x ≤ 0 ∧ y ≤ 0
  · simp [h0]
  · have h0' : ¬ (y ≤ 0 ∧ x ≤ 0) := fun h ↦ h0 ⟨h.2, h.1⟩
    by_cases hp : 0 < x ∧ 0 < y
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h0'),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp.2, hp.1⟩ h)]
      congr 1; rw [Real.log_div hp.1.ne' hp.2.ne', Real.log_div hp.2.ne' hp.1.ne']; ring
    · have hp' : ¬ (0 < y ∧ 0 < x) := fun h ↦ hp ⟨h.2, h.1⟩
      simp [h0, h0', hp, hp']

lemma logDissKernel_mul_left {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    logDissKernel (α * x) (α * y) = ENNReal.ofReal α * logDissKernel x y := by
  rw [logDissKernel, logDissKernel]
  have hle : (α * x ≤ 0 ∧ α * y ≤ 0) ↔ (x ≤ 0 ∧ y ≤ 0) :=
    and_congr (mul_nonpos_iff.trans (by simp [hα.le, not_le.mpr hα]))
      (mul_nonpos_iff.trans (by simp [hα.le, not_le.mpr hα]))
  have hlt : (0 < α * x ∧ 0 < α * y) ↔ (0 < x ∧ 0 < y) :=
    and_congr (mul_pos_iff_of_pos_left hα) (mul_pos_iff_of_pos_left hα)
  by_cases h0 : x ≤ 0 ∧ y ≤ 0
  · simp [h0, hle.mpr h0]
  · have h0' : ¬ (α * x ≤ 0 ∧ α * y ≤ 0) := mt hle.mp h0
    by_cases hp : 0 < x ∧ 0 < y
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0'), ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hlt.mpr hp) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ← ENNReal.ofReal_mul hα.le,
        mul_div_mul_left x y hα.ne']
      congr 1; ring
    · have hp' : ¬ (0 < α * x ∧ 0 < α * y) := mt hlt.mp hp
      simp [h0, h0', hp, hp', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne']

/-- Quadratic lower bound $(x - y)^2 \le (x - y)\ln(x/y) \cdot x$ for $0 \le y < x$. -/
theorem sq_le_logDissKernel_mul {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) :
    ENNReal.ofReal ((x - y) ^ 2) ≤ logDissKernel x y * ENNReal.ofReal x := by
  have hx : 0 < x := hy.trans_lt hyx
  rcases hy.eq_or_lt with rfl | hy_pos
  · have h1 : ¬ (x ≤ 0 ∧ (0 : ℝ) ≤ 0) := fun h ↦ not_le.mpr hx h.1
    have h2 : ¬ (0 < x ∧ (0 : ℝ) < 0) := fun h ↦ lt_irrefl 0 h.2
    simp only [logDissKernel, h1, h2, ↓reduceIte, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hx).ne',
      le_top]
  · have h1 : ¬ (x ≤ 0 ∧ y ≤ 0) := fun h ↦ not_le.mpr hx h.1
    rw [logDissKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, hy_pos⟩ h),
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith)
        (Real.log_nonneg ((one_le_div hy_pos).mpr hyx.le)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx hy_pos)
    rw [inv_div] at hlog
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (show 0 ≤ x - y by linarith)) hx.le
    have hsimp : (x - y) * (1 - y / x) * x = (x - y) ^ 2 := by field_simp [hx.ne']
    linarith

/-- Extended-real entropy dissipation functional $D(c) \in [0, \infty]$. -/
@[expose] noncomputable def dissipation (a aDot b bDot c : ℕ × ℕ → ℝ) : ℝ≥0∞ :=
  ∑' p : Omega,
    (logDissKernel (a p.1 * c (1, 0) * c p.1) (b (p.1.1 + 1, p.1.2) * c (p.1.1 + 1, p.1.2)) +
      logDissKernel (aDot p.1 * c (0, 1) * c p.1) (bDot (p.1.1, p.1.2 + 1) * c (p.1.1, p.1.2 + 1)))

lemma dissipation_def (a aDot b bDot c : ℕ × ℕ → ℝ) :
    dissipation a aDot b bDot c = ∑' p : Omega,
      (logDissKernel (a p.1 * c (1, 0) * c p.1) (b (p.1.1 + 1, p.1.2) * c (p.1.1 + 1, p.1.2)) +
        logDissKernel (aDot p.1 * c (0, 1) * c p.1)
          (bDot (p.1.1, p.1.2 + 1) * c (p.1.1, p.1.2 + 1))) := rfl

/-- Quasi-steady-state cluster distribution $\bar{c}_{r,s} = c_{1,0}^r c_{0,1}^s Q_{r,s}$. -/
@[expose] def cbar (Q c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := c (1, 0) ^ p.1 * c (0, 1) ^ p.2 * Q p
lemma cbar_def (Q c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    cbar Q c p = c (1, 0) ^ p.1 * c (0, 1) ^ p.2 * Q p := rfl
@[simp, grind =] lemma cbar_apply (Q c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    cbar Q c p = c (1, 0) ^ p.1 * c (0, 1) ^ p.2 * Q p := rfl

/-- Truncated linearly weighted dissipation functional $D^{N,1}(c) \in [0, \infty]$. -/
@[expose] noncomputable def dnlin (Q : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) : ℝ≥0∞ :=
  ∑ p ∈ omegaLe (N - 1), ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) *
    (logDissKernel (c (1, 0) * c p) (Q p / Q (p.1 + 1, p.2) * c (p.1 + 1, p.2)) +
      logDissKernel (c (0, 1) * c p) (Q p / Q (p.1, p.2 + 1) * c (p.1, p.2 + 1)))

lemma dnlin_def (Q : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) :
    dnlin Q N c = ∑ p ∈ omegaLe (N - 1), ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) *
      (logDissKernel (c (1, 0) * c p) (Q p / Q (p.1 + 1, p.2) * c (p.1 + 1, p.2)) +
        logDissKernel (c (0, 1) * c p) (Q p / Q (p.1, p.2 + 1) * c (p.1, p.2 + 1))) := rfl

/-- Representation of $D^{N,1}(c)$ in terms of the quasi-steady-state ratio $u = c / \bar{c}$. -/
theorem dnlin_eq_sum_cbar {Q c : ℕ × ℕ → ℝ} (N : ℕ)
    (hc1 : 0 < c (1, 0)) (hc2 : 0 < c (0, 1)) (hQ : ∀ p ∈ Omega, 0 < Q p) :
    dnlin Q N c = ∑ p ∈ omegaLe (N - 1), ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) *
      (ENNReal.ofReal (c (1, 0) * cbar Q c p) *
          logDissKernel (c p / cbar Q c p) (c (p.1 + 1, p.2) / cbar Q c (p.1 + 1, p.2)) +
        ENNReal.ofReal (c (0, 1) * cbar Q c p) *
          logDissKernel (c p / cbar Q c p) (c (p.1, p.2 + 1) / cbar Q c (p.1, p.2 + 1))) := by
  rw [dnlin]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_om := mem_Omega_of_mem_omegaLe hp
  have hcb_pos : 0 < cbar Q c p := mul_pos (mul_pos (pow_pos hc1 _) (pow_pos hc2 _)) (hQ p hp_om)
  have hQ_r := (hQ (p.1 + 1, p.2) (succ_fst_mem_Omega p)).ne'
  have hQ_s := (hQ (p.1, p.2 + 1) (succ_snd_mem_Omega p)).ne'
  have hcb_r : c (1, 0) * cbar Q c p * (c (p.1 + 1, p.2) / cbar Q c (p.1 + 1, p.2)) =
      Q p / Q (p.1 + 1, p.2) * c (p.1 + 1, p.2) := by
    simp only [cbar, pow_succ]; field_simp [hc1.ne', hc2.ne', hQ_r, (hQ p hp_om).ne']
  have hcb_s : c (0, 1) * cbar Q c p * (c (p.1, p.2 + 1) / cbar Q c (p.1, p.2 + 1)) =
      Q p / Q (p.1, p.2 + 1) * c (p.1, p.2 + 1) := by
    simp only [cbar, pow_succ]; field_simp [hc1.ne', hc2.ne', hQ_s, (hQ p hp_om).ne']
  have h1 : c (1, 0) * cbar Q c p * (c p / cbar Q c p) = c (1, 0) * c p := by
    field_simp [hcb_pos.ne']
  have h2 : c (0, 1) * cbar Q c p * (c p / cbar Q c p) = c (0, 1) * c p := by
    field_simp [hcb_pos.ne']
  rw [← logDissKernel_mul_left (mul_pos hc1 hcb_pos),
    ← logDissKernel_mul_left (mul_pos hc2 hcb_pos), h1, h2, hcb_r, hcb_s]

/-- Isotropic coagulation growth:
$c_\alpha (r + s)^\alpha \le a_{r,s}, \dot{a}_{r,s} \le C_\alpha (r + s)^\alpha$ for
$\alpha \in [0, 1]$. -/
@[expose]
def HasIsotropicKinetics (a aDot : ℕ × ℕ → ℝ) (α cα Cα : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ 0 < cα ∧ 0 < Cα ∧
    ∀ p ∈ Omega,
      cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α ≤ a p ∧ a p ≤ Cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α ∧
      cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α ≤ aDot p ∧ aDot p ≤ Cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α

lemma hasIsotropicKinetics_def {a aDot : ℕ × ℕ → ℝ} {α cα Cα : ℝ} :
    HasIsotropicKinetics a aDot α cα Cα ↔
      0 ≤ α ∧ α ≤ 1 ∧ 0 < cα ∧ 0 < Cα ∧
        ∀ p ∈ Omega,
          cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α ≤ a p ∧ a p ≤ Cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α ∧
          cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α ≤ aDot p ∧ aDot p ≤ Cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α :=
  Iff.rfl

/-- Lower comparison $D(c) \ge \frac{c_\alpha}{2} N^{\alpha - 1} D^{N,1}(c)$ under isotropic
kinetics and detailed balance for $N \ge 2$. -/
theorem dissipation_ge_dnlin {a aDot b bDot Q c : ℕ × ℕ → ℝ} {α cα Cα : ℝ} {N : ℕ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα)
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q) (hN : 2 ≤ N) :
    ENNReal.ofReal ((cα / 2) * (N : ℝ) ^ (α - 1)) * dnlin Q N c ≤ dissipation a aDot b bDot c := by
  obtain ⟨_, hα1, hcα, _, hbound⟩ := hKin
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpref_nn : 0 ≤ (cα / 2) * (N : ℝ) ^ (α - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hN_pos.le _)
  rw [dnlin, Finset.mul_sum, dissipation]
  refine le_trans ?_ (sum_le_tsum (omegaSubFinset (N - 1)))
  rw [sum_omegaSubFinset (N - 1) (fun p ↦
    logDissKernel (a p * c (1, 0) * c p) (b (p.1 + 1, p.2) * c (p.1 + 1, p.2)) +
      logDissKernel (aDot p * c (0, 1) * c p) (bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1)))]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_mem := mem_omegaLe_iff.mp hp
  obtain ⟨ha_lo, _, haDot_lo, _⟩ := hbound p hp_mem.1
  obtain ⟨hb_eq, hbDot_eq⟩ := hDB.2.2.2 p hp_mem.1
  have hn_pos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p.1 + p.2)
  have ha_pos : 0 < a p := (mul_pos hcα (Real.rpow_pos_of_pos hn_pos α)).trans_le ha_lo
  have haDot_pos : 0 < aDot p := (mul_pos hcα (Real.rpow_pos_of_pos hn_pos α)).trans_le haDot_lo
  have hstep : (cα / 2) * (N : ℝ) ^ (α - 1) * ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤
      cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α := by
    have h2 : ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 2 * ((p.1 + p.2 : ℕ) : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) by exact_mod_cast hp_mem.1]
    have hpow_le : (N : ℝ) ^ (α - 1) ≤ ((p.1 + p.2 : ℕ) : ℝ) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hn_pos
        (by exact_mod_cast (by omega : p.1 + p.2 ≤ N)) (by linarith)
    have hrpow_id : ((p.1 + p.2 : ℕ) : ℝ) ^ (α - 1) * ((p.1 + p.2 : ℕ) : ℝ) =
        ((p.1 + p.2 : ℕ) : ℝ) ^ α := by
      conv_rhs => rw [show α = (α - 1) + 1 by ring]
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    calc
      (cα / 2) * (N : ℝ) ^ (α - 1) * ((p.1 + p.2 + 1 : ℕ) : ℝ)
          ≤ (cα / 2) * (N : ℝ) ^ (α - 1) * (2 * ((p.1 + p.2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hpref_nn
      _ = cα * ((N : ℝ) ^ (α - 1) * ((p.1 + p.2 : ℕ) : ℝ)) := by ring
      _ ≤ cα * (((p.1 + p.2 : ℕ) : ℝ) ^ (α - 1) * ((p.1 + p.2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hn_pos.le) hcα.le
      _ = cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α := by rw [hrpow_id]
  have hcoeff_a : ENNReal.ofReal ((cα / 2) * (N : ℝ) ^ (α - 1)) *
      ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ ENNReal.ofReal (a p) := by
    rw [← ENNReal.ofReal_mul hpref_nn]; exact ENNReal.ofReal_le_ofReal (hstep.trans ha_lo)
  have hcoeff_aDot : ENNReal.ofReal ((cα / 2) * (N : ℝ) ^ (α - 1)) *
      ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ ENNReal.ofReal (aDot p) := by
    rw [← ENNReal.ofReal_mul hpref_nn]; exact ENNReal.ofReal_le_ofReal (hstep.trans haDot_lo)
  have hR_eq : logDissKernel (a p * c (1, 0) * c p) (b (p.1 + 1, p.2) * c (p.1 + 1, p.2)) =
      ENNReal.ofReal (a p) *
        logDissKernel (c (1, 0) * c p) (Q p / Q (p.1 + 1, p.2) * c (p.1 + 1, p.2)) := by
    rw [← logDissKernel_mul_left ha_pos, hb_eq]; congr 1 <;> ring
  have hS_eq : logDissKernel (aDot p * c (0, 1) * c p) (bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1)) =
      ENNReal.ofReal (aDot p) *
        logDissKernel (c (0, 1) * c p) (Q p / Q (p.1, p.2 + 1) * c (p.1, p.2 + 1)) := by
    rw [← logDissKernel_mul_left haDot_pos, hbDot_eq]; congr 1 <;> ring
  rw [hR_eq, hS_eq, ← mul_assoc, mul_add]
  exact add_le_add (mul_le_mul_left hcoeff_a _) (mul_le_mul_left hcoeff_aDot _)

/-- Equilibrium cluster distribution $\bar{c}^{z,w}_{r,s} = z^r w^s Q_{r,s}$. -/
@[expose] def equil (Q : ℕ × ℕ → ℝ) (z w : ℝ) (p : ℕ × ℕ) : ℝ := z ^ p.1 * w ^ p.2 * Q p
lemma equil_def (Q : ℕ × ℕ → ℝ) (z w : ℝ) (p : ℕ × ℕ) :
    equil Q z w p = z ^ p.1 * w ^ p.2 * Q p := rfl
@[simp, grind =] lemma equil_apply (Q : ℕ × ℕ → ℝ) (z w : ℝ) (p : ℕ × ℕ) :
    equil Q z w p = z ^ p.1 * w ^ p.2 * Q p := rfl

/-- Region of existence $\mathcal{E} = \{(z, w) \in \mathbb{R}_{\ge 0}^2 \mid \bar{c}^{z,w} \in
X^+\}$. -/
@[expose] def regionOfExistence (Q : ℕ × ℕ → ℝ) : Set (ℝ × ℝ) :=
  {zw | 0 ≤ zw.1 ∧ 0 ≤ zw.2 ∧ InXPlus (equil Q zw.1 zw.2)}

lemma regionOfExistence_def (Q : ℕ × ℕ → ℝ) :
    regionOfExistence Q = {zw : ℝ × ℝ | 0 ≤ zw.1 ∧ 0 ≤ zw.2 ∧ InXPlus (equil Q zw.1 zw.2)} := rfl

@[simp, grind =] lemma mem_regionOfExistence_iff {Q : ℕ × ℕ → ℝ} {zw : ℝ × ℝ} :
    zw ∈ regionOfExistence Q ↔ 0 ≤ zw.1 ∧ 0 ≤ zw.2 ∧ InXPlus (equil Q zw.1 zw.2) := Iff.rfl

/-- Relative entropy density $\Psi(x) = x \ln x + 1 - x$ ($x > 0$) and $\Psi(x) = 1$ ($x \le 0$). -/
@[expose] noncomputable def psi (x : ℝ) : ℝ := if x ≤ 0 then 1 else x * Real.log x + 1 - x
lemma psi_def (x : ℝ) : psi x = if x ≤ 0 then 1 else x * Real.log x + 1 - x := rfl
@[simp, grind =] lemma psi_zero : psi 0 = 1 := by simp [psi]
@[simp, grind =] lemma psi_one : psi 1 = 0 := by simp [psi]
lemma psi_of_pos {x : ℝ} (hx : 0 < x) : psi x = x * Real.log x + 1 - x := by
  rw [psi, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- Non-negativity $\Psi(x) \ge 0$ for all $x \in \mathbb{R}$. -/
theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  rw [psi]; split_ifs with hx
  · exact zero_le_one
  · have hx_pos : 0 < x := lt_of_not_ge hx
    have hmul := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx_pos) hx_pos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx_pos.ne'] at hmul; linarith

/-- Characterization of zeros: $\Psi(x) = 0 \iff x = 1$. -/
theorem psi_eq_zero_iff {x : ℝ} : psi x = 0 ↔ x = 1 := by
  constructor
  · intro h
    by_cases hx : x ≤ 0
    · simp [psi, hx] at h
    · have hx_pos : 0 < x := lt_of_not_ge hx
      rw [psi_of_pos hx_pos] at h
      have hlog : Real.log x⁻¹ = x⁻¹ - 1 := by
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
        have hge : x⁻¹ - 1 ≤ Real.log x⁻¹ := by
          rw [Real.log_inv]; have hmul : x * (x⁻¹ - 1) = 1 - x := by field_simp [hx_pos.ne']
          nlinarith
        linarith
      have hexp : Real.exp (x⁻¹ - 1) = x⁻¹ := by rw [← hlog, Real.exp_log (inv_pos.mpr hx_pos)]
      have hsub : x⁻¹ - 1 = 0 := by by_contra hne; linarith [Real.add_one_lt_exp hne]
      exact inv_eq_one.mp (by linarith)
  · rintro rfl; exact psi_one

/-- Relative entropy $H[c \mid d] = \sum_{(r,s) \in \Omega} d_{r,s} \Psi(c_{r,s} / d_{r,s})$. -/
@[expose] noncomputable def relEntropy (c d : ℕ × ℕ → ℝ) : ℝ :=
  ∑' p : Omega, d p.1 * psi (c p.1 / d p.1)

lemma relEntropy_def (c d : ℕ × ℕ → ℝ) :
    relEntropy c d = ∑' p : Omega, d p.1 * psi (c p.1 / d p.1) := rfl

/-- Relative entropy restricted to a finite subset $\Gamma \subseteq \mathbb{N}^2$. -/
@[expose] noncomputable def relEntropyOn (Γ : Finset (ℕ × ℕ)) (c d : ℕ × ℕ → ℝ) : ℝ :=
  ∑ p ∈ Γ, d p * psi (c p / d p)

lemma relEntropyOn_def (Γ : Finset (ℕ × ℕ)) (c d : ℕ × ℕ → ℝ) :
    relEntropyOn Γ c d = ∑ p ∈ Γ, d p * psi (c p / d p) := rfl

/-- Truncated relative entropy $H^N[c \mid d] = H^{\Omega_{\le N}}[c \mid d]$. -/
@[expose]
noncomputable def relEntropyTrunc (N : ℕ) (c d : ℕ × ℕ → ℝ) : ℝ := relEntropyOn (omegaLe N) c d
lemma relEntropyTrunc_def (N : ℕ) (c d : ℕ × ℕ → ℝ) :
    relEntropyTrunc N c d = relEntropyOn (omegaLe N) c d := rfl

/-! ### Standing Kinetic, Thermodynamic, and Structural Assumptions -/

/-- Root-asymptotic bounds: positive $\liminf$ and finite $\limsup$ of $Q_{r,s}^{1/(r+s)}$ as
$r + s \to \infty$. -/
@[expose]
def HasRootBounds (Q : ℕ × ℕ → ℝ) : Prop :=
  (∀ p ∈ Omega, 0 < Q p) ∧
    (∃ qMin > 0, ∃ N : ℕ, ∀ p ∈ Omega, N ≤ p.1 + p.2 → qMin ≤ Q p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))) ∧
    (∃ qMax > 0, ∃ N : ℕ, ∀ p ∈ Omega, N ≤ p.1 + p.2 → Q p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)) ≤ qMax)

lemma hasRootBounds_def {Q : ℕ × ℕ → ℝ} : HasRootBounds Q ↔ (∀ p ∈ Omega, 0 < Q p) ∧
    (∃ qMin > 0, ∃ N : ℕ, ∀ p ∈ Omega, N ≤ p.1 + p.2 → qMin ≤ Q p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))) ∧
    (∃ qMax > 0, ∃ N : ℕ, ∀ p ∈ Omega, N ≤ p.1 + p.2 → Q p ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)) ≤ qMax) :=
  Iff.rfl

/-- Combinatorial boundary lower bounds on $Q_{r,s}/Q_{r+1,s}$ and $Q_{r,s}/Q_{r,s+1}$. -/
@[expose]
def HasBoundaryCombBounds (Q : ℕ × ℕ → ℝ) (lam mu : ℝ) : Prop :=
  0 < lam ∧ 0 < mu ∧
    ∀ p ∈ Omega,
      (1 / lam) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ Q p / Q (p.1 + 1, p.2) ∧
      (1 / mu) * ((p.2 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ Q p / Q (p.1, p.2 + 1)

lemma hasBoundaryCombBounds_def {Q : ℕ × ℕ → ℝ} {lam mu : ℝ} : HasBoundaryCombBounds Q lam mu ↔
    0 < lam ∧ 0 < mu ∧
      ∀ p ∈ Omega,
        (1 / lam) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ Q p / Q (p.1 + 1, p.2) ∧
        (1 / mu) * ((p.2 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ Q p / Q (p.1, p.2 + 1) :=
  Iff.rfl

/-- Discrete log-concavity condition on level $n$ of $Q$ connecting levels $n$ and $n + 1$
(repaired Equation `(2.6)`, equivalent to Equation `(2.16)`). -/
@[expose]
def IsLogConcaveLevel (Q : ℕ × ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ k r : ℕ, k < r → r ≤ n → Q (r, n - r) * Q (k, n + 1 - k) ≤ Q (r, n + 1 - r) * Q (k, n - k)) ∧
  (∀ k r : ℕ, k < r → r ≤ n →
    Q (r + 1, n - r) * Q (k, n - k) ≤ Q (r, n - r) * Q (k + 1, n - k))

lemma isLogConcaveLevel_def {Q : ℕ × ℕ → ℝ} {n : ℕ} : IsLogConcaveLevel Q n ↔
    (∀ k r : ℕ, k < r → r ≤ n → Q (r, n - r) * Q (k, n + 1 - k) ≤ Q (r, n + 1 - r) * Q (k, n - k)) ∧
    (∀ k r : ℕ, k < r → r ≤ n →
      Q (r + 1, n - r) * Q (k, n - k) ≤ Q (r, n - r) * Q (k + 1, n - k)) := Iff.rfl

/-- Literal transcription of Equation `(2.6)` on level $n$, where the second inequality
uses $(r + 1, n - r - 1)$ and $(k + 1, n - k - 1)$ on $0 \le k < r < n$. -/
@[expose]
def IsLiteralLogConcaveLevel (Q : ℕ × ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ k r : ℕ, k < r → r ≤ n → Q (r, n - r) * Q (k, n + 1 - k) ≤ Q (r, n + 1 - r) * Q (k, n - k)) ∧
  (∀ k r : ℕ, k < r → r < n →
    Q (r + 1, n - r - 1) * Q (k, n - k) ≤ Q (r, n - r) * Q (k + 1, n - k - 1))

lemma isLiteralLogConcaveLevel_def {Q : ℕ × ℕ → ℝ} {n : ℕ} : IsLiteralLogConcaveLevel Q n ↔
    (∀ k r : ℕ, k < r → r ≤ n → Q (r, n - r) * Q (k, n + 1 - k) ≤ Q (r, n + 1 - r) * Q (k, n - k)) ∧
    (∀ k r : ℕ, k < r → r < n →
      Q (r + 1, n - r - 1) * Q (k, n - k) ≤ Q (r, n - r) * Q (k + 1, n - k - 1)) := Iff.rfl

/-- Level-sum ratio $m_n(z, w) = \bigl(\sum_{r+s=n} \bar{c}^{z,w}_{r,s}\bigr) /
\bigl(\sum_{r+s=n-1} \bar{c}^{z,w}_{r,s}\bigr)$. -/
@[expose] noncomputable def levelSumRatio (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ omegaEq n, equil Q z w p) / (∑ p ∈ omegaEq (n - 1), equil Q z w p)

lemma levelSumRatio_def (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) :
    levelSumRatio Q z w n =
      (∑ p ∈ omegaEq n, equil Q z w p) / (∑ p ∈ omegaEq (n - 1), equil Q z w p) := rfl

/-- Level maximum $\max_{r+s=n} \bar{c}^{z,w}_{r,s}$. -/
@[expose] def levelMax (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) : ℝ :=
  (omegaEq n).sup' (omegaEq_nonempty n) (equil Q z w)

lemma levelMax_def (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) :
    levelMax Q z w n = (omegaEq n).sup' (omegaEq_nonempty n) (equil Q z w) := rfl

/-- Level-maximum ratio $q_n(z, w) = \bigl(\max_{r+s=n} \bar{c}^{z,w}_{r,s}\bigr) /
\bigl(\max_{r+s=n-1} \bar{c}^{z,w}_{r,s}\bigr)$. -/
@[expose] noncomputable def levelMaxRatio (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) : ℝ :=
  levelMax Q z w n / levelMax Q z w (n - 1)

lemma levelMaxRatio_def (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) :
    levelMaxRatio Q z w n = levelMax Q z w n / levelMax Q z w (n - 1) := rfl

/-- Uniform relative convergence of $m_n(z, w)$ to $m_\infty(z, w)$ on compact monomer-density
annuli. -/
@[expose]
def HasLevelSumRatioLimit (Q : ℕ × ℕ → ℝ) (mInf : ℝ → ℝ → ℝ) : Prop :=
  (∀ z w : ℝ, 0 ≤ z → 0 ≤ w → 0 < max z w → 0 < mInf z w) ∧
    ∀ η R ε : ℝ, 0 < η → 0 < R → 0 < ε →
      ∃ M : ℕ, ∀ n ≥ M, ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → η ≤ max z w → max z w ≤ R →
        |levelSumRatio Q z w n - mInf z w| ≤ ε * mInf z w

lemma hasLevelSumRatioLimit_def {Q : ℕ × ℕ → ℝ} {mInf : ℝ → ℝ → ℝ} :
    HasLevelSumRatioLimit Q mInf ↔ (∀ z w : ℝ, 0 ≤ z → 0 ≤ w → 0 < max z w → 0 < mInf z w) ∧
      ∀ η R ε : ℝ, 0 < η → 0 < R → 0 < ε →
        ∃ M : ℕ, ∀ n ≥ M, ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → η ≤ max z w → max z w ≤ R →
          |levelSumRatio Q z w n - mInf z w| ≤ ε * mInf z w := Iff.rfl

/-- Uniform relative convergence of $q_n(z, w)$ to $q_\infty(z, w)$ on compact monomer-density
annuli. -/
@[expose]
def HasLevelMaxRatioLimit (Q : ℕ × ℕ → ℝ) (qInf : ℝ → ℝ → ℝ) : Prop :=
  (∀ z w : ℝ, 0 ≤ z → 0 ≤ w → 0 < max z w → 0 < qInf z w) ∧
    ∀ η R ε : ℝ, 0 < η → 0 < R → 0 < ε →
      ∃ M : ℕ, ∀ n ≥ M, ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → η ≤ max z w → max z w ≤ R →
        |levelMaxRatio Q z w n - qInf z w| ≤ ε * qInf z w

lemma hasLevelMaxRatioLimit_def {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ} :
    HasLevelMaxRatioLimit Q qInf ↔ (∀ z w : ℝ, 0 ≤ z → 0 ≤ w → 0 < max z w → 0 < qInf z w) ∧
      ∀ η R ε : ℝ, 0 < η → 0 < R → 0 < ε →
        ∃ M : ℕ, ∀ n ≥ M, ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → η ≤ max z w → max z w ≤ R →
          |levelMaxRatio Q z w n - qInf z w| ≤ ε * qInf z w := Iff.rfl

/-- Variational selection inequality characterizing the limiting equilibrium $(z, w) \in
\mathcal{E}$ for initial masses $(\rho, \sigma)$. -/
@[expose]
def IsSteadyStateLimit (Q : ℕ × ℕ → ℝ) (ρ σ z w : ℝ) : Prop :=
  0 < z ∧ 0 < w ∧ (z, w) ∈ regionOfExistence Q ∧
    ∀ u v : ℝ, 0 < u → 0 < v → (u, v) ∈ regionOfExistence Q →
      0 ≤ Real.log (z / u) * (ρ - typeIMass (equil Q z w)) +
          Real.log (w / v) * (σ - typeIIMass (equil Q z w))

lemma isSteadyStateLimit_def {Q : ℕ × ℕ → ℝ} {ρ σ z w : ℝ} : IsSteadyStateLimit Q ρ σ z w ↔
    0 < z ∧ 0 < w ∧ (z, w) ∈ regionOfExistence Q ∧
      ∀ u v : ℝ, 0 < u → 0 < v → (u, v) ∈ regionOfExistence Q →
        0 ≤ Real.log (z / u) * (ρ - typeIMass (equil Q z w)) +
            Real.log (w / v) * (σ - typeIIMass (equil Q z w)) := Iff.rfl

/-- Gibbs chemical potential factor $\varphi(\xi) = \exp(\Phi(\xi) + (1 - \xi)\Phi'(\xi))$ on
$(0, 1)$, extended by $e^{\Phi(1)}$ at $\xi = 1$. -/
@[expose] noncomputable def phiGibbs (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if ξ = 1 then Real.exp (Φ 1) else Real.exp (Φ ξ + (1 - ξ) * deriv Φ ξ)

lemma phiGibbs_def (Φ : ℝ → ℝ) (ξ : ℝ) : phiGibbs Φ ξ =
    if ξ = 1 then Real.exp (Φ 1) else Real.exp (Φ ξ + (1 - ξ) * deriv Φ ξ) := rfl

/-- Gibbs chemical potential factor $\psi(\xi) = \exp(\Phi(\xi) - \xi \Phi'(\xi))$ on $(0, 1)$,
extended by $e^{\Phi(0)}$ at $\xi = 0$. -/
@[expose] noncomputable def psiGibbs (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if ξ = 0 then Real.exp (Φ 0) else Real.exp (Φ ξ - ξ * deriv Φ ξ)

lemma psiGibbs_def (Φ : ℝ → ℝ) (ξ : ℝ) : psiGibbs Φ ξ =
    if ξ = 0 then Real.exp (Φ 0) else Real.exp (Φ ξ - ξ * deriv Φ ξ) := rfl

/-- Binding energy $G_{z,w}(\xi) = \xi \ln z + (1 - \xi) \ln w + \Phi(\xi)$. -/
@[expose] noncomputable def bindingEnergy (Φ : ℝ → ℝ) (z w ξ : ℝ) : ℝ :=
  ξ * Real.log z + (1 - ξ) * Real.log w + Φ ξ

lemma bindingEnergy_def (Φ : ℝ → ℝ) (z w ξ : ℝ) :
    bindingEnergy Φ z w ξ = ξ * Real.log z + (1 - ξ) * Real.log w + Φ ξ := rfl
@[simp, grind =] lemma bindingEnergy_apply (Φ : ℝ → ℝ) (z w ξ : ℝ) :
    bindingEnergy Φ z w ξ = ξ * Real.log z + (1 - ξ) * Real.log w + Φ ξ := rfl

/-- Full Gibbs free-energy decomposition assumptions on $Q$, $\Phi$, and higher-order error factors
$f, g$. -/
@[expose]
def HasGibbsFreeEnergyDecomp (Q : ℕ × ℕ → ℝ) (Φ : ℝ → ℝ) (f g : ℕ × ℕ → ℝ) : Prop :=
  (∀ p ∈ Omega, 0 < Q p) ∧ ContDiffOn ℝ 2 Φ (Set.Ioo 0 1) ∧ ContinuousOn Φ (Set.Icc 0 1) ∧
  (∃ l₁ : ℝ, Filter.Tendsto (fun ξ ↦ (1 - ξ) * deriv Φ ξ) (nhdsWithin 1 (Set.Iio 1)) (nhds l₁)) ∧
  (∃ l₀ : ℝ, Filter.Tendsto (fun ξ ↦ ξ * deriv Φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds l₀)) ∧
  (∀ p ∈ Omega,
    Q (p.1 + 1, p.2) / Q p = phiGibbs Φ (((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) * f p ∧
    Q (p.1, p.2 + 1) / Q p = psiGibbs Φ ((p.1 : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) * g p) ∧
  (∀ ε > 0, ∃ N : ℕ, ∀ p ∈ Omega, N ≤ p.1 + p.2 → |1 - f p| < ε ∧ |1 - g p| < ε) ∧
  (∃ γ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
    (1 - ξ) * deriv (deriv Φ) ξ ≤ -γ ∧ ξ * deriv (deriv Φ) ξ ≤ -γ) ∧
  (∃ b₀ : ℝ, Filter.Tendsto (fun ξ ↦ ξ * phiGibbs Φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds b₀)) ∧
  (∃ b₁ : ℝ, Filter.Tendsto (fun ξ ↦ (1 - ξ) * psiGibbs Φ ξ)
    (nhdsWithin 1 (Set.Iio 1)) (nhds b₁)) ∧
  (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ, 0 < r → r ≤ n →
    (f (r, n - r) / f (r - 1, n - r + 1)) ^ (n + 1) ≤ 1 + ε) ∧
  (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ, r < n →
    1 - ε ≤ (g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1))

lemma hasGibbsFreeEnergyDecomp_def {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ} :
    HasGibbsFreeEnergyDecomp Q Φ f g ↔
      (∀ p ∈ Omega, 0 < Q p) ∧ ContDiffOn ℝ 2 Φ (Set.Ioo 0 1) ∧ ContinuousOn Φ (Set.Icc 0 1) ∧
      (∃ l₁ : ℝ, Filter.Tendsto (fun ξ ↦ (1 - ξ) * deriv Φ ξ)
        (nhdsWithin 1 (Set.Iio 1)) (nhds l₁)) ∧
      (∃ l₀ : ℝ, Filter.Tendsto (fun ξ ↦ ξ * deriv Φ ξ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds l₀)) ∧
      (∀ p ∈ Omega,
        Q (p.1 + 1, p.2) / Q p =
          phiGibbs Φ (((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) * f p ∧
        Q (p.1, p.2 + 1) / Q p =
          psiGibbs Φ ((p.1 : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) * g p) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ p ∈ Omega, N ≤ p.1 + p.2 → |1 - f p| < ε ∧ |1 - g p| < ε) ∧
      (∃ γ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        (1 - ξ) * deriv (deriv Φ) ξ ≤ -γ ∧ ξ * deriv (deriv Φ) ξ ≤ -γ) ∧
      (∃ b₀ : ℝ, Filter.Tendsto (fun ξ ↦ ξ * phiGibbs Φ ξ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds b₀)) ∧
      (∃ b₁ : ℝ, Filter.Tendsto (fun ξ ↦ (1 - ξ) * psiGibbs Φ ξ)
        (nhdsWithin 1 (Set.Iio 1)) (nhds b₁)) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ, 0 < r → r ≤ n →
        (f (r, n - r) / f (r - 1, n - r + 1)) ^ (n + 1) ≤ 1 + ε) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ, r < n →
        1 - ε ≤ (g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1)) := Iff.rfl

end Papers.arxiv_2609_29891
