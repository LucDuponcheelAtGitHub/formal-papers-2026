module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandela B. Quashie, J. W. Burby, Andrew J.
   Christlieb, Qi Tang, "A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson
   System", arXiv:2605.21794, https://arxiv.org/abs/2605.21794v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# One-Dimensional Periodic Monopole-Dipole Green's Potentials and Jump Laws

This module formalizes under standard Lean axioms the exact periodic monopole and dipole
Green's potentials, their torus descent, off-particle regularity and derivatives, $L^p$ bounds,
and interface jump laws for the one-dimensional periodic Vlasov-Poisson system from
`arXiv:2605.21794v1`.

## Main declarations

- `Papers.arxiv_2605_21794.realSign`, `Papers.arxiv_2605_21794.periodicDisp`,
  `Papers.arxiv_2605_21794.periodicDispTorus`,
  `Papers.arxiv_2605_21794.existsUnique_periodicDisp`: real signum and unique centered periodic
  displacement $r(q) \in (-L/2, L/2]$ congruent to $q - Q$ modulo $L$, together with its descent to
  `AddCircle L`.
- `Papers.arxiv_2605_21794.monopolePotential`, `Papers.arxiv_2605_21794.dipolePotential`,
  `Papers.arxiv_2605_21794.exactSingleSourcePotential`: single-particle monopole, dipole, and
  combined periodic Poisson potentials, their smooth polynomial formulas on $(Q, Q + L)$, global
  continuity and sharp Lipschitz bound $|\psi^{\ast}|/2$ for $\varphi_M$, $L^2$/$L^\infty$
  membership, off-particle smoothness and classical derivatives, and zero-mean property.
- `Papers.arxiv_2605_21794.HasJumpAt`, `Papers.arxiv_2605_21794.jumpAt`,
  `Papers.arxiv_2605_21794.hasJumpAt_exactSingleSourcePotential`,
  `Papers.arxiv_2605_21794.hasJumpAt_deriv_exactSingleSourcePotential`: guarded and total
  interface jump operators $[g]_Q = g(Q^+) - g(Q^-)$ and exact jump laws $[\varphi]_Q = -p^{\ast}$,
  $[\varphi']_Q = -\psi^{\ast}$.

## Source correspondence

- `numerical-analysis.tex`, Section 6:
  `\label{eq:solution}`, `\label{eq:jumps}` — formalized via `periodicDisp`,
  `monopolePotential`, `dipolePotential`, `exactSingleSourcePotential`, `HasJumpAt`, `jumpAt`,
  `hasJumpAt_exactSingleSourcePotential`, and `hasJumpAt_deriv_exactSingleSourcePotential`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_21794

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Real signum and centered periodic displacement -/

/-- Real-valued signum function $\mathrm{sgn}(x) \in \{-1, 0, 1\}$. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp, grind =]
theorem realSign_zero : realSign 0 = 0 := by simp [realSign]

@[simp]
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by simp [realSign, hx]

@[simp]
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign, not_lt.mpr hx.le, hx]

@[simp, grind =]
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx)]; ring
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg (neg_neg_of_pos hx)]

theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  unfold realSign; split_ifs <;> norm_num

@[fun_prop]
theorem measurable_realSign : Measurable realSign := by
  unfold realSign
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- Centered periodic displacement $r(q) = (q - Q) - \lceil (q - Q)/L - 1/2 \rceil L$, taking
values in $(-L/2, L/2]$ for $L > 0$. -/
noncomputable def periodicDisp (L Q q : ℝ) : ℝ :=
  (q - Q) - ⌈(q - Q) / L - (1 / 2 : ℝ)⌉ * L

theorem periodicDisp_def (L Q q : ℝ) :
    periodicDisp L Q q = (q - Q) - ⌈(q - Q) / L - (1 / 2 : ℝ)⌉ * L := by rfl

@[simp, grind =]
theorem periodicDisp_self (L Q : ℝ) : periodicDisp L Q Q = 0 := by
  unfold periodicDisp
  have hceil : (⌈(Q - Q) / L - (1 / 2 : ℝ)⌉ : ℤ) = 0 := by
    rw [sub_self, zero_div, zero_sub, Int.ceil_eq_iff]
    norm_num
  rw [hceil]
  simp

@[fun_prop]
theorem measurable_periodicDisp (L Q : ℝ) : Measurable (periodicDisp L Q) := by
  unfold periodicDisp
  fun_prop

/-- For $L > 0$, `periodicDisp L Q q` lies in the half-open interval $(-L/2, L/2]$. -/
theorem periodicDisp_mem_Ioc {L : ℝ} (hL : 0 < L) (Q q : ℝ) :
    periodicDisp L Q q ∈ Ioc (-L / 2) (L / 2) := by
  unfold periodicDisp
  set t : ℝ := (q - Q) / L - (1 / 2 : ℝ)
  have h1 : t * L ≤ (⌈t⌉ : ℝ) * L := mul_le_mul_of_nonneg_right (Int.le_ceil t) hL.le
  have h2 : (⌈t⌉ : ℝ) * L < (t + 1) * L := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one t) hL
  have htL : t * L = q - Q - L / 2 := by dsimp [t]; field_simp [hL.ne']
  have ht1L : (t + 1) * L = q - Q + L / 2 := by dsimp [t]; field_simp [hL.ne']; ring
  constructor <;> linarith

theorem abs_periodicDisp_le {L : ℝ} (hL : 0 < L) (Q q : ℝ) :
    |periodicDisp L Q q| ≤ L / 2 := by
  have hm := periodicDisp_mem_Ioc hL Q q
  exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩

/-- Congruence modulo $L$: `(q - Q) - periodicDisp L Q q` is an integer multiple of $L$. -/
theorem exists_int_sub_periodicDisp_eq (L Q q : ℝ) :
    ∃ m : ℤ, (q - Q) - periodicDisp L Q q = m * L :=
  ⟨⌈(q - Q) / L - (1 / 2 : ℝ)⌉, by simp [periodicDisp]⟩

/-- Unique characterization of `periodicDisp`: for $L > 0$, $r = r(q)$ if and only if
$r \in (-L/2, L/2]$ and $q - Q - r \in \mathbb{Z} L$. -/
theorem periodicDisp_eq_iff {L Q q r : ℝ} (hL : 0 < L) :
    r = periodicDisp L Q q ↔ r ∈ Ioc (-L / 2) (L / 2) ∧ ∃ m : ℤ, (q - Q) - r = m * L := by
  refine ⟨fun h ↦ h ▸ ⟨periodicDisp_mem_Ioc hL Q q, exists_int_sub_periodicDisp_eq L Q q⟩, ?_⟩
  rintro ⟨hr, m, hm⟩
  have hp := periodicDisp_mem_Ioc hL Q q
  obtain ⟨k, hk⟩ := exists_int_sub_periodicDisp_eq L Q q
  have hdiff : ((k - m : ℤ) : ℝ) * L = r - periodicDisp L Q q := by push_cast; linarith
  have hub : k - m < 1 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hL).mp
      (by linarith [hr.2, hp.1] : ((k - m : ℤ) : ℝ) * L < (1 : ℝ) * L)
  have hlb : -1 < k - m := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hL).mp
      (by linarith [hr.1, hp.2] : (-1 : ℝ) * L < ((k - m : ℤ) : ℝ) * L)
  have hkm : k - m = 0 := by omega
  have hzero : ((k - m : ℤ) : ℝ) * L = 0 := by simp [hkm]
  linarith

/-- Existence and uniqueness of the centered periodic representative in $(-L/2, L/2]$. -/
theorem existsUnique_periodicDisp {L : ℝ} (hL : 0 < L) (Q q : ℝ) :
    ∃! r : ℝ, r ∈ Ioc (-L / 2) (L / 2) ∧ ∃ m : ℤ, (q - Q) - r = m * L :=
  ⟨periodicDisp L Q q, ⟨periodicDisp_mem_Ioc hL Q q, exists_int_sub_periodicDisp_eq L Q q⟩,
    fun _ hr ↦ (periodicDisp_eq_iff hL).mpr hr⟩

/-- Periodicity of `periodicDisp L Q` with period $L$. -/
theorem periodic_periodicDisp (L Q : ℝ) : Function.Periodic (periodicDisp L Q) L := by
  intro q
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · unfold periodicDisp
    have harg : (q + L - Q) / L - (1 / 2 : ℝ) = ((q - Q) / L - (1 / 2 : ℝ)) + 1 := by
      field_simp [hL]; ring
    rw [harg, Int.ceil_add_one]
    push_cast; ring

theorem periodicDisp_add_int_mul (L Q q : ℝ) (m : ℤ) :
    periodicDisp L Q (q + m * L) = periodicDisp L Q q :=
  (periodic_periodicDisp L Q).int_mul m q

theorem periodicDisp_sub_int_mul (L Q q : ℝ) (m : ℤ) :
    periodicDisp L Q (q - m * L) = periodicDisp L Q q :=
  (periodic_periodicDisp L Q).sub_int_mul_eq m

/-- Descent of the centered periodic displacement `periodicDisp L Q` to the torus `AddCircle L`. -/
noncomputable def periodicDispTorus (L Q : ℝ) : AddCircle L → ℝ :=
  (periodic_periodicDisp L Q).lift

@[simp, grind =]
theorem periodicDispTorus_coe (L Q q : ℝ) :
    periodicDispTorus L Q (q : AddCircle L) = periodicDisp L Q q := by rfl

theorem periodicDispTorus_eq_liftIco (L : ℝ) [Fact (0 < L)] (Q a : ℝ) :
    periodicDispTorus L Q = AddCircle.liftIco L a (periodicDisp L Q) := by
  ext x
  let y : Ico a (a + L) := AddCircle.equivIco L a x
  have hy : (y.1 : AddCircle L) = x := AddCircle.coe_equivIco (p := L) (a := a) (y := x)
  rw [← hy, periodicDispTorus_coe, AddCircle.liftIco_coe_apply y.2]

theorem periodicDispTorus_eq_liftIoc (L : ℝ) [Fact (0 < L)] (Q a : ℝ) :
    periodicDispTorus L Q = AddCircle.liftIoc L a (periodicDisp L Q) := by
  ext x
  let y : Ioc a (a + L) := AddCircle.equivIoc L a x
  have hy : (y.1 : AddCircle L) = x := AddCircle.coe_equivIoc (p := L) (a := a) (y := x)
  rw [← hy, periodicDispTorus_coe, AddCircle.liftIoc_coe_apply y.2]

/-- On the centered fundamental interval $(Q - L/2, Q + L/2]$, `periodicDisp L Q q = q - Q`. -/
theorem periodicDisp_eq_sub_of_mem_Ioc {L Q q : ℝ} (hL : 0 < L)
    (hq : q ∈ Ioc (Q - L / 2) (Q + L / 2)) :
    periodicDisp L Q q = q - Q := by
  symm; rw [periodicDisp_eq_iff hL]
  exact ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, 0, by simp⟩

/-- On the shifted half-open interval $(Q + L/2, Q + 3L/2]$, `periodicDisp L Q q = q - Q - L`. -/
theorem periodicDisp_eq_sub_sub_of_mem_Ioc {L Q q : ℝ} (hL : 0 < L)
    (hq : q ∈ Ioc (Q + L / 2) (Q + 3 * L / 2)) :
    periodicDisp L Q q = q - Q - L := by
  symm; rw [periodicDisp_eq_iff hL]
  exact ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, 1, by simp⟩

/-! ### Monopole, dipole, and combined single-source Green's potentials -/

/-- Monopole periodic Poisson potential
$\varphi_M(q) = \psi^{\ast}\bigl(r(q)^2/(2L) - |r(q)|/2 + L/12\bigr)$. -/
noncomputable def monopolePotential (L Q ψStar q : ℝ) : ℝ :=
  ψStar * ((periodicDisp L Q q) ^ 2 / (2 * L) - |periodicDisp L Q q| / 2 + L / 12)

/-- Dipole periodic Poisson potential
$\varphi_D(q) = p^{\ast}\bigl(r(q)/L - \frac{1}{2}\,\mathrm{sgn}\,r(q)\bigr)$. -/
noncomputable def dipolePotential (L Q pStar q : ℝ) : ℝ :=
  pStar * (periodicDisp L Q q / L - (1 / 2 : ℝ) * realSign (periodicDisp L Q q))

/-- Combined single-source periodic Poisson potential $\varphi = \varphi_M + \varphi_D$. -/
noncomputable def exactSingleSourcePotential (L Q ψStar pStar q : ℝ) : ℝ :=
  monopolePotential L Q ψStar q + dipolePotential L Q pStar q

theorem monopolePotential_def (L Q ψStar q : ℝ) :
    monopolePotential L Q ψStar q =
      ψStar * ((periodicDisp L Q q) ^ 2 / (2 * L) - |periodicDisp L Q q| / 2 + L / 12) := by rfl

theorem dipolePotential_def (L Q pStar q : ℝ) :
    dipolePotential L Q pStar q =
      pStar * (periodicDisp L Q q / L - (1 / 2 : ℝ) * realSign (periodicDisp L Q q)) := by rfl

theorem exactSingleSourcePotential_def (L Q ψStar pStar q : ℝ) :
    exactSingleSourcePotential L Q ψStar pStar q =
      monopolePotential L Q ψStar q + dipolePotential L Q pStar q := by rfl

@[simp, grind =]
theorem monopolePotential_self (L Q ψStar : ℝ) :
    monopolePotential L Q ψStar Q = ψStar * (L / 12) := by simp [monopolePotential]

@[simp, grind =]
theorem dipolePotential_self (L Q pStar : ℝ) :
    dipolePotential L Q pStar Q = 0 := by simp [dipolePotential]

@[simp, grind =]
theorem exactSingleSourcePotential_self (L Q ψStar pStar : ℝ) :
    exactSingleSourcePotential L Q ψStar pStar Q = ψStar * (L / 12) := by
  simp [exactSingleSourcePotential]

@[simp]
theorem exactSingleSourcePotential_zero_right (L Q ψStar q : ℝ) :
    exactSingleSourcePotential L Q ψStar 0 q = monopolePotential L Q ψStar q := by
  simp [exactSingleSourcePotential, dipolePotential]

@[simp]
theorem exactSingleSourcePotential_zero_left (L Q pStar q : ℝ) :
    exactSingleSourcePotential L Q 0 pStar q = dipolePotential L Q pStar q := by
  simp [exactSingleSourcePotential, monopolePotential]

theorem periodic_monopolePotential (L Q ψStar : ℝ) :
    Function.Periodic (monopolePotential L Q ψStar) L := fun q ↦ by
  simp [monopolePotential, periodic_periodicDisp L Q q]

theorem periodic_dipolePotential (L Q pStar : ℝ) :
    Function.Periodic (dipolePotential L Q pStar) L := fun q ↦ by
  simp [dipolePotential, periodic_periodicDisp L Q q]

theorem periodic_exactSingleSourcePotential (L Q ψStar pStar : ℝ) :
    Function.Periodic (exactSingleSourcePotential L Q ψStar pStar) L :=
  (periodic_monopolePotential L Q ψStar).add (periodic_dipolePotential L Q pStar)

/-- Descent of `monopolePotential L Q ψStar` to `AddCircle L`. -/
noncomputable def monopolePotentialTorus (L Q ψStar : ℝ) : AddCircle L → ℝ :=
  (periodic_monopolePotential L Q ψStar).lift

/-- Descent of `dipolePotential L Q pStar` to `AddCircle L`. -/
noncomputable def dipolePotentialTorus (L Q pStar : ℝ) : AddCircle L → ℝ :=
  (periodic_dipolePotential L Q pStar).lift

/-- Descent of `exactSingleSourcePotential L Q ψStar pStar` to `AddCircle L`. -/
noncomputable def exactSingleSourcePotentialTorus (L Q ψStar pStar : ℝ) : AddCircle L → ℝ :=
  (periodic_exactSingleSourcePotential L Q ψStar pStar).lift

@[simp, grind =]
theorem monopolePotentialTorus_coe (L Q ψStar q : ℝ) :
    monopolePotentialTorus L Q ψStar (q : AddCircle L) = monopolePotential L Q ψStar q := by rfl

@[simp, grind =]
theorem dipolePotentialTorus_coe (L Q pStar q : ℝ) :
    dipolePotentialTorus L Q pStar (q : AddCircle L) = dipolePotential L Q pStar q := by rfl

@[simp, grind =]
theorem exactSingleSourcePotentialTorus_coe (L Q ψStar pStar q : ℝ) :
    exactSingleSourcePotentialTorus L Q ψStar pStar (q : AddCircle L) =
      exactSingleSourcePotential L Q ψStar pStar q := by rfl

@[fun_prop]
theorem measurable_monopolePotential (L Q ψStar : ℝ) :
    Measurable (monopolePotential L Q ψStar) := by
  unfold monopolePotential
  fun_prop

@[fun_prop]
theorem measurable_dipolePotential (L Q pStar : ℝ) :
    Measurable (dipolePotential L Q pStar) := by
  unfold dipolePotential
  have hp := measurable_periodicDisp L Q
  exact measurable_const.mul ((hp.div_const L).sub
    (measurable_const.mul (measurable_realSign.comp hp)))

@[fun_prop]
theorem measurable_exactSingleSourcePotential (L Q ψStar pStar : ℝ) :
    Measurable (exactSingleSourcePotential L Q ψStar pStar) :=
  (measurable_monopolePotential L Q ψStar).add (measurable_dipolePotential L Q pStar)

/-- Smooth quadratic polynomial representation of `monopolePotential` on $(Q, Q + L)$: the seam at
$Q + L/2$ cancels identically across the branch cut of $r(q)$. -/
theorem monopolePotential_eq_on_Ioo {L Q ψStar q : ℝ} (hL : 0 < L)
    (hq : q ∈ Ioo Q (Q + L)) :
    monopolePotential L Q ψStar q =
      ψStar * ((q - Q) ^ 2 / (2 * L) - (q - Q) / 2 + L / 12) := by
  unfold monopolePotential
  rcases le_or_gt q (Q + L / 2) with hmid | hmid
  · rw [periodicDisp_eq_sub_of_mem_Ioc hL ⟨by linarith [hq.1], hmid⟩,
      abs_of_pos (sub_pos.mpr hq.1)]
  · rw [periodicDisp_eq_sub_sub_of_mem_Ioc hL ⟨hmid, by linarith [hq.2]⟩,
      abs_of_neg (by linarith [hq.2])]
    field_simp [hL.ne']; ring

/-- The quadratic formula for `monopolePotential` holds on the entire closed period $[Q, Q + L]$. -/
theorem monopolePotential_eq_on_Icc {L Q ψStar q : ℝ} (hL : 0 < L)
    (hq : q ∈ Icc Q (Q + L)) :
    monopolePotential L Q ψStar q =
      ψStar * ((q - Q) ^ 2 / (2 * L) - (q - Q) / 2 + L / 12) := by
  rcases eq_or_lt_of_le hq.1 with rfl | hlt1
  · simp
  · rcases eq_or_lt_of_le hq.2 with rfl | hlt2
    · rw [periodic_monopolePotential L Q ψStar Q, monopolePotential_self]
      field_simp [hL.ne']; ring
    · exact monopolePotential_eq_on_Ioo hL ⟨hlt1, hlt2⟩

/-- Smooth affine representation of `dipolePotential` on $(Q, Q + L)$: the jump of $r(q)$ and of
$\mathrm{sgn}\,r(q)$ at $Q + L/2$ cancel identically. -/
theorem dipolePotential_eq_on_Ioo {L Q pStar q : ℝ} (hL : 0 < L)
    (hq : q ∈ Ioo Q (Q + L)) :
    dipolePotential L Q pStar q = pStar * ((q - Q) / L - 1 / 2) := by
  unfold dipolePotential
  rcases le_or_gt q (Q + L / 2) with hmid | hmid
  · rw [periodicDisp_eq_sub_of_mem_Ioc hL ⟨by linarith [hq.1], hmid⟩,
      realSign_of_pos (sub_pos.mpr hq.1)]; ring
  · rw [periodicDisp_eq_sub_sub_of_mem_Ioc hL ⟨hmid, by linarith [hq.2]⟩,
      realSign_of_neg (by linarith [hq.2])]
    field_simp [hL.ne']; ring

theorem exactSingleSourcePotential_eq_on_Ioo {L Q ψStar pStar q : ℝ} (hL : 0 < L)
    (hq : q ∈ Ioo Q (Q + L)) :
    exactSingleSourcePotential L Q ψStar pStar q =
      ψStar * ((q - Q) ^ 2 / (2 * L) - (q - Q) / 2 + L / 12) +
        pStar * ((q - Q) / L - 1 / 2) := by
  rw [exactSingleSourcePotential, monopolePotential_eq_on_Ioo hL hq,
    dipolePotential_eq_on_Ioo hL hq]

/-! ### Global continuity, Lipschitz bound, $L^p$ regularity, smoothness, and zero mean -/

/-- Uniform $L^\infty$ bound for `monopolePotential`: $|\varphi_M(q)| \le |\psi^{\ast}| L / 12$. -/
theorem norm_monopolePotential_le {L : ℝ} (hL : 0 < L) (Q ψStar q : ℝ) :
    ‖monopolePotential L Q ψStar q‖ ≤ |ψStar| * (L / 12) := by
  rw [Real.norm_eq_abs, monopolePotential, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ψStar)
  set s : ℝ := |periodicDisp L Q q|
  have hs0 : 0 ≤ s := abs_nonneg _
  have hsL : s ≤ L / 2 := abs_periodicDisp_le hL Q q
  rw [(sq_abs (periodicDisp L Q q)).symm, abs_le]
  have hprod : 0 ≤ s * (L - s) := mul_nonneg hs0 (by linarith)
  have hquad_lo : -(L / 12) ≤ s ^ 2 / (2 * L) - s / 2 + L / 12 := by
    have h1 : 0 ≤ ((L / 2 - s) ^ 2 + L ^ 2 / 12) / (2 * L) := by positivity
    have h2 : s ^ 2 / (2 * L) - s / 2 + L / 12 - (-(L / 12)) =
        ((L / 2 - s) ^ 2 + L ^ 2 / 12) / (2 * L) := by field_simp [hL.ne']; ring
    linarith
  have hquad_hi : s ^ 2 / (2 * L) - s / 2 + L / 12 ≤ L / 12 := by
    have h1 : s ^ 2 / (2 * L) - s / 2 = -(s * (L - s)) / (2 * L) := by field_simp [hL.ne']; ring
    have h2 : -(s * (L - s)) / (2 * L) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hprod) (by positivity)
    linarith
  exact ⟨hquad_lo, hquad_hi⟩

/-- Uniform $L^\infty$ bound for `dipolePotential`: $|\varphi_D(q)| \le |p^{\ast}| / 2$. -/
theorem norm_dipolePotential_le {L : ℝ} (hL : 0 < L) (Q pStar q : ℝ) :
    ‖dipolePotential L Q pStar q‖ ≤ |pStar| / 2 := by
  rw [Real.norm_eq_abs, dipolePotential, abs_mul]
  have hr := periodicDisp_mem_Ioc hL Q q
  set r : ℝ := periodicDisp L Q q
  have hfactor : |r / L - (1 / 2 : ℝ) * realSign r| ≤ 1 / 2 := by
    rcases lt_trichotomy r 0 with hneg | hzero | hpos
    · rw [realSign_of_neg hneg, abs_le]
      have hlo : -1 / 2 < r / L := by rw [div_lt_div_iff₀ (by norm_num) hL]; linarith [hr.1]
      have hhi : r / L < 0 := div_neg_of_neg_of_pos hneg hL
      constructor <;> linarith
    · simp [hzero]
    · rw [realSign_of_pos hpos, abs_le]
      have hlo : 0 < r / L := div_pos hpos hL
      have hhi : r / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL (by norm_num)]; linarith [hr.2]
      constructor <;> linarith
  calc |pStar| * |r / L - (1 / 2 : ℝ) * realSign r|
      ≤ |pStar| * (1 / 2) := mul_le_mul_of_nonneg_left hfactor (abs_nonneg pStar)
    _ = |pStar| / 2 := by ring

theorem norm_exactSingleSourcePotential_le {L : ℝ} (hL : 0 < L) (Q ψStar pStar q : ℝ) :
    ‖exactSingleSourcePotential L Q ψStar pStar q‖ ≤ |ψStar| * (L / 12) + |pStar| / 2 :=
  (norm_add_le _ _).trans
    (add_le_add (norm_monopolePotential_le hL Q ψStar q) (norm_dipolePotential_le hL Q pStar q))

/-- Global continuity of `monopolePotential L Q ψStar` on $\mathbb{R}$ for $L > 0$. -/
theorem continuous_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    Continuous (monopolePotential L Q ψStar) := by
  let _ : Fact (0 < L) := ⟨hL⟩
  have hEq : monopolePotential L Q ψStar =
      AddCircle.liftIco L Q (monopolePotential L Q ψStar) ∘ ((↑) : ℝ → AddCircle L) := by
    ext q
    let y : Ico Q (Q + L) := AddCircle.equivIco L Q (q : AddCircle L)
    have hy : (y.1 : AddCircle L) = (q : AddCircle L) :=
      AddCircle.coe_equivIco (p := L) (a := Q) (y := (q : AddCircle L))
    have hlift : AddCircle.liftIco L Q (monopolePotential L Q ψStar) (q : AddCircle L) =
        monopolePotential L Q ψStar y.1 := by
      rw [← hy, AddCircle.liftIco_coe_apply y.2]
    have hper : monopolePotential L Q ψStar q = monopolePotential L Q ψStar y.1 := by
      change monopolePotentialTorus L Q ψStar (q : AddCircle L) =
        monopolePotentialTorus L Q ψStar (y.1 : AddCircle L)
      rw [hy]
    simp [Function.comp_apply, hlift, hper]
  rw [hEq]
  refine (AddCircle.liftIco_continuous (periodic_monopolePotential L Q ψStar Q).symm ?_).comp
    (AddCircle.continuous_mk' L)
  refine ContinuousOn.congr ?_ fun q hq ↦ monopolePotential_eq_on_Icc hL hq
  fun_prop

theorem continuous_monopolePotentialTorus {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    Continuous (monopolePotentialTorus L Q ψStar) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff]
  exact continuous_monopolePotential hL Q ψStar

/-- Every point $q_0 \notin Q + \mathbb{Z} L$ lies strictly inside a single shifted period
$(Q + m L, Q + (m + 1) L)$ with $m = \lfloor (q_0 - Q)/L \rfloor$. -/
theorem mem_Ioo_floor_shift {L Q q₀ : ℝ} (hL : 0 < L) (hq₀ : ∀ m : ℤ, q₀ ≠ Q + m * L) :
    q₀ ∈ Ioo (Q + ⌊(q₀ - Q) / L⌋ * L) (Q + (⌊(q₀ - Q) / L⌋ + 1 : ℤ) * L) := by
  set m : ℤ := ⌊(q₀ - Q) / L⌋
  have hle : Q + m * L ≤ q₀ := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((q₀ - Q) / L)) hL.le
    rw [div_mul_cancel₀ _ hL.ne'] at h1; linarith
  have hlt2 : q₀ < Q + (m + 1 : ℤ) * L := by
    have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((q₀ - Q) / L)) hL
    rw [div_mul_cancel₀ _ hL.ne'] at h1; push_cast; linarith
  exact ⟨lt_of_le_of_ne hle (hq₀ m).symm, hlt2⟩

/-- No point inside $(Q + m L, Q + (m + 1) L)$ belongs to the lattice $Q + \mathbb{Z} L$. -/
theorem ne_add_int_mul_of_mem_Ioo {L Q q : ℝ} (hL : 0 < L) (m : ℤ)
    (hq : q ∈ Ioo (Q + m * L) (Q + (m + 1 : ℤ) * L)) (k : ℤ) :
    q ≠ Q + k * L := by
  intro hEq; subst hEq
  have hk1 : m < k := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hL).mp (by linarith [hq.1] : (m : ℝ) * L < (k : ℝ) * L)
  have hk2 : k < m + 1 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hL).mp
      (by linarith [hq.2] : (k : ℝ) * L < ((m + 1 : ℤ) : ℝ) * L)
  omega

private lemma monopolePotential_eq_on_shifted_Icc {L Q ψStar q : ℝ} (hL : 0 < L) (m : ℤ)
    (hq : q ∈ Icc (Q + m * L) (Q + (m + 1 : ℤ) * L)) :
    monopolePotential L Q ψStar q =
      ψStar * ((q - (Q + m * L)) ^ 2 / (2 * L) - (q - (Q + m * L)) / 2 + L / 12) := by
  have hq' : q - m * L ∈ Icc Q (Q + L) := by
    push_cast at hq; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  rw [← (periodic_monopolePotential L Q ψStar).sub_int_mul_eq m,
    monopolePotential_eq_on_Icc hL hq']
  congr 3 <;> ring

private lemma dipolePotential_eq_on_shifted_Ioo {L Q pStar q : ℝ} (hL : 0 < L) (m : ℤ)
    (hq : q ∈ Ioo (Q + m * L) (Q + (m + 1 : ℤ) * L)) :
    dipolePotential L Q pStar q = pStar * ((q - (Q + m * L)) / L - 1 / 2) := by
  have hq' : q - m * L ∈ Ioo Q (Q + L) := by
    push_cast at hq; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  rw [← (periodic_dipolePotential L Q pStar).sub_int_mul_eq m, dipolePotential_eq_on_Ioo hL hq']
  congr 3; ring

/-- Right derivative of `monopolePotential` at every point $x \in \mathbb{R}$, bounded in norm by
$|\psi^{\ast}|/2$. -/
private lemma exists_hasDerivWithinAt_Ici_monopolePotential {L : ℝ} (hL : 0 < L)
    (Q ψStar x : ℝ) :
    ∃ d : ℝ, HasDerivWithinAt (monopolePotential L Q ψStar) d (Ici x) x ∧
      ‖d‖ ≤ |ψStar| / 2 := by
  set m : ℤ := ⌊(x - Q) / L⌋
  have hx_lo : Q + m * L ≤ x := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((x - Q) / L)) hL.le
    rw [div_mul_cancel₀ _ hL.ne'] at h1; linarith
  have hx_hi : x < Q + (m + 1 : ℤ) * L := by
    have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((x - Q) / L)) hL
    rw [div_mul_cancel₀ _ hL.ne'] at h1; push_cast; linarith
  set P : ℝ → ℝ := fun q ↦
    ψStar * ((q - (Q + m * L)) ^ 2 / (2 * L) - (q - (Q + m * L)) / 2 + L / 12)
  set d : ℝ := ψStar * ((x - (Q + m * L)) / L - 1 / 2)
  refine ⟨d, ?_, ?_⟩
  · have hPderiv : HasDerivAt P d x := by
      dsimp [P, d]
      have hsub : HasDerivAt (fun q ↦ q - (Q + m * L)) 1 x :=
        (hasDerivAt_id x).sub_const (Q + m * L)
      have hcomb := (((hsub.pow 2).div_const (2 * L)).sub (hsub.div_const 2)).add_const (L / 12)
        |>.const_mul ψStar
      convert hcomb using 1
      field_simp [hL.ne']; ring
    have hev : monopolePotential L Q ψStar =ᶠ[nhdsWithin x (Ici x)] P := by
      filter_upwards [Ico_mem_nhdsGE hx_hi] with q hq
      exact monopolePotential_eq_on_shifted_Icc hL m ⟨hx_lo.trans hq.1, hq.2.le⟩
    exact hPderiv.hasDerivWithinAt.congr_of_eventuallyEq hev
      (monopolePotential_eq_on_shifted_Icc hL m ⟨hx_lo, hx_hi.le⟩)
  · rw [Real.norm_eq_abs]; dsimp [d]; rw [abs_mul]
    have h0 : 0 ≤ (x - (Q + m * L)) / L := div_nonneg (sub_nonneg.mpr hx_lo) hL.le
    have h1 : (x - (Q + m * L)) / L < 1 := by rw [div_lt_one hL]; push_cast at hx_hi; linarith
    have habs : |(x - (Q + m * L)) / L - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |ψStar| * |(x - (Q + m * L)) / L - 1 / 2|
        ≤ |ψStar| * (1 / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg ψStar)
      _ = |ψStar| / 2 := by ring

/-- Sharp Lipschitz continuity of `monopolePotential L Q ψStar` on $\mathbb{R}$ with Lipschitz
constant $|\psi^{\ast}| / 2$. -/
theorem lipschitzWith_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    LipschitzWith (Real.toNNReal (|ψStar| / 2)) (monopolePotential L Q ψStar) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal (|ψStar| / 2) (by positivity)]
  choose d hd hbound using exists_hasDerivWithinAt_Ici_monopolePotential hL Q ψStar
  rcases le_total x y with hxy | hyx
  · have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := monopolePotential L Q ψStar) (f' := d) (C := |ψStar| / 2) (a := x) (b := y)
      (continuous_monopolePotential hL Q ψStar).continuousOn
      (fun z _ ↦ hd z) (fun z _ ↦ hbound z) y ⟨hxy, le_rfl⟩
    rw [dist_comm x y, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
    simpa [Real.norm_eq_abs, abs_sub_comm] using hseg
  · have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := monopolePotential L Q ψStar) (f' := d) (C := |ψStar| / 2) (a := y) (b := x)
      (continuous_monopolePotential hL Q ψStar).continuousOn
      (fun z _ ↦ hd z) (fun z _ ↦ hbound z) x ⟨hyx, le_rfl⟩
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    simpa [Real.norm_eq_abs] using hseg

/-- Smoothness of `monopolePotential` at every point off the particle lattice $Q + \mathbb{Z} L$. -/
theorem contDiffAt_monopolePotential {L Q ψStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    ContDiffAt ℝ ∞ (monopolePotential L Q ψStar) q := by
  set m : ℤ := ⌊(q - Q) / L⌋
  have hmem := mem_Ioo_floor_shift hL hq
  have hev : monopolePotential L Q ψStar =ᶠ[nhds q] fun x ↦
      ψStar * ((x - (Q + m * L)) ^ 2 / (2 * L) - (x - (Q + m * L)) / 2 + L / 12) := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
    exact monopolePotential_eq_on_shifted_Icc hL m (Ioo_subset_Icc_self hx)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  fun_prop

/-- Smoothness of `dipolePotential` at every point off the particle lattice $Q + \mathbb{Z} L$. -/
theorem contDiffAt_dipolePotential {L Q pStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    ContDiffAt ℝ ∞ (dipolePotential L Q pStar) q := by
  set m : ℤ := ⌊(q - Q) / L⌋
  have hmem := mem_Ioo_floor_shift hL hq
  have hev : dipolePotential L Q pStar =ᶠ[nhds q] fun x ↦
      pStar * ((x - (Q + m * L)) / L - 1 / 2) := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
    exact dipolePotential_eq_on_shifted_Ioo hL m hx
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  fun_prop

/-- Smoothness of `exactSingleSourcePotential` off the particle lattice $Q + \mathbb{Z} L$. -/
theorem contDiffAt_exactSingleSourcePotential {L Q ψStar pStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    ContDiffAt ℝ ∞ (exactSingleSourcePotential L Q ψStar pStar) q :=
  (contDiffAt_monopolePotential hL hq).add (contDiffAt_dipolePotential hL hq)

/-- Exact first derivative of `monopolePotential` off $Q + \mathbb{Z} L$:
$\varphi_M'(q) = \varphi_D(q)$ (with the same weight $\psi^{\ast}$). -/
theorem hasDerivAt_monopolePotential {L Q ψStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    HasDerivAt (monopolePotential L Q ψStar) (dipolePotential L Q ψStar q) q := by
  set m : ℤ := ⌊(q - Q) / L⌋
  have hmem := mem_Ioo_floor_shift hL hq
  have hev : monopolePotential L Q ψStar =ᶠ[nhds q] fun x ↦
      ψStar * ((x - (Q + m * L)) ^ 2 / (2 * L) - (x - (Q + m * L)) / 2 + L / 12) := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
    exact monopolePotential_eq_on_shifted_Icc hL m (Ioo_subset_Icc_self hx)
  rw [dipolePotential_eq_on_shifted_Ioo hL m hmem]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsub : HasDerivAt (fun x ↦ x - (Q + m * L)) 1 q :=
    (hasDerivAt_id q).sub_const (Q + m * L)
  have hcomb := (((hsub.pow 2).div_const (2 * L)).sub (hsub.div_const 2)).add_const (L / 12)
    |>.const_mul ψStar
  convert hcomb using 1
  field_simp [hL.ne']; ring

theorem deriv_monopolePotential {L Q ψStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    deriv (monopolePotential L Q ψStar) q = dipolePotential L Q ψStar q :=
  (hasDerivAt_monopolePotential hL hq).deriv

/-- Exact first derivative of `dipolePotential` off $Q + \mathbb{Z} L$:
$\varphi_D'(q) = p^{\ast} / L$. -/
theorem hasDerivAt_dipolePotential {L Q pStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    HasDerivAt (dipolePotential L Q pStar) (pStar / L) q := by
  set m : ℤ := ⌊(q - Q) / L⌋
  have hmem := mem_Ioo_floor_shift hL hq
  have hev : dipolePotential L Q pStar =ᶠ[nhds q] fun x ↦
      pStar * ((x - (Q + m * L)) / L - 1 / 2) := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
    exact dipolePotential_eq_on_shifted_Ioo hL m hx
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsub : HasDerivAt (fun x ↦ x - (Q + m * L)) 1 q :=
    (hasDerivAt_id q).sub_const (Q + m * L)
  have hcomb := ((hsub.div_const L).sub_const (1 / 2 : ℝ)).const_mul pStar
  convert hcomb using 1; ring

theorem deriv_dipolePotential {L Q pStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    deriv (dipolePotential L Q pStar) q = pStar / L :=
  (hasDerivAt_dipolePotential hL hq).deriv

theorem hasDerivAt_exactSingleSourcePotential {L Q ψStar pStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    HasDerivAt (exactSingleSourcePotential L Q ψStar pStar)
      (dipolePotential L Q ψStar q + pStar / L) q :=
  (hasDerivAt_monopolePotential hL hq).add (hasDerivAt_dipolePotential hL hq)

theorem deriv_exactSingleSourcePotential {L Q ψStar pStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    deriv (exactSingleSourcePotential L Q ψStar pStar) q =
      dipolePotential L Q ψStar q + pStar / L :=
  (hasDerivAt_exactSingleSourcePotential hL hq).deriv

/-- Exact second derivative of `exactSingleSourcePotential` off $Q + \mathbb{Z} L$:
$\varphi''(q) = \psi^{\ast} / L$ (so $-\varphi''(q) = -n_0$ under neutrality
$n_0 L = \psi^{\ast}$). -/
theorem iteratedDeriv_two_exactSingleSourcePotential {L Q ψStar pStar q : ℝ} (hL : 0 < L)
    (hq : ∀ m : ℤ, q ≠ Q + m * L) :
    iteratedDeriv 2 (exactSingleSourcePotential L Q ψStar pStar) q = ψStar / L := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  set m : ℤ := ⌊(q - Q) / L⌋
  have hmem := mem_Ioo_floor_shift hL hq
  have hev : deriv (exactSingleSourcePotential L Q ψStar pStar) =ᶠ[nhds q]
      fun x ↦ dipolePotential L Q ψStar x + pStar / L := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
    exact deriv_exactSingleSourcePotential hL (ne_add_int_mul_of_mem_Ioo hL m hx)
  have hd : HasDerivAt (fun x ↦ dipolePotential L Q ψStar x + pStar / L) (ψStar / L) q := by
    simpa using (hasDerivAt_dipolePotential hL hq (pStar := ψStar)).add_const (pStar / L)
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- Membership of `monopolePotential` in $L^p((0, L])$ for every $p \in [0, \infty]$. -/
theorem memLp_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) (p : ℝ≥0∞) :
    MemLp (monopolePotential L Q ψStar) p (volume.restrict (Ioc 0 L)) :=
  MemLp.of_bound (measurable_monopolePotential L Q ψStar).aestronglyMeasurable
    (|ψStar| * (L / 12)) (Eventually.of_forall (norm_monopolePotential_le hL Q ψStar))

theorem memLp_two_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    MemLp (monopolePotential L Q ψStar) 2 (volume.restrict (Ioc 0 L)) :=
  memLp_monopolePotential hL Q ψStar 2

theorem memLp_top_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    MemLp (monopolePotential L Q ψStar) ∞ (volume.restrict (Ioc 0 L)) :=
  memLp_monopolePotential hL Q ψStar ∞

/-- Membership of `dipolePotential` in $L^p((0, L])$ for every $p \in [0, \infty]$. -/
theorem memLp_dipolePotential {L : ℝ} (hL : 0 < L) (Q pStar : ℝ) (p : ℝ≥0∞) :
    MemLp (dipolePotential L Q pStar) p (volume.restrict (Ioc 0 L)) :=
  MemLp.of_bound (measurable_dipolePotential L Q pStar).aestronglyMeasurable
    (|pStar| / 2) (Eventually.of_forall (norm_dipolePotential_le hL Q pStar))

theorem memLp_two_dipolePotential {L : ℝ} (hL : 0 < L) (Q pStar : ℝ) :
    MemLp (dipolePotential L Q pStar) 2 (volume.restrict (Ioc 0 L)) :=
  memLp_dipolePotential hL Q pStar 2

theorem memLp_top_dipolePotential {L : ℝ} (hL : 0 < L) (Q pStar : ℝ) :
    MemLp (dipolePotential L Q pStar) ∞ (volume.restrict (Ioc 0 L)) :=
  memLp_dipolePotential hL Q pStar ∞

/-- Membership of `exactSingleSourcePotential` in $L^p((0, L])$ for every $p \in [0, \infty]$. -/
theorem memLp_exactSingleSourcePotential {L : ℝ} (hL : 0 < L) (Q ψStar pStar : ℝ) (p : ℝ≥0∞) :
    MemLp (exactSingleSourcePotential L Q ψStar pStar) p (volume.restrict (Ioc 0 L)) :=
  (memLp_monopolePotential hL Q ψStar p).add (memLp_dipolePotential hL Q pStar p)

theorem memLp_two_exactSingleSourcePotential {L : ℝ} (hL : 0 < L) (Q ψStar pStar : ℝ) :
    MemLp (exactSingleSourcePotential L Q ψStar pStar) 2 (volume.restrict (Ioc 0 L)) :=
  memLp_exactSingleSourcePotential hL Q ψStar pStar 2

theorem memLp_top_exactSingleSourcePotential {L : ℝ} (hL : 0 < L) (Q ψStar pStar : ℝ) :
    MemLp (exactSingleSourcePotential L Q ψStar pStar) ∞ (volume.restrict (Ioc 0 L)) :=
  memLp_exactSingleSourcePotential hL Q ψStar pStar ∞

/-- Membership of the torus potential `exactSingleSourcePotentialTorus` in $L^p(\mathbb{T})$. -/
theorem memLp_exactSingleSourcePotentialTorus (L : ℝ) [hL : Fact (0 < L)]
    (Q ψStar pStar : ℝ) (p : ℝ≥0∞) :
    MemLp (exactSingleSourcePotentialTorus L Q ψStar pStar) p (volume : Measure (AddCircle L)) := by
  have hEq : exactSingleSourcePotentialTorus L Q ψStar pStar =
      (Ioc 0 (0 + L)).domRestrict (exactSingleSourcePotential L Q ψStar pStar) ∘
        AddCircle.equivIoc L 0 := by
    ext x
    let y : Ioc 0 (0 + L) := AddCircle.equivIoc L 0 x
    have hy : (y.1 : AddCircle L) = x := AddCircle.coe_equivIoc (p := L) (a := 0) (y := x)
    simp only [Function.comp_apply, Set.domRestrict_apply]
    change exactSingleSourcePotentialTorus L Q ψStar pStar x =
      exactSingleSourcePotential L Q ψStar pStar y.1
    rw [← hy, exactSingleSourcePotentialTorus_coe]
  rw [hEq]
  have hLp : MemLp (exactSingleSourcePotential L Q ψStar pStar) p
      (volume.restrict (Ioc 0 (0 + L))) := by
    simpa [zero_add] using memLp_exactSingleSourcePotential hL.out Q ψStar pStar p
  exact hLp.comp_measurePreserving
    ((measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc L))

theorem intervalIntegrable_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar a b : ℝ) :
    IntervalIntegrable (monopolePotential L Q ψStar) volume a b :=
  (continuous_monopolePotential hL Q ψStar).intervalIntegrable a b

theorem intervalIntegrable_dipolePotential {L : ℝ} (hL : 0 < L) (Q pStar a b : ℝ) :
    IntervalIntegrable (dipolePotential L Q pStar) volume a b := by
  refine (periodic_dipolePotential L Q pStar).intervalIntegrable₀ hL.ne' ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  exact (memLp_dipolePotential hL Q pStar 1).integrable le_rfl

theorem intervalIntegrable_exactSingleSourcePotential {L : ℝ} (hL : 0 < L)
    (Q ψStar pStar a b : ℝ) :
    IntervalIntegrable (exactSingleSourcePotential L Q ψStar pStar) volume a b :=
  (intervalIntegrable_monopolePotential hL Q ψStar a b).add
    (intervalIntegrable_dipolePotential hL Q pStar a b)

/-- Zero-mean property of `monopolePotential` over $[0, L]$. -/
theorem integral_monopolePotential_eq_zero {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    ∫ q in (0 : ℝ)..L, monopolePotential L Q ψStar q = 0 := by
  have hshift := (periodic_monopolePotential L Q ψStar).intervalIntegral_add_eq 0 Q
  rw [zero_add] at hshift
  rw [hshift]
  have hcongr : ∫ q in Q..(Q + L), monopolePotential L Q ψStar q =
      ∫ q in Q..(Q + L), ψStar * ((q - Q) ^ 2 / (2 * L) - (q - Q) / 2 + L / 12) := by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [uIcc_of_le (by linarith)] at hq
    exact monopolePotential_eq_on_Icc hL hq
  rw [hcongr]
  set F : ℝ → ℝ := fun q ↦
    ψStar * ((q - Q) ^ 3 / (6 * L) - (q - Q) ^ 2 / 4 + (L / 12) * (q - Q))
  have hF : ∀ q ∈ uIcc Q (Q + L),
      HasDerivAt F (ψStar * ((q - Q) ^ 2 / (2 * L) - (q - Q) / 2 + L / 12)) q := by
    intro q _
    dsimp [F]
    have hsub : HasDerivAt (fun x ↦ x - Q) 1 q := (hasDerivAt_id q).sub_const Q
    have h1 := ((hsub.pow 3).div_const (6 * L)).sub ((hsub.pow 2).div_const 4)
    have h2 := (h1.add (hsub.const_mul (L / 12))).const_mul ψStar
    convert h2 using 1
    field_simp [hL.ne']; ring
  have hint : IntervalIntegrable
      (fun x ↦ ψStar * ((x - Q) ^ 2 / (2 * L) - (x - Q) / 2 + L / 12)) volume Q (Q + L) :=
    (by fun_prop : Continuous _).intervalIntegrable Q (Q + L)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F]; field_simp [hL.ne']; ring

/-- Zero-mean property of `dipolePotential` over $[0, L]$. -/
theorem integral_dipolePotential_eq_zero {L : ℝ} (hL : 0 < L) (Q pStar : ℝ) :
    ∫ q in (0 : ℝ)..L, dipolePotential L Q pStar q = 0 := by
  have hshift := (periodic_dipolePotential L Q pStar).intervalIntegral_add_eq 0 Q
  rw [zero_add] at hshift
  rw [hshift]
  have hae : ∀ᵐ q ∂volume, q ∈ uIoc Q (Q + L) →
      dipolePotential L Q pStar q = pStar * ((q - Q) / L - 1 / 2) := by
    have hne : ∀ᵐ q ∂volume, q ≠ Q + L := by simp [ae_iff]
    filter_upwards [hne] with q hne' hq
    rw [uIoc_of_le (by linarith)] at hq
    exact dipolePotential_eq_on_Ioo hL ⟨hq.1, lt_of_le_of_ne hq.2 hne'⟩
  rw [intervalIntegral.integral_congr_ae hae]
  set G : ℝ → ℝ := fun q ↦ pStar * ((q - Q) ^ 2 / (2 * L) - (q - Q) / 2)
  have hG : ∀ q ∈ uIcc Q (Q + L), HasDerivAt G (pStar * ((q - Q) / L - 1 / 2)) q := by
    intro q _
    dsimp [G]
    have hsub : HasDerivAt (fun x ↦ x - Q) 1 q := (hasDerivAt_id q).sub_const Q
    have hcomb := (((hsub.pow 2).div_const (2 * L)).sub (hsub.div_const 2)).const_mul pStar
    convert hcomb using 1
    field_simp [hL.ne']; ring
  have hint : IntervalIntegrable (fun x ↦ pStar * ((x - Q) / L - 1 / 2)) volume Q (Q + L) :=
    (by fun_prop : Continuous _).intervalIntegrable Q (Q + L)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  dsimp [G]; field_simp [hL.ne']; ring

/-- Zero-mean property of `exactSingleSourcePotential` over $[0, L]$. -/
theorem integral_exactSingleSourcePotential_eq_zero {L : ℝ} (hL : 0 < L)
    (Q ψStar pStar : ℝ) :
    ∫ q in (0 : ℝ)..L, exactSingleSourcePotential L Q ψStar pStar q = 0 := by
  unfold exactSingleSourcePotential
  rw [intervalIntegral.integral_add (intervalIntegrable_monopolePotential hL Q ψStar 0 L)
    (intervalIntegrable_dipolePotential hL Q pStar 0 L),
    integral_monopolePotential_eq_zero hL Q ψStar,
    integral_dipolePotential_eq_zero hL Q pStar, add_zero]

/-! ### Guarded and total interface jump relations -/

/-- Guarded interface jump relation $[g]_Q = J$: both one-sided limits $g(Q^+)$ and $g(Q^-)$ exist
and satisfy $g(Q^+) - g(Q^-) = J$. -/
def HasJumpAt (g : ℝ → ℝ) (Q J : ℝ) : Prop :=
  ∃ gPlus gMinus : ℝ,
    Tendsto g (nhdsWithin Q (Ioi Q)) (nhds gPlus) ∧
    Tendsto g (nhdsWithin Q (Iio Q)) (nhds gMinus) ∧
    gPlus - gMinus = J

theorem hasJumpAt_def (g : ℝ → ℝ) (Q J : ℝ) :
    HasJumpAt g Q J ↔
      ∃ gPlus gMinus : ℝ,
        Tendsto g (nhdsWithin Q (Ioi Q)) (nhds gPlus) ∧
        Tendsto g (nhdsWithin Q (Iio Q)) (nhds gMinus) ∧
        gPlus - gMinus = J := Iff.rfl

/-- Total interface jump operator $[g]_Q = g(Q^+) - g(Q^-)$, guarded via `HasJumpAt.jumpAt_eq`. -/
noncomputable def jumpAt (g : ℝ → ℝ) (Q : ℝ) : ℝ :=
  limUnder (nhdsWithin Q (Ioi Q)) g - limUnder (nhdsWithin Q (Iio Q)) g

theorem jumpAt_def (g : ℝ → ℝ) (Q : ℝ) :
    jumpAt g Q = limUnder (nhdsWithin Q (Ioi Q)) g - limUnder (nhdsWithin Q (Iio Q)) g := by rfl

theorem HasJumpAt.jumpAt_eq {g : ℝ → ℝ} {Q J : ℝ} (h : HasJumpAt g Q J) :
    jumpAt g Q = J := by
  rcases h with ⟨gPlus, gMinus, hPlus, hMinus, hsub⟩
  rw [jumpAt, hPlus.limUnder_eq, hMinus.limUnder_eq, hsub]

theorem HasJumpAt.unique {g : ℝ → ℝ} {Q J₁ J₂ : ℝ}
    (h₁ : HasJumpAt g Q J₁) (h₂ : HasJumpAt g Q J₂) : J₁ = J₂ := by
  rw [← h₁.jumpAt_eq, h₂.jumpAt_eq]

theorem hasJumpAt_zero_of_continuousAt {g : ℝ → ℝ} {Q : ℝ} (hg : ContinuousAt g Q) :
    HasJumpAt g Q 0 :=
  ⟨g Q, g Q, hg.continuousWithinAt, hg.continuousWithinAt, sub_self _⟩

theorem hasJumpAt_zero_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (Q : ℝ) :
    HasJumpAt g Q 0 :=
  hasJumpAt_zero_of_continuousAt hg.continuousAt

theorem jumpAt_eq_zero_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (Q : ℝ) :
    jumpAt g Q = 0 :=
  (hasJumpAt_zero_of_continuous hg Q).jumpAt_eq

theorem HasJumpAt.add {g₁ g₂ : ℝ → ℝ} {Q J₁ J₂ : ℝ}
    (h₁ : HasJumpAt g₁ Q J₁) (h₂ : HasJumpAt g₂ Q J₂) :
    HasJumpAt (fun q ↦ g₁ q + g₂ q) Q (J₁ + J₂) := by
  rcases h₁ with ⟨p₁, m₁, hp₁, hm₁, rfl⟩
  rcases h₂ with ⟨p₂, m₂, hp₂, hm₂, rfl⟩
  exact ⟨p₁ + p₂, m₁ + m₂, hp₁.add hp₂, hm₁.add hm₂, by ring⟩

theorem HasJumpAt.congr_off_point {g₁ g₂ : ℝ → ℝ} {Q J : ℝ} (h : HasJumpAt g₁ Q J)
    (hPlus : g₁ =ᶠ[nhdsWithin Q (Ioi Q)] g₂) (hMinus : g₁ =ᶠ[nhdsWithin Q (Iio Q)] g₂) :
    HasJumpAt g₂ Q J := by
  rcases h with ⟨p, m, hp, hm, hsub⟩
  exact ⟨p, m, hp.congr' hPlus, hm.congr' hMinus, hsub⟩

/-- `monopolePotential` has zero value jump across $Q$. -/
theorem hasJumpAt_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    HasJumpAt (monopolePotential L Q ψStar) Q 0 :=
  hasJumpAt_zero_of_continuous (continuous_monopolePotential hL Q ψStar) Q

/-- `dipolePotential` has value jump $[\varphi_D]_Q = -p^{\ast}$ across $Q$. -/
theorem hasJumpAt_dipolePotential {L : ℝ} (hL : 0 < L) (Q pStar : ℝ) :
    HasJumpAt (dipolePotential L Q pStar) Q (-pStar) := by
  refine ⟨-pStar / 2, pStar / 2, ?_, ?_, by ring⟩
  · have hev : (fun q ↦ pStar * ((q - Q) / L - 1 / 2)) =ᶠ[nhdsWithin Q (Ioi Q)]
        dipolePotential L Q pStar := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right Q hL)] with q hq
      exact (dipolePotential_eq_on_Ioo hL hq).symm
    have hcont : Continuous (fun q ↦ pStar * ((q - Q) / L - 1 / 2)) := by fun_prop
    have hval : pStar * ((Q - Q) / L - 1 / 2) = -pStar / 2 := by ring
    have ht : Tendsto (fun q ↦ pStar * ((q - Q) / L - 1 / 2)) (nhdsWithin Q (Ioi Q))
        (nhds (-pStar / 2)) := hval ▸ hcont.continuousAt.continuousWithinAt
    exact ht.congr' hev
  · have hev : (fun q ↦ pStar * ((q - Q) / L + 1 / 2)) =ᶠ[nhdsWithin Q (Iio Q)]
        dipolePotential L Q pStar := by
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self Q hL)] with q hq
      have hq' : q ∈ Ioo (Q + (-1 : ℤ) * L) (Q + ((-1 : ℤ) + 1 : ℤ) * L) := by
        push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      rw [dipolePotential_eq_on_shifted_Ioo hL (-1) hq']
      push_cast; field_simp [hL.ne']; ring
    have hcont : Continuous (fun q ↦ pStar * ((q - Q) / L + 1 / 2)) := by fun_prop
    have hval : pStar * ((Q - Q) / L + 1 / 2) = pStar / 2 := by ring
    have ht : Tendsto (fun q ↦ pStar * ((q - Q) / L + 1 / 2)) (nhdsWithin Q (Iio Q))
        (nhds (pStar / 2)) := hval ▸ hcont.continuousAt.continuousWithinAt
    exact ht.congr' hev

/-- `deriv (monopolePotential L Q ψStar)` has jump $[\varphi_M']_Q = -\psi^{\ast}$ across $Q$. -/
theorem hasJumpAt_deriv_monopolePotential {L : ℝ} (hL : 0 < L) (Q ψStar : ℝ) :
    HasJumpAt (deriv (monopolePotential L Q ψStar)) Q (-ψStar) := by
  refine (hasJumpAt_dipolePotential hL Q ψStar).congr_off_point ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right Q hL)] with q hq
    have hq0 : q ∈ Ioo (Q + (0 : ℤ) * L) (Q + ((0 : ℤ) + 1 : ℤ) * L) := by
      push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    exact (deriv_monopolePotential hL (ne_add_int_mul_of_mem_Ioo hL 0 hq0)).symm
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self Q hL)] with q hq
    have hq1 : q ∈ Ioo (Q + (-1 : ℤ) * L) (Q + ((-1 : ℤ) + 1 : ℤ) * L) := by
      push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    exact (deriv_monopolePotential hL (ne_add_int_mul_of_mem_Ioo hL (-1) hq1)).symm

/-- `deriv (dipolePotential L Q pStar)` has zero jump across $Q$. -/
theorem hasJumpAt_deriv_dipolePotential {L : ℝ} (hL : 0 < L) (Q pStar : ℝ) :
    HasJumpAt (deriv (dipolePotential L Q pStar)) Q 0 := by
  refine (hasJumpAt_zero_of_continuous (continuous_const (y := pStar / L)) Q).congr_off_point ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right Q hL)] with q hq
    have hq0 : q ∈ Ioo (Q + (0 : ℤ) * L) (Q + ((0 : ℤ) + 1 : ℤ) * L) := by
      push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    exact (deriv_dipolePotential hL (ne_add_int_mul_of_mem_Ioo hL 0 hq0)).symm
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self Q hL)] with q hq
    have hq1 : q ∈ Ioo (Q + (-1 : ℤ) * L) (Q + ((-1 : ℤ) + 1 : ℤ) * L) := by
      push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    exact (deriv_dipolePotential hL (ne_add_int_mul_of_mem_Ioo hL (-1) hq1)).symm

/-- Interface value jump of the exact single-source potential: $[\varphi]_Q = -p^{\ast}$. -/
theorem hasJumpAt_exactSingleSourcePotential {L : ℝ} (hL : 0 < L) (Q ψStar pStar : ℝ) :
    HasJumpAt (exactSingleSourcePotential L Q ψStar pStar) Q (-pStar) := by
  have h := (hasJumpAt_monopolePotential hL Q ψStar).add (hasJumpAt_dipolePotential hL Q pStar)
  rw [zero_add] at h
  exact h

@[simp, grind =]
theorem jumpAt_exactSingleSourcePotential {L : ℝ} (hL : 0 < L) (Q ψStar pStar : ℝ) :
    jumpAt (exactSingleSourcePotential L Q ψStar pStar) Q = -pStar :=
  (hasJumpAt_exactSingleSourcePotential hL Q ψStar pStar).jumpAt_eq

/-- Interface derivative jump of `exactSingleSourcePotential`: $[\varphi']_Q = -\psi^{\ast}$. -/
theorem hasJumpAt_deriv_exactSingleSourcePotential {L : ℝ} (hL : 0 < L) (Q ψStar pStar : ℝ) :
    HasJumpAt (deriv (exactSingleSourcePotential L Q ψStar pStar)) Q (-ψStar) := by
  have hsum : HasJumpAt (fun q ↦ dipolePotential L Q ψStar q + pStar / L) Q (-ψStar) := by
    have h := (hasJumpAt_dipolePotential hL Q ψStar).add
      (hasJumpAt_zero_of_continuous (continuous_const (y := pStar / L)) Q)
    rw [add_zero] at h
    exact h
  refine hsum.congr_off_point ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right Q hL)] with q hq
    have hq0 : q ∈ Ioo (Q + (0 : ℤ) * L) (Q + ((0 : ℤ) + 1 : ℤ) * L) := by
      push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    exact (deriv_exactSingleSourcePotential hL (ne_add_int_mul_of_mem_Ioo hL 0 hq0)).symm
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self Q hL)] with q hq
    have hq1 : q ∈ Ioo (Q + (-1 : ℤ) * L) (Q + ((-1 : ℤ) + 1 : ℤ) * L) := by
      push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    exact (deriv_exactSingleSourcePotential hL (ne_add_int_mul_of_mem_Ioo hL (-1) hq1)).symm

@[simp, grind =]
theorem jumpAt_deriv_exactSingleSourcePotential {L : ℝ} (hL : 0 < L) (Q ψStar pStar : ℝ) :
    jumpAt (deriv (exactSingleSourcePotential L Q ψStar pStar)) Q = -ψStar :=
  (hasJumpAt_deriv_exactSingleSourcePotential hL Q ψStar pStar).jumpAt_eq

end Papers.arxiv_2605_21794
