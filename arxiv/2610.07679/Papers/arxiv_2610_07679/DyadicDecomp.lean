module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.ValleePoussin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2610_07679.Defs

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convolution.Young

/-!
# Dyadic Grids and de la Vallée Poussin Decomposition on $\mathbb{T}^d$

Formalization of dyadic cell partitions, conditional expectation projections, dyadic de la
Vallée Poussin operators, cellwise oscillation estimates, and hyperbolic-cross active-simplex
geometry on $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$:

1. **Dyadic grids and conditional expectations**: 1D cells `dyadicInterval`, index map
   `dyadicIndex1`, multivariate boxes `dyadicBox` and index `dyadicIndex`, cardinality
   `card_dyadicBoxes`, Haar measure `haarTorus1_dyadicInterval` / `haarTorus_dyadicBox`, and
   commuting conditional expectations `dyadicCondExp1` / `dyadicCondExp`.
2. **Dyadic de la Vallée Poussin operators**: frequency bands `dyadicFreqSet1` / `dyadicFreqSet`,
   kernels `dyadicDlvpKernel` / `dyadicDlvpKernelMulti`, operators `dyadicPsiFun` / `dyadicPsi`,
   reproduction (`sum_dyadicPsi_eq`), spectral localization and Bernstein derivative bounds
   (`dyadicPsi_mem_trigPolySpace`, `norm_deriv_dyadicPsiFun_le`, `norm_deriv_dyadicPsi_le`), and
   $L^p$ / uniform stability with $A = 6$ (`eLpNorm_dyadicPsiFun_le`, `norm_dyadicPsi_le`).
3. **Cellwise oscillation and active simplex**: cellwise oscillation
   `norm_dyadicPsi_sub_le_of_same_box`, simplex containment
   `sum_lt_of_inter_hyperbolicCross_nonempty`, vanishing `dyadicPsi_eq_zero_of_sum_ge`, active
   simplex `activeSimplex`, boundary `simplexBoundary`, decomposition
   `sum_activeSimplex_dyadicPsi_eq`, and dominating boundary index `exists_mem_simplexBoundary_ge`.

## Main declarations

- `dyadicInterval`, `dyadicIndex1`, `mem_dyadicInterval_iff_dyadicIndex1_eq`,
  `measurable_dyadicIndex1`, `haarTorus1_dyadicInterval`, `haarTorus1_real_dyadicInterval`,
  `dyadicIndex1_refine`, `abs_equivIco_sub_le_of_same_dyadicInterval`.
- `dyadicBox`, `dyadicIndex`, `mem_dyadicBox_iff_dyadicIndex_eq`, `measurable_dyadicIndex`,
  `card_dyadicBoxes`, `haarTorus_dyadicBox`, `dyadicCondExp1`, `dyadicCondExp`,
  `dyadicCondExp1_comp`, `dyadicCondExp_comp`.
- `dyadicFreqSet1`, `mem_dyadicFreqSet1_zero`, `mem_dyadicFreqSet1_pos`,
  `dyadicWeight_eq_zero_of_not_mem`, `dyadicDlvpKernel`, `fourierCoeff_dyadicDlvpKernel`,
  `integral_norm_dyadicDlvpKernel_le_six`, `dyadicDlvpKernel_eq_sum`, `dyadicFreqSet`,
  `dyadicDlvpKernelMulti`, `dyadicPsiFun`, `dyadicPsi`, `le_two_pow_clog`,
  `two_pow_clog_sub_one_lt`.
- `sum_dyadicPsi_eq`, `dyadicPsi_mem_trigPolySpace`, `dyadicPsiFun_exists_mem_trigPolySpace`,
  `norm_deriv_dyadicPsiFun_le`, `norm_deriv_dyadicPsi_le`, `eLpNorm_dyadicPsiFun_le`,
  `norm_dyadicPsi_le`.
- `norm_dyadicPsi_sub_le_of_same_box`, `sum_lt_of_inter_hyperbolicCross_nonempty`,
  `dyadicPsi_eq_zero_of_sum_ge`, `activeSimplex`, `simplexBoundary`,
  `sum_activeSimplex_dyadicPsi_eq`, `exists_mem_simplexBoundary_ge`.

## Source correspondence

Section 7 of `Uniform_discretization_version2.tex` (`arXiv:2610.07679`, lines 2013–2234):
- Equations `\label{7-1a}`, `\label{7-2-b}`, `\label{7-3}`: `dyadicCondExp1_comp`,
  `card_dyadicBoxes`, `haarTorus_dyadicBox`, `dyadicCondExp_comp`.
- Equations `\label{eq:Kn-Fourier}`, `\label{eq:Psi-one-dimensional}`, `\label{eq:Psi-multi}`:
  `dyadicDlvpKernel`, `fourierCoeff_dyadicDlvpKernel`, `dyadicFreqSet1`, `dyadicFreqSet`,
  `dyadicPsiFun`, `dyadicPsi`.
- Lemma `\label{lem:dlvp}` (i)–(iii): `sum_dyadicPsi_eq`, `dyadicPsi_mem_trigPolySpace`,
  `dyadicPsiFun_exists_mem_trigPolySpace`, `norm_deriv_dyadicPsiFun_le`,
  `norm_deriv_dyadicPsi_le`, `eLpNorm_dyadicPsiFun_le`, `norm_dyadicPsi_le`.
- Lemma `\label{lem:cellwise}`: `norm_dyadicPsi_sub_le_of_same_box`.
- Lemma `\label{lem:simplex}` and `\label{eq:active-simplex}`:
  `sum_lt_of_inter_hyperbolicCross_nonempty`, `dyadicPsi_eq_zero_of_sum_ge`,
  `sum_activeSimplex_dyadicPsi_eq`.
- Lemma `\label{lem-7-4}`: `activeSimplex`, `simplexBoundary`, `exists_mem_simplexBoundary_ge`.
-/

namespace Papers.arxiv_2610_07679

public section

noncomputable section

open MeasureTheory Set
open scoped Convolution ENNReal NNReal Papers.arxiv_2610_07679

/-! ### 1. Dyadic Grids and Conditional Expectations -/

section DyadicGrids

/-- The $j$-th 1D dyadic cell
$I_{n,j} = [2\pi j / (\ell_0 2^{n+1}), 2\pi(j+1) / (\ell_0 2^{n+1}))$ on $\mathbb{T}$. -/
def dyadicInterval (ℓ₀ n j : ℕ) : Set Torus1 :=
  {x : Torus1 | (AddCircle.equivIco (2 * Real.pi) 0 x).1 ∈
    Set.Ico ((2 * Real.pi * (j : ℝ)) / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ))
      ((2 * Real.pi * ((j + 1 : ℕ) : ℝ)) / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ))}

theorem dyadicInterval_def (ℓ₀ n j : ℕ) :
    dyadicInterval ℓ₀ n j = {x : Torus1 | (AddCircle.equivIco (2 * Real.pi) 0 x).1 ∈
      Set.Ico ((2 * Real.pi * (j : ℝ)) / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ))
        ((2 * Real.pi * ((j + 1 : ℕ) : ℝ)) / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ))} := by rfl

theorem mem_dyadicInterval {ℓ₀ n j : ℕ} {x : Torus1} :
    x ∈ dyadicInterval ℓ₀ n j ↔ (AddCircle.equivIco (2 * Real.pi) 0 x).1 ∈
      Set.Ico ((2 * Real.pi * (j : ℝ)) / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ))
        ((2 * Real.pi * ((j + 1 : ℕ) : ℝ)) / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ)) := by rfl

/-- Every 1D dyadic cell is measurable. -/
theorem measurableSet_dyadicInterval (ℓ₀ n j : ℕ) : MeasurableSet (dyadicInterval ℓ₀ n j) :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable)
    measurableSet_Ico

/-- The unique cell index $j \in \{0, \dots, \ell_0 2^{n+1} - 1\}$ with $x \in I_{n,j}$. -/
def dyadicIndex1 (ℓ₀ n : ℕ) (hℓ : 1 ≤ ℓ₀) (x : Torus1) : Fin (ℓ₀ * 2 ^ (n + 1)) :=
  ⟨Nat.floor ((AddCircle.equivIco (2 * Real.pi) 0 x).1 *
      ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) / (2 * Real.pi)), by
    have hM : (0 : ℝ) < ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by positivity)
    have hx := (AddCircle.equivIco (2 * Real.pi) 0 x).2
    have hx2 : (AddCircle.equivIco (2 * Real.pi) 0 x).1 < 2 * Real.pi := by linarith [hx.2]
    refine (Nat.floor_lt (div_nonneg (mul_nonneg hx.1 hM.le) Real.two_pi_pos.le)).mpr ?_
    exact (div_lt_iff₀ Real.two_pi_pos).mpr
      ((mul_lt_mul_of_pos_right hx2 hM).trans_eq (mul_comm _ _))⟩

theorem dyadicIndex1_val (ℓ₀ n : ℕ) (hℓ : 1 ≤ ℓ₀) (x : Torus1) :
    (dyadicIndex1 ℓ₀ n hℓ x).val = Nat.floor ((AddCircle.equivIco (2 * Real.pi) 0 x).1 *
      ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) / (2 * Real.pi)) := by rfl

/-- Membership in `dyadicInterval ℓ₀ n j.val` is equivalent to `dyadicIndex1 ℓ₀ n hℓ x = j`. -/
theorem mem_dyadicInterval_iff_dyadicIndex1_eq {ℓ₀ n : ℕ} (hℓ : 1 ≤ ℓ₀) {x : Torus1}
    {j : Fin (ℓ₀ * 2 ^ (n + 1))} :
    x ∈ dyadicInterval ℓ₀ n j.val ↔ dyadicIndex1 ℓ₀ n hℓ x = j := by
  rw [mem_dyadicInterval, Set.mem_Ico, Fin.ext_iff, dyadicIndex1_val]
  have hM : (0 : ℝ) < ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by positivity)
  have hpi := Real.two_pi_pos
  set t : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 x).1
  set M : ℝ := ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ)
  have hnn : 0 ≤ t * M / (2 * Real.pi) :=
    div_nonneg (mul_nonneg (AddCircle.equivIco (2 * Real.pi) 0 x).2.1 hM.le) hpi.le
  have hlo : 2 * Real.pi * (j.val : ℝ) / M ≤ t ↔ (j.val : ℝ) ≤ t * M / (2 * Real.pi) := by
    rw [div_le_iff₀ hM, le_div_iff₀ hpi, mul_comm (j.val : ℝ)]
  have hhi : t < 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / M ↔
      t * M / (2 * Real.pi) < ((j.val + 1 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ hM, div_lt_iff₀ hpi, mul_comm ((j.val + 1 : ℕ) : ℝ)]
  rw [hlo, hhi, ← Nat.le_floor_iff hnn, ← Nat.floor_lt hnn]; omega

/-- Every point of $\mathbb{T}$ lies in its own dyadic cell. -/
theorem mem_dyadicInterval_dyadicIndex1 {ℓ₀ n : ℕ} (hℓ : 1 ≤ ℓ₀) (x : Torus1) :
    x ∈ dyadicInterval ℓ₀ n (dyadicIndex1 ℓ₀ n hℓ x).val :=
  (mem_dyadicInterval_iff_dyadicIndex1_eq hℓ).mpr rfl

/-- The 1D dyadic cell index map is measurable. -/
theorem measurable_dyadicIndex1 (ℓ₀ n : ℕ) (hℓ : 1 ≤ ℓ₀) :
    Measurable (dyadicIndex1 ℓ₀ n hℓ) :=
  measurable_to_countable' fun j ↦ by
    have hpre : dyadicIndex1 ℓ₀ n hℓ ⁻¹' {j} = dyadicInterval ℓ₀ n j.val :=
      Set.ext fun _ ↦ (mem_dyadicInterval_iff_dyadicIndex1_eq hℓ).symm
    exact hpre ▸ measurableSet_dyadicInterval ℓ₀ n j.val

/-- Every 1D dyadic cell has normalized Haar measure $(\ell_0 2^{n+1})^{-1}$. -/
theorem haarTorus1_dyadicInterval {ℓ₀ n : ℕ} (j : Fin (ℓ₀ * 2 ^ (n + 1))) :
    haarTorus1 (dyadicInterval ℓ₀ n j.val) = ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  let M : ℕ := ℓ₀ * 2 ^ (n + 1)
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hpi := Real.two_pi_pos
  set a : ℝ := 2 * Real.pi * (j.val : ℝ) / (M : ℝ)
  set b : ℝ := 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (M : ℝ)
  have hb : b ≤ 2 * Real.pi := by
    rw [div_le_iff₀ hM]
    have hj : ((j.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast j.isLt
    exact mul_le_mul_of_nonneg_left hj hpi.le
  have hba : b - a = 2 * Real.pi / (M : ℝ) := by
    dsimp only [a, b]; push_cast; field_simp [hM.ne']; ring
  set U : Set Torus1 := dyadicInterval ℓ₀ n j.val
  set A : Set ℝ := QuotientAddGroup.mk ⁻¹' U ∩ Set.Ioc 0 (0 + 2 * Real.pi)
  have hsub1 : Set.Ioo a b ⊆ A := fun t ht ↦ by
    have ha0 : 0 ≤ a := by positivity
    have ht_ico : t ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [zero_add]; exact ⟨ha0.trans ht.1.le, ht.2.trans_le hb⟩
    refine ⟨?_, by rw [zero_add]; exact ⟨ha0.trans_lt ht.1, ht.2.le.trans hb⟩⟩
    change (AddCircle.equivIco (2 * Real.pi) 0 (t : Torus1)).1 ∈ Set.Ico a b
    rw [AddCircle.equivIco_coe_eq ht_ico]; exact ⟨ht.1.le, ht.2⟩
  have hsub2 : A ⊆ Set.Icc a b ∪ {2 * Real.pi} := fun t ⟨htU, htIoc⟩ ↦ by
    rw [zero_add] at htIoc
    rcases lt_or_eq_of_le htIoc.2 with hlt | heq
    · left
      have ht_ico : t ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
        rw [zero_add]; exact ⟨htIoc.1.le, hlt⟩
      change (AddCircle.equivIco (2 * Real.pi) 0 (t : Torus1)).1 ∈ Set.Ico a b at htU
      rw [AddCircle.equivIco_coe_eq ht_ico] at htU; exact ⟨htU.1, htU.2.le⟩
    · exact Or.inr heq
  have hvolA : volume A = ENNReal.ofReal (b - a) := le_antisymm
    ((measure_mono hsub2).trans ((measure_union_le _ _).trans_eq
      (by rw [Real.volume_Icc, Real.volume_singleton, add_zero])))
    (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
  have hmul : ENNReal.ofReal (2 * Real.pi) * haarTorus1 U =
      ENNReal.ofReal (2 * Real.pi) * ((M : ℝ≥0∞)⁻¹) := by
    have hvolU : (volume : Measure Torus1) U = ENNReal.ofReal (2 * Real.pi) * haarTorus1 U := by
      rw [haarTorus1_def, AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi),
        smul_apply, smul_eq_mul]
    rw [← hvolU, AddCircle.add_projection_respects_measure (2 * Real.pi) 0
        (measurableSet_dyadicInterval ℓ₀ n j.val), hvolA, hba, div_eq_mul_inv,
      ENNReal.ofReal_mul hpi.le, ENNReal.ofReal_inv_of_pos hM, ENNReal.ofReal_natCast]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hpi).ne' ENNReal.ofReal_ne_top).mp hmul

/-- Real-valued Haar measure of a 1D dyadic cell. -/
theorem haarTorus1_real_dyadicInterval {ℓ₀ n : ℕ} (j : Fin (ℓ₀ * 2 ^ (n + 1))) :
    haarTorus1.real (dyadicInterval ℓ₀ n j.val) = ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ)⁻¹ := by
  rw [Measure.real, haarTorus1_dyadicInterval j, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Dyadic grid refinement: for $m \le n$, dividing the level-$n$ index by $2^{n-m}$ recovers
the level-$m$ index. -/
theorem dyadicIndex1_refine {ℓ₀ m n : ℕ} (hℓ : 1 ≤ ℓ₀) (hmn : m ≤ n) (x : Torus1) :
    (dyadicIndex1 ℓ₀ n hℓ x).val / 2 ^ (n - m) = (dyadicIndex1 ℓ₀ m hℓ x).val := by
  rw [dyadicIndex1_val, dyadicIndex1_val]
  have hpow : ℓ₀ * 2 ^ (n + 1) = (ℓ₀ * 2 ^ (m + 1)) * 2 ^ (n - m) := by
    rw [mul_assoc, ← pow_add, show m + 1 + (n - m) = n + 1 by omega]
  have heq : (AddCircle.equivIco (2 * Real.pi) 0 x).1 * ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) /
        (2 * Real.pi) = ((AddCircle.equivIco (2 * Real.pi) 0 x).1 *
        ((ℓ₀ * 2 ^ (m + 1) : ℕ) : ℝ) / (2 * Real.pi)) * ((2 ^ (n - m) : ℕ) : ℝ) := by
    rw [hpow, Nat.cast_mul]; ring
  rw [heq]; exact Nat.mul_cast_floor_div_cancel (by positivity) _

/-- Points in the same 1D dyadic cell at level $n$ have $[0, 2\pi)$ representatives within
distance $2\pi / (\ell_0 2^{n+1})$. -/
theorem abs_equivIco_sub_le_of_same_dyadicInterval {ℓ₀ n : ℕ} (hℓ : 1 ≤ ℓ₀) {x y : Torus1}
    (hxy : dyadicIndex1 ℓ₀ n hℓ x = dyadicIndex1 ℓ₀ n hℓ y) :
    |(AddCircle.equivIco (2 * Real.pi) 0 x).1 - (AddCircle.equivIco (2 * Real.pi) 0 y).1| ≤
      2 * Real.pi / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) := by
  set j := dyadicIndex1 ℓ₀ n hℓ x
  have hx := mem_dyadicInterval.mp (mem_dyadicInterval_dyadicIndex1 (n := n) hℓ x)
  have hy := mem_dyadicInterval.mp ((mem_dyadicInterval_iff_dyadicIndex1_eq hℓ).mpr hxy.symm)
  have hM : ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by positivity)).ne'
  have hlen : 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) -
      2 * Real.pi * (j.val : ℝ) / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) =
      2 * Real.pi / ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℝ) := by push_cast; field_simp [hM]; ring
  rw [abs_sub_le_iff]; exact ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩

/-- The multivariate dyadic box $Q_{\mathbf{n}, \mathbf{j}} = \prod_{i=1}^d I_{n_i, j_i}$. -/
def dyadicBox {d : ℕ} (ℓ₀ : ℕ) (n : Fin d → ℕ)
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) : Set (Torus d) :=
  Set.univ.pi fun i ↦ dyadicInterval ℓ₀ (n i) (j i).val

theorem dyadicBox_def {d : ℕ} (ℓ₀ : ℕ) (n : Fin d → ℕ)
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) :
    dyadicBox ℓ₀ n j = Set.univ.pi fun i ↦ dyadicInterval ℓ₀ (n i) (j i).val := by rfl

theorem mem_dyadicBox {d ℓ₀ : ℕ} {n : Fin d → ℕ}
    {j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))} {x : Torus d} :
    x ∈ dyadicBox ℓ₀ n j ↔ ∀ i : Fin d, x i ∈ dyadicInterval ℓ₀ (n i) (j i).val := by
  simp [dyadicBox_def]

/-- Every multivariate dyadic box is measurable. -/
theorem measurableSet_dyadicBox {d : ℕ} (ℓ₀ : ℕ) (n : Fin d → ℕ)
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) : MeasurableSet (dyadicBox ℓ₀ n j) :=
  MeasurableSet.univ_pi fun i ↦ measurableSet_dyadicInterval ℓ₀ (n i) (j i).val

/-- The unique multivariate dyadic index $\mathbf{j}$ with $x \in Q_{\mathbf{n}, \mathbf{j}}$. -/
def dyadicIndex {d : ℕ} (ℓ₀ : ℕ) (hℓ : 1 ≤ ℓ₀) (n : Fin d → ℕ) (x : Torus d) :
    (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1)) :=
  fun i ↦ dyadicIndex1 ℓ₀ (n i) hℓ (x i)

theorem dyadicIndex_def {d : ℕ} (ℓ₀ : ℕ) (hℓ : 1 ≤ ℓ₀) (n : Fin d → ℕ) (x : Torus d) :
    dyadicIndex ℓ₀ hℓ n x = fun i ↦ dyadicIndex1 ℓ₀ (n i) hℓ (x i) := by rfl

@[simp, grind =]
theorem dyadicIndex_apply {d : ℕ} (ℓ₀ : ℕ) (hℓ : 1 ≤ ℓ₀) (n : Fin d → ℕ) (x : Torus d)
    (i : Fin d) : dyadicIndex ℓ₀ hℓ n x i = dyadicIndex1 ℓ₀ (n i) hℓ (x i) := by rfl

/-- Membership in `dyadicBox ℓ₀ n j` is equivalent to `dyadicIndex ℓ₀ hℓ n x = j`. -/
theorem mem_dyadicBox_iff_dyadicIndex_eq {d ℓ₀ : ℕ} (hℓ : 1 ≤ ℓ₀) {n : Fin d → ℕ}
    {x : Torus d} {j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))} :
    x ∈ dyadicBox ℓ₀ n j ↔ dyadicIndex ℓ₀ hℓ n x = j := by
  rw [mem_dyadicBox, funext_iff]
  exact forall_congr' fun i ↦ mem_dyadicInterval_iff_dyadicIndex1_eq hℓ

/-- The multivariate dyadic index map is measurable. -/
theorem measurable_dyadicIndex {d : ℕ} (ℓ₀ : ℕ) (hℓ : 1 ≤ ℓ₀) (n : Fin d → ℕ) :
    Measurable (dyadicIndex ℓ₀ hℓ n) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_dyadicIndex1 ℓ₀ (n i) hℓ).comp (measurable_pi_apply i)

/-- Every 1D dyadic cell is nonempty. -/
theorem dyadicInterval_nonempty {ℓ₀ n : ℕ} (j : Fin (ℓ₀ * 2 ^ (n + 1))) :
    (dyadicInterval ℓ₀ n j.val).Nonempty := by
  let M : ℕ := ℓ₀ * 2 ^ (n + 1)
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  set a : ℝ := 2 * Real.pi * (j.val : ℝ) / (M : ℝ)
  have ha : a ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    rw [zero_add]
    refine ⟨by positivity, (div_lt_iff₀ hM).mpr ?_⟩
    have hj : (j.val : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
    nlinarith [Real.two_pi_pos]
  refine ⟨(a : Torus1), ?_⟩
  rw [mem_dyadicInterval, AddCircle.equivIco_coe_eq ha]
  dsimp only [a, M]
  refine ⟨le_rfl, ?_⟩
  have : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j.val
  gcongr

/-- Every multivariate dyadic box is nonempty. -/
theorem dyadicBox_nonempty {d ℓ₀ : ℕ} {n : Fin d → ℕ}
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) : (dyadicBox ℓ₀ n j).Nonempty := by
  choose x hx using fun i : Fin d ↦ dyadicInterval_nonempty (j i)
  exact ⟨x, mem_dyadicBox.mpr hx⟩

/-- Cardinality of the multivariate dyadic partition:
$|\mathcal{D}_{\mathbf{n}}| = (2\ell_0)^d 2^{|\mathbf{n}|_1}$. -/
theorem card_dyadicBoxes {d : ℕ} (ℓ₀ : ℕ) (n : Fin d → ℕ) :
    Fintype.card ((i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) =
      (2 * ℓ₀) ^ d * 2 ^ (∑ i : Fin d, n i) := by
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fin, pow_succ, show ∀ i : Fin d, ℓ₀ * (2 ^ n i * 2) = 2 * ℓ₀ * 2 ^ n i
    from fun _ ↦ by ring]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

private lemma finset_prod_natCast_inv {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∏ i ∈ s, ((f i : ℕ) : ℝ≥0∞)⁻¹ = ((∏ i ∈ s, f i : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (hf a (Finset.mem_insert_self a s)).ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]

/-- Normalized Haar measure (in `ℝ≥0∞`) of a multivariate dyadic box. -/
theorem haarTorus_dyadicBox_ennreal {d ℓ₀ : ℕ} {n : Fin d → ℕ}
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) :
    haarTorus d (dyadicBox ℓ₀ n j) = (((2 * ℓ₀) ^ d * 2 ^ (∑ i : Fin d, n i) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [haarTorus_def, dyadicBox_def, Measure.pi_pi]
  simp_rw [haarTorus1_dyadicInterval]
  rw [finset_prod_natCast_inv Finset.univ (fun i ↦ ℓ₀ * 2 ^ (n i + 1))
    fun i _ ↦ Nat.zero_lt_of_lt (j i).isLt]
  congr 2
  simpa [Fintype.card_pi, Fintype.card_fin] using card_dyadicBoxes ℓ₀ n

/-- Normalized Haar measure (real-valued) of a multivariate dyadic box:
$\mu_d(Q) = ((2\ell_0)^d 2^{|\mathbf{n}|_1})^{-1}$. -/
theorem haarTorus_dyadicBox {d ℓ₀ : ℕ} {n : Fin d → ℕ}
    (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (n i + 1))) :
    (haarTorus d).real (dyadicBox ℓ₀ n j) =
      ((2 * (ℓ₀ : ℝ)) ^ d * (2 : ℝ) ^ (∑ i : Fin d, n i))⁻¹ := by
  rw [Measure.real, haarTorus_dyadicBox_ennreal j, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; rfl

/-- The 1D dyadic conditional expectation operator $P_n = \mathbb{E}[\cdot \mid \mathcal{F}_n]$. -/
def dyadicCondExp1 (ℓ₀ n : ℕ) (hℓ : 1 ≤ ℓ₀) (f : Torus1 → ℂ) (x : Torus1) : ℂ :=
  ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℂ) *
    ∫ t in dyadicInterval ℓ₀ n (dyadicIndex1 ℓ₀ n hℓ x).val, f t ∂haarTorus1

theorem dyadicCondExp1_def (ℓ₀ n : ℕ) (hℓ : 1 ≤ ℓ₀) (f : Torus1 → ℂ) (x : Torus1) :
    dyadicCondExp1 ℓ₀ n hℓ f x = ((ℓ₀ * 2 ^ (n + 1) : ℕ) : ℂ) *
      ∫ t in dyadicInterval ℓ₀ n (dyadicIndex1 ℓ₀ n hℓ x).val, f t ∂haarTorus1 := by rfl

/-- The multivariate dyadic conditional expectation operator
$P_{\mathbf{n}} = \mathbb{E}[\cdot \mid \mathcal{F}_{\mathbf{n}}]$ on $\mathbb{T}^d$. -/
def dyadicCondExp {d : ℕ} (ℓ₀ : ℕ) (hℓ : 1 ≤ ℓ₀) (n : Fin d → ℕ) (f : Torus d → ℂ)
    (x : Torus d) : ℂ :=
  (((2 * ℓ₀) ^ d * 2 ^ (∑ i : Fin d, n i) : ℕ) : ℂ) *
    ∫ t in dyadicBox ℓ₀ n (dyadicIndex ℓ₀ hℓ n x), f t ∂(haarTorus d)

theorem dyadicCondExp_def {d : ℕ} (ℓ₀ : ℕ) (hℓ : 1 ≤ ℓ₀) (n : Fin d → ℕ) (f : Torus d → ℂ)
    (x : Torus d) : dyadicCondExp ℓ₀ hℓ n f x =
      (((2 * ℓ₀) ^ d * 2 ^ (∑ i : Fin d, n i) : ℕ) : ℂ) *
        ∫ t in dyadicBox ℓ₀ n (dyadicIndex ℓ₀ hℓ n x), f t ∂(haarTorus d) := by rfl

private lemma mul_natCast_inv_cancel {M : ℕ} (hM : 0 < M) (c : ℂ) :
    (M : ℂ) * (((M : ℝ)⁻¹ : ℝ) • c) = c := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hMr, Complex.ofReal_one, one_mul]

/-- Commuting projection law for 1D dyadic conditional expectations:
$P_n P_m f = P_{m \wedge n} f$ for integrable $f : \mathbb{T} \to \mathbb{C}$. -/
theorem dyadicCondExp1_comp {ℓ₀ m n : ℕ} (hℓ : 1 ≤ ℓ₀) {f : Torus1 → ℂ}
    (hf : Integrable f haarTorus1) :
    dyadicCondExp1 ℓ₀ n hℓ (dyadicCondExp1 ℓ₀ m hℓ f) = dyadicCondExp1 ℓ₀ (min m n) hℓ f := by
  classical
  funext x
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn, dyadicCondExp1_def]
    set j := dyadicIndex1 ℓ₀ n hℓ x
    have hconst : ∀ t ∈ dyadicInterval ℓ₀ n j.val,
        dyadicCondExp1 ℓ₀ m hℓ f t = dyadicCondExp1 ℓ₀ m hℓ f x := fun t ht ↦ by
      have htm : dyadicIndex1 ℓ₀ m hℓ t = dyadicIndex1 ℓ₀ m hℓ x := Fin.ext <| by
        rw [← dyadicIndex1_refine hℓ hmn t, ← dyadicIndex1_refine hℓ hmn x,
          (mem_dyadicInterval_iff_dyadicIndex1_eq hℓ).mp ht]
      rw [dyadicCondExp1_def, dyadicCondExp1_def, htm]
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval ℓ₀ n j.val) hconst,
      setIntegral_const, haarTorus1_real_dyadicInterval j]
    exact mul_natCast_inv_cancel (Nat.mul_pos (by omega) (by positivity)) _
  · rw [min_eq_right hnm, dyadicCondExp1_def, dyadicCondExp1_def]; congr 1
    set j := dyadicIndex1 ℓ₀ n hℓ x
    set S : Finset (Fin (ℓ₀ * 2 ^ (m + 1))) :=
      Finset.univ.filter fun r ↦ r.val / 2 ^ (m - n) = j.val
    have hunion : dyadicInterval ℓ₀ n j.val = ⋃ r ∈ S, dyadicInterval ℓ₀ m r.val := by
      ext t
      simp only [Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_dyadicInterval_iff_dyadicIndex1_eq hℓ]
      exact ⟨fun ht ↦ ⟨dyadicIndex1 ℓ₀ m hℓ t, by rw [dyadicIndex1_refine hℓ hnm t, ht], rfl⟩,
        fun ⟨r, hr, htr⟩ ↦ Fin.ext (by rw [← dyadicIndex1_refine hℓ hnm t, htr, hr])⟩
    have hdisj : (S : Set (Fin (ℓ₀ * 2 ^ (m + 1)))).PairwiseDisjoint
        fun r ↦ dyadicInterval ℓ₀ m r.val :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <|
        ((mem_dyadicInterval_iff_dyadicIndex1_eq hℓ).mp h₁).symm.trans
          ((mem_dyadicInterval_iff_dyadicIndex1_eq hℓ).mp h₂)
    have hcell (r : Fin (ℓ₀ * 2 ^ (m + 1))) :
        IntegrableOn (dyadicCondExp1 ℓ₀ m hℓ f) (dyadicInterval ℓ₀ m r.val) haarTorus1 ∧
          ∫ t in dyadicInterval ℓ₀ m r.val, dyadicCondExp1 ℓ₀ m hℓ f t ∂haarTorus1 =
            ∫ u in dyadicInterval ℓ₀ m r.val, f u ∂haarTorus1 := by
      have hconst : ∀ t ∈ dyadicInterval ℓ₀ m r.val, dyadicCondExp1 ℓ₀ m hℓ f t =
          ((ℓ₀ * 2 ^ (m + 1) : ℕ) : ℂ) * ∫ u in dyadicInterval ℓ₀ m r.val, f u ∂haarTorus1 :=
        fun t ht ↦ by rw [dyadicCondExp1_def, (mem_dyadicInterval_iff_dyadicIndex1_eq hℓ).mp ht]
      refine ⟨(integrableOn_const (hs := measure_ne_top _ _)).congr_fun
        (fun t ht ↦ (hconst t ht).symm) (measurableSet_dyadicInterval ℓ₀ m r.val), ?_⟩
      rw [setIntegral_congr_fun (measurableSet_dyadicInterval ℓ₀ m r.val) hconst,
        setIntegral_const, haarTorus1_real_dyadicInterval r, Complex.real_smul, ← mul_assoc,
        mul_comm _ ((ℓ₀ * 2 ^ (m + 1) : ℕ) : ℂ)]
      simpa [Complex.real_smul, mul_assoc] using
        mul_natCast_inv_cancel (Nat.mul_pos (by omega) (by positivity) : 0 < ℓ₀ * 2 ^ (m + 1))
          (∫ u in dyadicInterval ℓ₀ m r.val, f u ∂haarTorus1)
    rw [hunion, integral_biUnion_finset S (fun r _ ↦ measurableSet_dyadicInterval ℓ₀ m r.val) hdisj
        (fun r _ ↦ (hcell r).1),
      integral_biUnion_finset S (fun r _ ↦ measurableSet_dyadicInterval ℓ₀ m r.val) hdisj
        (fun _ _ ↦ hf.integrableOn)]
    exact Finset.sum_congr rfl fun r _ ↦ (hcell r).2

private lemma dyadicBox_refine_biUnion {d ℓ₀ : ℕ} (hℓ : 1 ≤ ℓ₀) {a b : Fin d → ℕ}
    (hab : ∀ i, a i ≤ b i) (j : (i : Fin d) → Fin (ℓ₀ * 2 ^ (a i + 1))) :
    dyadicBox ℓ₀ a j = ⋃ r ∈ Finset.univ.filter
      (fun r : (i : Fin d) → Fin (ℓ₀ * 2 ^ (b i + 1)) ↦
        ∀ i, (r i).val / 2 ^ (b i - a i) = (j i).val), dyadicBox ℓ₀ b r := by
  classical
  ext t
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_dyadicBox_iff_dyadicIndex_eq hℓ]
  refine ⟨fun ht ↦ ⟨dyadicIndex ℓ₀ hℓ b t, fun i ↦ ?_, rfl⟩, fun ⟨r, hr, htr⟩ ↦ ?_⟩
  · rw [dyadicIndex_apply, dyadicIndex1_refine hℓ (hab i) (t i),
      ← dyadicIndex_apply ℓ₀ hℓ a t i, ht]
  · ext i
    rw [dyadicIndex_apply, ← dyadicIndex1_refine hℓ (hab i) (t i),
      ← dyadicIndex_apply ℓ₀ hℓ b t i, htr, hr i]

private lemma pairwiseDisjoint_dyadicBox {d ℓ₀ : ℕ} (hℓ : 1 ≤ ℓ₀) (b : Fin d → ℕ)
    (S : Set ((i : Fin d) → Fin (ℓ₀ * 2 ^ (b i + 1)))) :
    S.PairwiseDisjoint fun r ↦ dyadicBox ℓ₀ b r := fun _ _ _ _ hne ↦
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <|
    ((mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp h₁).symm.trans
      ((mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp h₂)

/-- Commuting projection law for multivariate dyadic conditional expectations:
$P_{\mathbf{n}} P_{\mathbf{m}} f = P_{\mathbf{m} \wedge \mathbf{n}} f$ for integrable
$f : \mathbb{T}^d \to \mathbb{C}$. -/
theorem dyadicCondExp_comp {d ℓ₀ : ℕ} (hℓ : 1 ≤ ℓ₀) (m n : Fin d → ℕ)
    {f : Torus d → ℂ} (hf : Integrable f (haarTorus d)) :
    dyadicCondExp ℓ₀ hℓ n (dyadicCondExp ℓ₀ hℓ m f) =
      dyadicCondExp ℓ₀ hℓ (fun i ↦ min (m i) (n i)) f := by
  classical
  funext x
  set k : Fin d → ℕ := fun i ↦ min (m i) (n i)
  set q : Fin d → ℕ := fun i ↦ max (m i) (n i)
  set jn := dyadicIndex ℓ₀ hℓ n x
  set jk := dyadicIndex ℓ₀ hℓ k x
  set Sn := Finset.univ.filter fun r : (i : Fin d) → Fin (ℓ₀ * 2 ^ (q i + 1)) ↦
    ∀ i, (r i).val / 2 ^ (q i - n i) = (jn i).val
  set Sm := Finset.univ.filter fun s : (i : Fin d) → Fin (ℓ₀ * 2 ^ (m i + 1)) ↦
    ∀ i, (s i).val / 2 ^ (m i - k i) = (jk i).val
  let proj : ((i : Fin d) → Fin (ℓ₀ * 2 ^ (q i + 1))) →
      ((i : Fin d) → Fin (ℓ₀ * 2 ^ (m i + 1))) := fun r i ↦
    ⟨(r i).val / 2 ^ (q i - m i), Nat.div_lt_of_lt_mul <| by
      have hle : m i ≤ q i := le_max_left _ _
      have hpow : ℓ₀ * 2 ^ (q i + 1) = 2 ^ (q i - m i) * (ℓ₀ * 2 ^ (m i + 1)) := by
        rw [mul_left_comm, ← pow_add, show q i - m i + (m i + 1) = q i + 1 by omega]
      exact hpow ▸ (r i).isLt⟩
  let N : (Fin d → ℕ) → ℕ := fun p ↦ (2 * ℓ₀) ^ d * 2 ^ (∑ i : Fin d, p i)
  have hcell (r : (i : Fin d) → Fin (ℓ₀ * 2 ^ (q i + 1))) :
      IntegrableOn (dyadicCondExp ℓ₀ hℓ m f) (dyadicBox ℓ₀ q r) (haarTorus d) ∧
        ∫ t in dyadicBox ℓ₀ q r, dyadicCondExp ℓ₀ hℓ m f t ∂(haarTorus d) =
          ((N q : ℂ)⁻¹ * (N m : ℂ)) * ∫ u in dyadicBox ℓ₀ m (proj r), f u ∂(haarTorus d) := by
    have hconst : ∀ t ∈ dyadicBox ℓ₀ q r, dyadicCondExp ℓ₀ hℓ m f t =
        (N m : ℂ) * ∫ u in dyadicBox ℓ₀ m (proj r), f u ∂(haarTorus d) := fun t ht ↦ by
      have htm : dyadicIndex ℓ₀ hℓ m t = proj r := funext fun i ↦ Fin.ext <| by
        rw [dyadicIndex_apply, ← dyadicIndex1_refine hℓ (le_max_left _ _) (t i),
          ← dyadicIndex_apply ℓ₀ hℓ q t i, (mem_dyadicBox_iff_dyadicIndex_eq hℓ).mp ht]
      rw [dyadicCondExp_def, htm]
    refine ⟨(integrableOn_const (hs := measure_ne_top _ _)).congr_fun
      (fun t ht ↦ (hconst t ht).symm) (measurableSet_dyadicBox ℓ₀ q r), ?_⟩
    rw [setIntegral_congr_fun (measurableSet_dyadicBox ℓ₀ q r) hconst, setIntegral_const,
      haarTorus_dyadicBox r, Complex.real_smul, ← mul_assoc]
    congr 2; dsimp only [N]; push_cast; rfl
  have hjk_val (i : Fin d) :
      (jk i).val = if m i ≤ n i then (jn i).val / 2 ^ (n i - m i) else (jn i).val := by
    split_ifs with h
    · have hkm : k i = m i := min_eq_left h
      simp only [jk, jn, dyadicIndex_apply, dyadicIndex1_val, hkm]
      simpa only [dyadicIndex1_val] using (dyadicIndex1_refine hℓ h (x i)).symm
    · have hkn : k i = n i := min_eq_right (le_of_not_ge h)
      simp only [jk, jn, dyadicIndex_apply, dyadicIndex1_val, hkn]
  have hbij : ∑ r ∈ Sn, ∫ u in dyadicBox ℓ₀ m (proj r), f u ∂(haarTorus d) =
      ∑ s ∈ Sm, ∫ u in dyadicBox ℓ₀ m s, f u ∂(haarTorus d) := by
    refine Finset.sum_nbij proj ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro r hr
      simp only [Sn, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      intro i
      by_cases h : m i ≤ n i
      · have hqn : q i = n i := max_eq_right h
        have hkm : k i = m i := min_eq_left h
        have hri : (r i).val = (jn i).val := by simpa [hqn] using hr i
        simp [proj, hqn, hkm, hri, hjk_val i, h]
      · have hqm : q i = m i := max_eq_left (le_of_not_ge h)
        have hkn : k i = n i := min_eq_right (le_of_not_ge h)
        simpa [proj, hqm, hkn, hjk_val i, h] using hr i
    · intro r₁ hr₁ r₂ hr₂ hpeq
      simp only [Sn, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      ext i
      by_cases h : m i ≤ n i
      · have hqn : q i = n i := max_eq_right h
        exact (by simpa [hqn] using hr₁ i : (r₁ i).val = (jn i).val).trans
          (by simpa [hqn] using hr₂ i : (r₂ i).val = (jn i).val).symm
      · have hqm : q i = m i := max_eq_left (le_of_not_ge h)
        simpa [proj, hqm] using congrArg (fun g ↦ (g i).val) hpeq
    · intro s hs
      simp only [Sm, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      let r : (i : Fin d) → Fin (ℓ₀ * 2 ^ (q i + 1)) := fun i ↦
        if h : m i ≤ n i then
          ⟨(jn i).val, by rw [show q i = n i from max_eq_right h]; exact (jn i).isLt⟩
        else
          ⟨(s i).val, by rw [show q i = m i from max_eq_left (le_of_not_ge h)]; exact (s i).isLt⟩
      refine ⟨r, ?_, ?_⟩
      · simp only [Sn, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        by_cases h : m i ≤ n i
        · have hqn : q i = n i := max_eq_right h; simp [r, h, hqn]
        · have hqm : q i = m i := max_eq_left (le_of_not_ge h)
          have hkn : k i = n i := min_eq_right (le_of_not_ge h)
          simpa [r, h, hqm, hkn, hjk_val i] using hs i
      · ext i
        by_cases h : m i ≤ n i
        · have hqn : q i = n i := max_eq_right h; have hkm : k i = m i := min_eq_left h
          have hsi : (s i).val = (jk i).val := by simpa [hkm] using hs i
          simp [proj, r, h, hqn, hsi, hjk_val i]
        · have hqm : q i = m i := max_eq_left (le_of_not_ge h); simp [proj, r, h, hqm]
  have hN_mul : (N n : ℂ) * ((N q : ℂ)⁻¹ * (N m : ℂ)) = (N k : ℂ) := by
    have hsum : ∑ i, n i + ∑ i, m i = ∑ i, k i + ∑ i, q i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [k, q]; rw [min_add_max, add_comm]
    have hnat : N n * N m = N k * N q := by
      dsimp only [N]
      calc ((2 * ℓ₀) ^ d * 2 ^ (∑ i, n i)) * ((2 * ℓ₀) ^ d * 2 ^ (∑ i, m i))
          = (2 * ℓ₀) ^ d * (2 * ℓ₀) ^ d * 2 ^ (∑ i, n i + ∑ i, m i) := by rw [pow_add]; ring
        _ = (2 * ℓ₀) ^ d * (2 * ℓ₀) ^ d * 2 ^ (∑ i, k i + ∑ i, q i) := by rw [hsum]
        _ = ((2 * ℓ₀) ^ d * 2 ^ (∑ i, k i)) * ((2 * ℓ₀) ^ d * 2 ^ (∑ i, q i)) := by
            rw [pow_add]; ring
    have hNq : (N q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos (by omega) d) (by positivity)).ne'
    have hC : (N n : ℂ) * (N m : ℂ) = (N k : ℂ) * (N q : ℂ) := by exact_mod_cast hnat
    field_simp [hNq]; linear_combination hC
  rw [dyadicCondExp_def, dyadicCondExp_def,
    dyadicBox_refine_biUnion hℓ (fun i ↦ le_max_right (m i) (n i)) jn,
    integral_biUnion_finset Sn (fun r _ ↦ measurableSet_dyadicBox ℓ₀ q r)
      (pairwiseDisjoint_dyadicBox hℓ q _) (fun r _ ↦ (hcell r).1),
    Finset.sum_congr rfl fun r _ ↦ (hcell r).2, ← Finset.mul_sum, hbij, ← mul_assoc, hN_mul,
    ← integral_biUnion_finset Sm (fun s _ ↦ measurableSet_dyadicBox ℓ₀ m s)
      (pairwiseDisjoint_dyadicBox hℓ m _) (fun _ _ ↦ hf.integrableOn),
    ← dyadicBox_refine_biUnion hℓ (fun i ↦ min_le_left (m i) (n i)) jk]

end DyadicGrids

/-! ### 2. Dyadic de la Vallée Poussin Operators and Lemma 7.1 -/

section DyadicValleePoussin

/-- The 1D dyadic frequency band $J_0 = \{-1, 0, 1\}$ and
$J_n = \{k \in \mathbb{Z} : 2^{n-1} < |k| < 2^{n+1}\}$ for $n \ge 1$. -/
def dyadicFreqSet1 (n : ℕ) : Finset ℤ :=
  if n = 0 then {-1, 0, 1}
  else (Finset.Ioo (-(2 ^ (n + 1) : ℤ)) (2 ^ (n + 1))).filter fun k ↦ (2 ^ (n - 1) : ℤ) < |k|

theorem dyadicFreqSet1_def (n : ℕ) :
    dyadicFreqSet1 n = if n = 0 then {-1, 0, 1}
      else (Finset.Ioo (-(2 ^ (n + 1) : ℤ)) (2 ^ (n + 1))).filter
        fun k ↦ (2 ^ (n - 1) : ℤ) < |k| := by rfl

theorem mem_dyadicFreqSet1_zero {k : ℤ} : k ∈ dyadicFreqSet1 0 ↔ |k| ≤ 1 := by
  simp only [dyadicFreqSet1_def, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, abs_le]; omega

theorem mem_dyadicFreqSet1_pos {n : ℕ} (hn : 1 ≤ n) {k : ℤ} :
    k ∈ dyadicFreqSet1 n ↔ (2 ^ (n - 1) : ℤ) < |k| ∧ |k| < (2 ^ (n + 1) : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  simp only [dyadicFreqSet1_def, hn0, ↓reduceIte, Finset.mem_filter, Finset.mem_Ioo, abs_lt]
  tauto

/-- Every frequency $k \in J_n$ satisfies $|k| < 2^{n+1}$. -/
theorem abs_lt_two_pow_succ_of_mem_dyadicFreqSet1 {n : ℕ} {k : ℤ} (hk : k ∈ dyadicFreqSet1 n) :
    |k| < (2 ^ (n + 1) : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := mem_dyadicFreqSet1_zero.mp hk; norm_num; omega
  · exact ((mem_dyadicFreqSet1_pos hn).mp hk).2

/-- The dyadic partition-of-unity weight vanishes outside `dyadicFreqSet1 n`. -/
theorem dyadicWeight_eq_zero_of_not_mem {n : ℕ} {k : ℤ} (hk : k ∉ dyadicFreqSet1 n) :
    AddCircle.dyadicWeight n k = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [AddCircle.dyadicWeight_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd (mem_dyadicFreqSet1_zero.mpr h) hk]
  · rw [mem_dyadicFreqSet1_pos hn, not_and_or, not_lt, not_lt] at hk
    rcases hk with hle | hge
    · exact AddCircle.dyadicWeight_eq_zero_of_abs_le hn (by exact_mod_cast hle)
    · exact AddCircle.dyadicWeight_eq_zero_of_abs_ge hn (by exact_mod_cast hge)

/-- The 1D dyadic de la Vallée Poussin kernel: $V_1$ for $n = 0$ and
$V_{2^n} - V_{2^{n-1}}$ for $n \ge 1$. -/
def dyadicDlvpKernel (n : ℕ) (t : Torus1) : ℂ :=
  if n = 0 then AddCircle.valleePoussinKernel (T := 2 * Real.pi) 1 t
  else AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ n) t -
    AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ (n - 1)) t

theorem dyadicDlvpKernel_def (n : ℕ) (t : Torus1) :
    dyadicDlvpKernel n t = if n = 0 then AddCircle.valleePoussinKernel (T := 2 * Real.pi) 1 t
      else AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ n) t -
        AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ (n - 1)) t := by rfl

/-- Continuity of `dyadicDlvpKernel n` on $\mathbb{T}$. -/
@[fun_prop]
theorem continuous_dyadicDlvpKernel (n : ℕ) : Continuous (dyadicDlvpKernel n) := by
  by_cases hn : n = 0
  · rw [show dyadicDlvpKernel n = AddCircle.valleePoussinKernel (T := 2 * Real.pi) 1 from
      funext fun t ↦ by simp [dyadicDlvpKernel_def, hn]]
    exact AddCircle.continuous_valleePoussinKernel 1
  · rw [show dyadicDlvpKernel n = fun t ↦ AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ n) t
        - AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ (n - 1)) t from
      funext fun t ↦ by simp [dyadicDlvpKernel_def, hn]]
    exact (AddCircle.continuous_valleePoussinKernel _).sub
      (AddCircle.continuous_valleePoussinKernel _)

/-- Exact Fourier coefficients of `dyadicDlvpKernel n` equal `AddCircle.dyadicWeight n k`. -/
theorem fourierCoeff_dyadicDlvpKernel (n : ℕ) (k : ℤ) :
    fourierCoeff (dyadicDlvpKernel n) k = (AddCircle.dyadicWeight n k : ℂ) := by
  by_cases hn : n = 0
  · subst hn
    rw [show dyadicDlvpKernel 0 = AddCircle.valleePoussinKernel (T := 2 * Real.pi) 1 from
        funext fun t ↦ by simp [dyadicDlvpKernel_def],
      AddCircle.fourierCoeff_valleePoussinKernel, AddCircle.dyadicWeight_def]; simp
  · have hint (m : ℕ) : Integrable (fun t : Torus1 ↦ _root_.fourier (T := 2 * Real.pi) (-k) t •
        AddCircle.valleePoussinKernel (T := 2 * Real.pi) m t) AddCircle.haarAddCircle :=
      ((_root_.fourier (-k)).continuous.smul
        (AddCircle.continuous_valleePoussinKernel m)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [show dyadicDlvpKernel n = fun t ↦ AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ n) t
        - AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ (n - 1)) t from
      funext fun t ↦ by simp [dyadicDlvpKernel_def, hn], fourierCoeff]
    simp_rw [smul_sub]
    rw [integral_sub (hint (2 ^ n)) (hint (2 ^ (n - 1)))]
    change fourierCoeff (AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ n)) k -
      fourierCoeff (AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ (n - 1))) k = _
    rw [AddCircle.fourierCoeff_valleePoussinKernel, AddCircle.fourierCoeff_valleePoussinKernel,
      AddCircle.dyadicWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn, Complex.ofReal_sub]

/-- Uniform $L^1$ bound $\int_{\mathbb{T}} |K_{2^n} - K_{2^{n-1}}| \, d\mu_1 \le 6$. -/
theorem integral_norm_dyadicDlvpKernel_le_six (n : ℕ) :
    ∫ t : Torus1, ‖dyadicDlvpKernel n t‖ ∂haarTorus1 ≤ 6 := by
  by_cases hn : n = 0
  · subst hn
    rw [show (fun t : Torus1 ↦ ‖dyadicDlvpKernel 0 t‖) =
        fun t ↦ ‖AddCircle.valleePoussinKernel (T := 2 * Real.pi) 1 t‖ from
      funext fun t ↦ by simp [dyadicDlvpKernel_def], haarTorus1_def]
    exact (AddCircle.integral_norm_valleePoussinKernel_le 1).trans (by norm_num)
  · have hint (m : ℕ) : Integrable (fun t : Torus1 ↦
        ‖AddCircle.valleePoussinKernel (T := 2 * Real.pi) m t‖) haarTorus1 :=
      (AddCircle.continuous_valleePoussinKernel m).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono : ∫ t : Torus1, ‖dyadicDlvpKernel n t‖ ∂haarTorus1 ≤
        ∫ t : Torus1, (‖AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ n) t‖ +
          ‖AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ (n - 1)) t‖) ∂haarTorus1 :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hint (2 ^ n)).add (hint (2 ^ (n - 1)))) (Filter.Eventually.of_forall fun t ↦ by
          dsimp only; rw [dyadicDlvpKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
          exact norm_sub_le _ _)
    rw [integral_add (hint (2 ^ n)) (hint (2 ^ (n - 1))), haarTorus1_def] at hmono
    rw [haarTorus1_def]
    linarith [AddCircle.integral_norm_valleePoussinKernel_le (T := 2 * Real.pi) (2 ^ n),
      AddCircle.integral_norm_valleePoussinKernel_le (T := 2 * Real.pi) (2 ^ (n - 1))]

private lemma valleePoussinKernel_eq_sum {N : ℕ} (hN : 0 < N) (t : Torus1) :
    AddCircle.valleePoussinKernel (T := 2 * Real.pi) N t =
      ∑ k ∈ Finset.Ioo (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ),
        (AddCircle.valleePoussinWeight N k : ℂ) * _root_.fourier (T := 2 * Real.pi) k t := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  set S : Finset ℤ := Finset.Ioo (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ)
  have hF2 : AddCircle.circleFejerKernel (T := 2 * Real.pi) (2 * N) t =
      ∑ k ∈ S, ((max 0 (1 - |(k : ℝ)| / (2 * (N : ℝ))) : ℝ) : ℂ) *
        _root_.fourier (T := 2 * Real.pi) k t := by
    rw [AddCircle.circleFejerKernel_def]; dsimp only
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hle : |(k : ℝ)| ≤ 2 * (N : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
    rw [Nat.cast_mul, Nat.cast_ofNat,
      max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hle))]
  have hF1 : AddCircle.circleFejerKernel (T := 2 * Real.pi) N t =
      ∑ k ∈ S, ((max 0 (1 - |(k : ℝ)| / (N : ℝ)) : ℝ) : ℂ) *
        _root_.fourier (T := 2 * Real.pi) k t := by
    rw [AddCircle.circleFejerKernel_def]; dsimp only
    have hsub : Finset.Ioo (-(N : ℤ)) N ⊆ S := fun k hk ↦ by rw [Finset.mem_Ioo] at hk ⊢; omega
    have hEq : ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ((1 - |(k : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
          _root_.fourier (T := 2 * Real.pi) k t =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ((max 0 (1 - |(k : ℝ)| / (N : ℝ)) : ℝ) : ℂ) *
          _root_.fourier (T := 2 * Real.pi) k t := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ioo] at hk
      have hle : |(k : ℝ)| ≤ (N : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
      rw [max_eq_right (sub_nonneg.mpr ((div_le_one hNp).mpr hle))]
    rw [hEq]
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hge : (N : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast (by omega : N ≤ k.natAbs)
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div hNp).mpr hge)), Complex.ofReal_zero, zero_mul]
  rw [AddCircle.valleePoussinKernel_apply, hF2, hF1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddCircle.valleePoussinWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne']
  push_cast; ring

/-- Fourier expansion of `dyadicDlvpKernel n` supported on `dyadicFreqSet1 n`. -/
theorem dyadicDlvpKernel_eq_sum (n : ℕ) (t : Torus1) :
    dyadicDlvpKernel n t = ∑ k ∈ dyadicFreqSet1 n,
      (AddCircle.dyadicWeight n k : ℂ) * _root_.fourier (T := 2 * Real.pi) k t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hset : Finset.Ioo (-((2 * 1 : ℕ) : ℤ)) (2 * 1 : ℕ) = dyadicFreqSet1 0 := by
      ext k; simp only [Finset.mem_Ioo, mem_dyadicFreqSet1_zero, abs_le]; omega
    rw [dyadicDlvpKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      valleePoussinKernel_eq_sum one_pos, hset]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [AddCircle.dyadicWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · set S : Finset ℤ := Finset.Ioo (-((2 * 2 ^ n : ℕ) : ℤ)) (2 * 2 ^ n : ℕ)
    have hS : S = Finset.Ioo (-(2 ^ (n + 1) : ℤ)) (2 ^ (n + 1)) := by
      dsimp only [S]; congr 1 <;> push_cast <;> ring
    have hsub : Finset.Ioo (-((2 * 2 ^ (n - 1) : ℕ) : ℤ)) (2 * 2 ^ (n - 1) : ℕ) ⊆ S :=
      fun k hk ↦ by
        have hle : 2 * 2 ^ (n - 1) ≤ 2 * 2 ^ n :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Finset.mem_Ioo] at hk ⊢; omega
    have hVprev : AddCircle.valleePoussinKernel (T := 2 * Real.pi) (2 ^ (n - 1)) t =
        ∑ k ∈ S, (AddCircle.valleePoussinWeight (2 ^ (n - 1)) k : ℂ) *
          _root_.fourier (T := 2 * Real.pi) k t := by
      rw [valleePoussinKernel_eq_sum (by positivity)]
      refine Finset.sum_subset hsub fun k _ hk ↦ ?_
      rw [Finset.mem_Ioo] at hk
      have hge : 2 * ((2 ^ (n - 1) : ℕ) : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast (by omega : 2 * 2 ^ (n - 1) ≤ k.natAbs)
      rw [AddCircle.valleePoussinWeight_of_two_mul_le_abs (2 ^ (n - 1)) hge,
        Complex.ofReal_zero, zero_mul]
    rw [dyadicDlvpKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne',
      valleePoussinKernel_eq_sum (by positivity), hVprev, ← Finset.sum_sub_distrib]
    have hdiff : ∑ k ∈ S, ((AddCircle.valleePoussinWeight (2 ^ n) k : ℂ) *
          _root_.fourier (T := 2 * Real.pi) k t -
          (AddCircle.valleePoussinWeight (2 ^ (n - 1)) k : ℂ) *
            _root_.fourier (T := 2 * Real.pi) k t) =
        ∑ k ∈ S, (AddCircle.dyadicWeight n k : ℂ) * _root_.fourier (T := 2 * Real.pi) k t :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [AddCircle.dyadicWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne',
          Complex.ofReal_sub, sub_mul]
    rw [hdiff, hS]
    have hsubJ : dyadicFreqSet1 n ⊆ Finset.Ioo (-(2 ^ (n + 1) : ℤ)) (2 ^ (n + 1)) := by
      rw [dyadicFreqSet1_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
      exact Finset.filter_subset _ _
    exact (Finset.sum_subset hsubJ fun k _ hk ↦ by
      rw [dyadicWeight_eq_zero_of_not_mem hk, Complex.ofReal_zero, zero_mul]).symm

/-- Multivariate dyadic frequency box $J_{\mathbf{n}} = \prod_{i=1}^d J_{n_i}$. -/
def dyadicFreqSet {d : ℕ} (n : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ dyadicFreqSet1 (n i)

theorem dyadicFreqSet_def {d : ℕ} (n : Fin d → ℕ) :
    dyadicFreqSet n = Fintype.piFinset fun i ↦ dyadicFreqSet1 (n i) := by rfl

theorem mem_dyadicFreqSet {d : ℕ} {n : Fin d → ℕ} {k : Fin d → ℤ} :
    k ∈ dyadicFreqSet n ↔ ∀ i : Fin d, k i ∈ dyadicFreqSet1 (n i) := Fintype.mem_piFinset

/-- Multivariate tensor-product dyadic de la Vallée Poussin kernel on $\mathbb{T}^d$. -/
def dyadicDlvpKernelMulti {d : ℕ} (n : Fin d → ℕ) (t : Torus d) : ℂ :=
  ∏ i : Fin d, dyadicDlvpKernel (n i) (t i)

theorem dyadicDlvpKernelMulti_def {d : ℕ} (n : Fin d → ℕ) (t : Torus d) :
    dyadicDlvpKernelMulti n t = ∏ i : Fin d, dyadicDlvpKernel (n i) (t i) := by rfl

/-- Continuity of `dyadicDlvpKernelMulti n` on $\mathbb{T}^d$. -/
@[fun_prop]
theorem continuous_dyadicDlvpKernelMulti {d : ℕ} (n : Fin d → ℕ) :
    Continuous (dyadicDlvpKernelMulti n) := by
  rw [show dyadicDlvpKernelMulti n = fun t ↦ ∏ i : Fin d, dyadicDlvpKernel (n i) (t i) from rfl]
  fun_prop

private lemma dyadicDlvpKernelMulti_eq_sum {d : ℕ} (n : Fin d → ℕ) (t : Torus d) :
    dyadicDlvpKernelMulti n t = ∑ k ∈ dyadicFreqSet n,
      ((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) * trigMonomial k t := by
  rw [dyadicDlvpKernelMulti_def]
  simp_rw [dyadicDlvpKernel_eq_sum]
  rw [Finset.prod_univ_sum, dyadicFreqSet_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod, trigMonomial_apply]

private lemma integral_norm_dyadicDlvpKernelMulti_le {d : ℕ} (n : Fin d → ℕ) :
    ∫ t : Torus d, ‖dyadicDlvpKernelMulti n t‖ ∂(haarTorus d) ≤ (6 : ℝ) ^ d := by
  have hnorm : (fun t : Torus d ↦ ‖dyadicDlvpKernelMulti n t‖) =
      fun t ↦ ∏ i : Fin d, ‖dyadicDlvpKernel (n i) (t i)‖ :=
    funext fun t ↦ by rw [dyadicDlvpKernelMulti_def, norm_prod]
  rw [hnorm, haarTorus_def, MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d ↦ haarTorus1) (fun i u ↦ ‖dyadicDlvpKernel (n i) u‖)]
  calc ∏ i : Fin d, ∫ u : Torus1, ‖dyadicDlvpKernel (n i) u‖ ∂haarTorus1
      ≤ ∏ _i : Fin d, (6 : ℝ) := Finset.prod_le_prod₀
        (fun i _ ↦ integral_nonneg (f := fun u : Torus1 ↦ ‖dyadicDlvpKernel (n i) u‖)
          fun _ ↦ norm_nonneg _)
        (fun i _ ↦ integral_norm_dyadicDlvpKernel_le_six (n i))
    _ = (6 : ℝ) ^ d := by simp

/-- The multivariate dyadic de la Vallée Poussin convolution operator on arbitrary functions
$f : \mathbb{T}^d \to \mathbb{C}$. -/
def dyadicPsiFun {d : ℕ} (n : Fin d → ℕ) (f : Torus d → ℂ) (x : Torus d) : ℂ :=
  ∫ t : Torus d, f (x - t) * dyadicDlvpKernelMulti n t ∂(haarTorus d)

theorem dyadicPsiFun_def {d : ℕ} (n : Fin d → ℕ) (f : Torus d → ℂ) (x : Torus d) :
    dyadicPsiFun n f x = ∫ t : Torus d, f (x - t) * dyadicDlvpKernelMulti n t ∂(haarTorus d) := by
  rfl

/-- Fourier-series expansion of `dyadicPsiFun n f` for integrable
$f : \mathbb{T}^d \to \mathbb{C}$. -/
theorem dyadicPsiFun_eq_sum {d : ℕ} (n : Fin d → ℕ) {f : Torus d → ℂ}
    (hf : Integrable f (haarTorus d)) (x : Torus d) :
    dyadicPsiFun n f x = ∑ k ∈ dyadicFreqSet n,
      (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) *
        fourierCoeffTorus f k) * trigMonomial k x := by
  rw [dyadicPsiFun_def]
  simp_rw [dyadicDlvpKernelMulti_eq_sum, Finset.mul_sum]
  have hint (k : Fin d → ℤ) : Integrable (fun t : Torus d ↦ f (x - t) *
      (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) * trigMonomial k t))
      (haarTorus d) := by
    have hbdd : Continuous (fun t : Torus d ↦
        ((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) * trigMonomial k t) :=
      continuous_const.mul (trigMonomial k).continuous
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hbdd.continuousOn
    exact (hf.comp_sub_left x).mul_bdd hbdd.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ hC t (Set.mem_univ t))
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∫ t : Torus d, f (x - t) *
        (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) * trigMonomial k t)
        ∂(haarTorus d) = ((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) *
        ∫ t : Torus d, f (x - t) * trigMonomial k t ∂(haarTorus d) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hterm]
  have hsub : ∫ t : Torus d, f (x - t) * trigMonomial k t ∂(haarTorus d) =
      ∫ u : Torus d, f u * trigMonomial k (x - u) ∂(haarTorus d) := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun u : Torus d ↦ f u * trigMonomial k (x - u)) (haarTorus d) x)
  rw [hsub, show (fun u : Torus d ↦ f u * trigMonomial k (x - u)) =
      fun u ↦ trigMonomial k x * (f u * star (trigMonomial k u)) from
    funext fun u ↦ by rw [trigMonomial_apply_sub]; ring,
    integral_const_mul, ← fourierCoeffTorus_def]
  ring

/-- The multivariate dyadic de la Vallée Poussin operator
$\Psi_{\mathbf{n}} : C(\mathbb{T}^d, \mathbb{C}) \to C(\mathbb{T}^d, \mathbb{C})$. -/
def dyadicPsi {d : ℕ} (n : Fin d → ℕ) (f : C(Torus d, ℂ)) : C(Torus d, ℂ) where
  toFun := dyadicPsiFun n f
  continuous_toFun := by
    have hf : Integrable (f : Torus d → ℂ) (haarTorus d) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show dyadicPsiFun n f = fun x ↦ ∑ k ∈ dyadicFreqSet n,
        (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) *
          fourierCoeffTorus f k) * trigMonomial k x from funext fun x ↦ dyadicPsiFun_eq_sum n hf x]
    fun_prop

theorem dyadicPsi_def {d : ℕ} (n : Fin d → ℕ) (f : C(Torus d, ℂ)) :
    (dyadicPsi n f : Torus d → ℂ) = dyadicPsiFun n f := by rfl

@[simp, grind =]
theorem dyadicPsi_apply {d : ℕ} (n : Fin d → ℕ) (f : C(Torus d, ℂ)) (x : Torus d) :
    dyadicPsi n f x = dyadicPsiFun n f x := by rfl

/-- Fourier polynomial representation of `dyadicPsi n f` in $C(\mathbb{T}^d, \mathbb{C})$. -/
theorem dyadicPsi_eq_sum {d : ℕ} (n : Fin d → ℕ) (f : C(Torus d, ℂ)) :
    dyadicPsi n f = ∑ k ∈ dyadicFreqSet n,
      (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) *
        fourierCoeffTorus f k) • trigMonomial k := by
  ext x
  have hf : Integrable (f : Torus d → ℂ) (haarTorus d) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dyadicPsi_apply, dyadicPsiFun_eq_sum n hf x, ContinuousMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Upper bound $N \le 2^{\lceil \log_2 N \rceil}$ for base-$2$ ceiling logarithm. -/
theorem le_two_pow_clog (N : ℕ) : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by omega) N

/-- Strict lower bound $2^{\lceil \log_2 N \rceil - 1} < N$ for every $N \ge 2$. -/
theorem two_pow_clog_sub_one_lt {N : ℕ} (hN : 2 ≤ N) : 2 ^ (Nat.clog 2 N - 1) < N := by
  refine Nat.pow_pred_clog_lt_self ?_ ?_; omega

/-- Dyadic de la Vallée Poussin reproduction on rectangular boxes: for $L = \lceil \log_2 N \rceil$
and $f \in \mathcal{T}([-N, N]^d)$, $f = \sum_{\mathbf{n} \in [L]_0^d} \Psi_{\mathbf{n}} f$. -/
theorem sum_dyadicPsi_eq {d N : ℕ} {f : C(Torus d, ℂ)}
    (hf : f ∈ trigPolySpace (boxSpectrum (fun _ : Fin d ↦ N))) :
    f = ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.clog 2 N + 1)),
      dyadicPsi n f := by
  classical
  set L : ℕ := Nat.clog 2 N
  set Q : Finset (Fin d → ℤ) := boxSpectrum (fun _ : Fin d ↦ N)
  have hpsi (n : Fin d → ℕ) : dyadicPsi n f = ∑ k ∈ Q,
      (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) *
        fourierCoeffTorus f k) • trigMonomial k := by
    rw [dyadicPsi_eq_sum]
    have h1 := Finset.sum_subset (Finset.subset_union_left (s₁ := dyadicFreqSet n) (s₂ := Q))
      (f := fun k ↦ (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) *
        fourierCoeffTorus f k) • trigMonomial k) fun k _ hkJ ↦ by
      rw [mem_dyadicFreqSet, not_forall] at hkJ; obtain ⟨i, hi⟩ := hkJ
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (dyadicWeight_eq_zero_of_not_mem hi),
        Complex.ofReal_zero, zero_mul, zero_smul]
    have h2 := Finset.sum_subset (Finset.subset_union_right (s₁ := dyadicFreqSet n) (s₂ := Q))
      (f := fun k ↦ (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) *
        fourierCoeffTorus f k) • trigMonomial k) fun k _ hkQ ↦ by
      rw [fourierCoeffTorus_eq_zero_of_not_mem hf hkQ, mul_zero, zero_smul]
    exact h1.trans h2.symm
  simp_rw [hpsi]
  rw [Finset.sum_comm]
  conv_lhs => rw [eq_sum_fourierCoeffTorus_of_mem_trigPolySpace hf]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [← Finset.sum_mul, ← Complex.ofReal_sum,
    Finset.sum_prod_piFinset (g := fun i r ↦ AddCircle.dyadicWeight r (k i))]
  have hone : ∏ i : Fin d, ∑ r ∈ Finset.range (L + 1), AddCircle.dyadicWeight r (k i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ AddCircle.sum_dyadicWeight_eq_one <| by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast ((mem_boxSpectrum.mp hk) i).trans (le_two_pow_clog N)
  rw [hone, Complex.ofReal_one, one_mul]

/-- For every $f \in C(\mathbb{T}^d, \mathbb{C})$, $\Psi_{\mathbf{n}} f$ lies in
$\mathcal{T}(J_{\mathbf{n}})$. -/
theorem dyadicPsi_mem_trigPolySpace {d : ℕ} (n : Fin d → ℕ) (f : C(Torus d, ℂ)) :
    dyadicPsi n f ∈ trigPolySpace (dyadicFreqSet n) :=
  mem_trigPolySpace_iff_exists_sum.mpr ⟨_, dyadicPsi_eq_sum n f⟩

/-- For every integrable $f : \mathbb{T}^d \to \mathbb{C}$, $\Psi_{\mathbf{n}} f$ agrees everywhere
with a trigonometric polynomial $P \in \mathcal{T}(J_{\mathbf{n}})$. -/
theorem dyadicPsiFun_exists_mem_trigPolySpace {d : ℕ} (n : Fin d → ℕ) {f : Torus d → ℂ}
    (hf : Integrable f (haarTorus d)) :
    ∃ P ∈ trigPolySpace (dyadicFreqSet n), (P : Torus d → ℂ) = dyadicPsiFun n f := by
  let P : C(Torus d, ℂ) := ∑ k ∈ dyadicFreqSet n,
    (((∏ i : Fin d, AddCircle.dyadicWeight (n i) (k i) : ℝ) : ℂ) *
      fourierCoeffTorus f k) • trigMonomial k
  refine ⟨P, mem_trigPolySpace_iff_exists_sum.mpr ⟨_, rfl⟩, funext fun x ↦ ?_⟩
  rw [dyadicPsiFun_eq_sum n hf x]; simp [P]

private lemma hasDerivAt_slice_and_norm_le {d : ℕ} {n : Fin d → ℕ} {P : C(Torus d, ℂ)}
    (hP : P ∈ trigPolySpace (dyadicFreqSet n)) (j : Fin d) (x : Torus d) (t : ℝ) :
    ∃ v : ℂ, HasDerivAt (fun s : ℝ ↦ P (Function.update x j (s : Torus1))) v t ∧
      ‖v‖ ≤ (2 ^ (n j + 1) : ℝ) * ‖P‖ := by
  let g : C(Torus1, ℂ) :=
    ⟨fun u ↦ P (Function.update x j u),
      P.continuous.comp (continuous_pi fun i ↦ by
        by_cases h : i = j
        · subst h; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne h]; exact continuous_const)⟩
  have hg_mem : g ∈ AddCircle.trigPolySubspace (2 * Real.pi) (2 ^ (n j + 1)) := by
    obtain ⟨c, rfl⟩ := mem_trigPolySpace_iff_exists_sum.mp hP
    have hgeq : g = ∑ k ∈ dyadicFreqSet n,
        (c k * ∏ i ∈ Finset.univ.erase j, _root_.fourier (T := 2 * Real.pi) (k i) (x i)) •
          _root_.fourier (T := 2 * Real.pi) (k j) := by
      ext u
      simp only [g, ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, trigMonomial_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
        Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
      ring
    rw [hgeq]
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ <|
      AddCircle.fourier_mem_trigPolySubspace <| by
        exact_mod_cast (abs_lt_two_pow_succ_of_mem_dyadicFreqSet1 (mem_dyadicFreqSet.mp hk j)).le
  let gSub : AddCircle.trigPolySubspace (2 * Real.pi) (2 ^ (n j + 1)) := ⟨g, hg_mem⟩
  refine ⟨(AddCircle.trigPolyDeriv (T := 2 * Real.pi) (2 ^ (n j + 1)) gSub : C(Torus1, ℂ))
      (t : Torus1), AddCircle.hasDerivAt_coe_trigPoly gSub t, ?_⟩
  have hgnorm : ‖g‖ ≤ ‖P‖ :=
    (ContinuousMap.norm_le g (norm_nonneg P)).mpr fun u ↦ P.norm_coe_le_norm (Function.update x j u)
  have hbern := AddCircle.norm_trigPolyDeriv_le (T := 2 * Real.pi) (2 ^ (n j + 1)) gSub
  rw [show 2 * Real.pi * ((2 ^ (n j + 1) : ℕ) : ℝ) / (2 * Real.pi) = (2 ^ (n j + 1) : ℝ) by
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']; push_cast; rfl] at hbern
  exact (((AddCircle.trigPolyDeriv (T := 2 * Real.pi) (2 ^ (n j + 1)) gSub :
    C(Torus1, ℂ)).norm_coe_le_norm _).trans hbern).trans
    (mul_le_mul_of_nonneg_left hgnorm (by positivity))

/-- Bernstein coordinate-derivative bound for `dyadicPsiFun n f` (integrable $f$):
$|\partial_j (\Psi_{\mathbf{n}} f)(x)| \le 2^{n_j + 1} \|P\|_\infty$. -/
theorem norm_deriv_dyadicPsiFun_le {d : ℕ} (n : Fin d → ℕ) {f : Torus d → ℂ} {P : C(Torus d, ℂ)}
    (hP : P ∈ trigPolySpace (dyadicFreqSet n)) (hPf : (P : Torus d → ℂ) = dyadicPsiFun n f)
    (j : Fin d) (x : Torus d) (t : ℝ) :
    ‖deriv (fun s : ℝ ↦ dyadicPsiFun n f (Function.update x j (s : Torus1))) t‖ ≤
      (2 ^ (n j + 1) : ℝ) * ‖P‖ := by
  obtain ⟨v, hv, hle⟩ := hasDerivAt_slice_and_norm_le hP j x t
  rw [show (fun s : ℝ ↦ dyadicPsiFun n f (Function.update x j (s : Torus1))) =
    fun s : ℝ ↦ P (Function.update x j (s : Torus1)) by rw [← hPf], hv.deriv]
  exact hle

/-- Bernstein coordinate-derivative bound for `dyadicPsi n f` ($f \in C(\mathbb{T}^d, \mathbb{C})$):
$|\partial_j (\Psi_{\mathbf{n}} f)(x)| \le 2^{n_j + 1} \|\Psi_{\mathbf{n}} f\|_\infty$. -/
theorem norm_deriv_dyadicPsi_le {d : ℕ} (n : Fin d → ℕ) (f : C(Torus d, ℂ)) (j : Fin d)
    (x : Torus d) (t : ℝ) :
    ‖deriv (fun s : ℝ ↦ dyadicPsi n f (Function.update x j (s : Torus1))) t‖ ≤
      (2 ^ (n j + 1) : ℝ) * ‖dyadicPsi n f‖ :=
  norm_deriv_dyadicPsiFun_le n (dyadicPsi_mem_trigPolySpace n f) rfl j x t

/-- Uniform $L^p$ stability of $\Psi_{\mathbf{n}}$ for all $1 \le p \le \infty$ with $A = 6$:
$\|\Psi_{\mathbf{n}} f\|_p \le 6^d \|f\|_p$. -/
theorem eLpNorm_dyadicPsiFun_le {d : ℕ} (n : Fin d → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Torus d → ℂ} (hf : AEStronglyMeasurable f (haarTorus d)) :
    eLpNorm (dyadicPsiFun n f) p (haarTorus d) ≤
      ENNReal.ofReal ((6 : ℝ) ^ d) * eLpNorm f p (haarTorus d) := by
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  have hconv : dyadicPsiFun n f = (dyadicDlvpKernelMulti n ⋆[L, haarTorus d] f) := funext fun x ↦ by
    rw [dyadicPsiFun_def, MeasureTheory.convolution_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
  have hK_int : Integrable (dyadicDlvpKernelMulti n) (haarTorus d) :=
    (continuous_dyadicDlvpKernelMulti n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL : ‖L‖ₑ ≤ 1 := by
    change (‖L‖₊ : ℝ≥0∞) ≤ ((1 : ℝ≥0) : ℝ≥0∞)
    exact_mod_cast ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  have hK1 : eLpNorm (dyadicDlvpKernelMulti n) 1 (haarTorus d) ≤ ENNReal.ofReal ((6 : ℝ) ^ d) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK_int]
    exact ENNReal.ofReal_le_ofReal (integral_norm_dyadicDlvpKernelMulti_le n)
  rw [hconv]
  calc eLpNorm (dyadicDlvpKernelMulti n ⋆[L, haarTorus d] f) p (haarTorus d)
      ≤ ‖L‖ₑ * eLpNorm (dyadicDlvpKernelMulti n) 1 (haarTorus d) * eLpNorm f p (haarTorus d) :=
        MeasureTheory.eLpNorm_convolution_le L hK_int.aestronglyMeasurable hf hp
    _ ≤ 1 * ENNReal.ofReal ((6 : ℝ) ^ d) * eLpNorm f p (haarTorus d) := by gcongr
    _ = ENNReal.ofReal ((6 : ℝ) ^ d) * eLpNorm f p (haarTorus d) := by rw [one_mul]

/-- Uniform-norm stability of $\Psi_{\mathbf{n}}$ on $C(\mathbb{T}^d, \mathbb{C})$:
$\|\Psi_{\mathbf{n}} f\|_\infty \le 6^d \|f\|_\infty$. -/
theorem norm_dyadicPsi_le {d : ℕ} (n : Fin d → ℕ) (f : C(Torus d, ℂ)) :
    ‖dyadicPsi n f‖ ≤ (6 : ℝ) ^ d * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [dyadicPsi_apply, dyadicPsiFun_def]
  have hint : Integrable (fun t : Torus d ↦ ‖f‖ * ‖dyadicDlvpKernelMulti n t‖) (haarTorus d) :=
    ((continuous_dyadicDlvpKernelMulti n).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul ‖f‖
  calc ‖∫ t : Torus d, f (x - t) * dyadicDlvpKernelMulti n t ∂(haarTorus d)‖
      ≤ ∫ t : Torus d, ‖f (x - t) * dyadicDlvpKernelMulti n t‖ ∂(haarTorus d) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : Torus d, ‖f‖ * ‖dyadicDlvpKernelMulti n t‖ ∂(haarTorus d) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint
          (Filter.Eventually.of_forall fun t ↦ by
            dsimp only; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (x - t)) (norm_nonneg _))
    _ = ‖f‖ * ∫ t : Torus d, ‖dyadicDlvpKernelMulti n t‖ ∂(haarTorus d) := integral_const_mul _ _
    _ ≤ ‖f‖ * (6 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left (integral_norm_dyadicDlvpKernelMulti_le n) (norm_nonneg f)
    _ = (6 : ℝ) ^ d * ‖f‖ := mul_comm _ _

end DyadicValleePoussin

/-! ### 3. Cellwise Oscillation and Active-Simplex Geometry (Lemmas 7.2–7.4) -/

section CellwiseAndSimplex

private lemma sum_fin_sub {E : Type*} [AddCommGroup E] :
    ∀ {d : ℕ} (g : Fin (d + 1) → E),
      ∑ j : Fin d, (g j.castSucc - g j.succ) = g 0 - g (Fin.last d)
  | 0, g => by simp [Fin.last]
  | d + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hcomm : ∀ i : Fin d, i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
    simp_rw [hcomm]
    rw [sum_fin_sub (fun k : Fin (d + 1) ↦ g k.castSucc)]
    change (g 0 - g (Fin.last d).castSucc) + (g (Fin.last d).castSucc - g (Fin.last (d + 1))) = _
    abel

/-- Cellwise oscillation bound: if $x, y \in \mathbb{T}^d$ lie in the same box of
$\mathcal{D}_{\mathbf{n}}$, then
$|\Psi_{\mathbf{n}} f(x) - \Psi_{\mathbf{n}} f(y)| \le (2\pi d \cdot 6^d / \ell_0) \|f\|_\infty$. -/
theorem norm_dyadicPsi_sub_le_of_same_box {d ℓ₀ : ℕ} (hℓ : 1 ≤ ℓ₀) (n : Fin d → ℕ)
    {x y : Torus d} (hxy : dyadicIndex ℓ₀ hℓ n x = dyadicIndex ℓ₀ hℓ n y) (f : C(Torus d, ℂ)) :
    ‖dyadicPsi n f x - dyadicPsi n f y‖ ≤
      (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ)) * ‖f‖ := by
  let z : Fin (d + 1) → Torus d := fun k i ↦ if (i : ℕ) < (k : ℕ) then y i else x i
  have htelesc : dyadicPsi n f x - dyadicPsi n f y =
      ∑ j : Fin d, (dyadicPsi n f (z j.castSucc) - dyadicPsi n f (z j.succ)) := by
    have hz0 : z 0 = x := funext fun i ↦ by simp [z]
    have hzlast : z (Fin.last d) = y := funext fun i ↦ by simp [z, i.isLt]
    rw [← hz0, ← hzlast, ← sum_fin_sub (fun k ↦ dyadicPsi n f (z k))]
  have hstep (j : Fin d) : ‖dyadicPsi n f (z j.castSucc) - dyadicPsi n f (z j.succ)‖ ≤
      (2 * Real.pi / (ℓ₀ : ℝ)) * ((6 : ℝ) ^ d * ‖f‖) := by
    let φ : ℝ → ℂ := fun s ↦ dyadicPsi n f (Function.update (z j.castSucc) j (s : Torus1))
    set tx : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (x j)).1
    set ty : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (y j)).1
    have hφx : φ tx = dyadicPsi n f (z j.castSucc) := by
      dsimp only [φ, tx]; rw [AddCircle.coe_equivIco]; congr 1; funext i
      by_cases hi : i = j
      · subst hi; simp [z]
      · simp [Function.update, hi]
    have hφy : φ ty = dyadicPsi n f (z j.succ) := by
      dsimp only [φ, ty]; rw [AddCircle.coe_equivIco]; congr 1; funext i
      by_cases hi : i = j
      · subst hi; simp [z]
      · have hiff : (i : ℕ) < (j : ℕ) ↔ (i : ℕ) < (j : ℕ) + 1 := by
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi (Fin.ext h); omega
        simp [Function.update, hi, z, hiff]
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := φ)
      (fun s _ ↦ (hasDerivAt_slice_and_norm_le (dyadicPsi_mem_trigPolySpace n f) j
        (z j.castSucc) s).choose_spec.1.differentiableAt)
      (fun s _ ↦ norm_deriv_dyadicPsi_le n f j (z j.castSucc) s)
      (Set.mem_univ ty) (Set.mem_univ tx)
    have hdist : ‖tx - ty‖ ≤ 2 * Real.pi / ((ℓ₀ * 2 ^ (n j + 1) : ℕ) : ℝ) := by
      rw [Real.norm_eq_abs]; exact abs_equivIco_sub_le_of_same_dyadicInterval hℓ (congrFun hxy j)
    have hpow_ne : ((2 ^ (n j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hℓ_ne : (ℓ₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ‖dyadicPsi n f (z j.castSucc) - dyadicPsi n f (z j.succ)‖
        = ‖φ tx - φ ty‖ := by rw [hφx, hφy]
      _ ≤ ((2 ^ (n j + 1) : ℝ) * ‖dyadicPsi n f‖) * ‖tx - ty‖ := hmvt
      _ ≤ ((2 ^ (n j + 1) : ℝ) * ‖dyadicPsi n f‖) *
            (2 * Real.pi / ((ℓ₀ * 2 ^ (n j + 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (2 * Real.pi / (ℓ₀ : ℝ)) * ‖dyadicPsi n f‖ := by
          push_cast; field_simp [hpow_ne, hℓ_ne]
      _ ≤ (2 * Real.pi / (ℓ₀ : ℝ)) * ((6 : ℝ) ^ d * ‖f‖) :=
          mul_le_mul_of_nonneg_left (norm_dyadicPsi_le n f) (by positivity)
  rw [htelesc]
  calc ‖∑ j : Fin d, (dyadicPsi n f (z j.castSucc) - dyadicPsi n f (z j.succ))‖
      ≤ ∑ j : Fin d, ‖dyadicPsi n f (z j.castSucc) - dyadicPsi n f (z j.succ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, (2 * Real.pi / (ℓ₀ : ℝ)) * ((6 : ℝ) ^ d * ‖f‖) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ)) * ‖f‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Hyperbolic-cross simplex containment: for $d \ge 1$ and $L = \lceil \log_2 N \rceil$,
if $\Gamma(N, d) \cap J_{\mathbf{n}} \ne \emptyset$ then $|\mathbf{n}|_1 < L + d$. -/
theorem sum_lt_of_inter_hyperbolicCross_nonempty {d N : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (h : (hyperbolicCross N d ∩ dyadicFreqSet n).Nonempty) :
    ∑ i : Fin d, n i < Nat.clog 2 N + d := by
  obtain ⟨k, hk⟩ := h
  rw [Finset.mem_inter, mem_hyperbolicCross, mem_dyadicFreqSet] at hk
  have hlt (i : Fin d) : 2 ^ n i < 2 * max (k i).natAbs 1 := by
    rcases Nat.eq_zero_or_pos (n i) with hi0 | hipos
    · have : 1 ≤ max (k i).natAbs 1 := le_max_right _ _; rw [hi0, pow_zero]; omega
    · have hnat : 2 ^ (n i - 1) < (k i).natAbs := by
        have : ((2 ^ (n i - 1) : ℕ) : ℤ) < ((k i).natAbs : ℤ) := by
          simpa [Int.natCast_natAbs] using ((mem_dyadicFreqSet1_pos hipos).mp (hk.2 i)).1
        exact_mod_cast this
      have hpow : 2 ^ n i = 2 * 2 ^ (n i - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hipos]
      have : (k i).natAbs ≤ max (k i).natAbs 1 := le_max_left _ _; omega
  let i₀ : Fin d := ⟨0, hd⟩
  have hprod_lt : ∏ i : Fin d, 2 ^ n i < ∏ i : Fin d, (2 * max (k i).natAbs 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, 2 ^ n i ≤
        ∏ i ∈ Finset.univ.erase i₀, (2 * max (k i).natAbs 1) :=
      Finset.prod_le_prod fun i _ ↦ (hlt i).le
    have hpos : 0 < ∏ i ∈ Finset.univ.erase i₀, 2 ^ n i :=
      Finset.prod_pos fun i _ ↦ by positivity
    exact Nat.mul_lt_mul_of_lt_of_le' (hlt i₀) hrest hpos
  have hpow_lt : 2 ^ (∑ i : Fin d, n i) < 2 ^ (Nat.clog 2 N + d) := by
    calc 2 ^ (∑ i : Fin d, n i)
        = ∏ i : Fin d, 2 ^ n i := (Finset.prod_pow_eq_pow_sum Finset.univ n 2).symm
      _ < ∏ i : Fin d, (2 * max (k i).natAbs 1) := hprod_lt
      _ = 2 ^ d * ∏ i : Fin d, max (k i).natAbs 1 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 ^ d * N := Nat.mul_le_mul_left _ hk.1
      _ ≤ 2 ^ d * 2 ^ Nat.clog 2 N := Nat.mul_le_mul_left _ (le_two_pow_clog N)
      _ = 2 ^ (Nat.clog 2 N + d) := by rw [← pow_add, add_comm]
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt

/-- Vanishing outside the active simplex: for $f \in \mathcal{T}(N, d)$ ($d \ge 1$),
$\Psi_{\mathbf{n}} f = 0$ whenever $|\mathbf{n}|_1 \ge \lceil \log_2 N \rceil + d$. -/
theorem dyadicPsi_eq_zero_of_sum_ge {d N : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : Nat.clog 2 N + d ≤ ∑ i : Fin d, n i) {f : C(Torus d, ℂ)}
    (hf : f ∈ hcTrigPolySpace N d) : dyadicPsi n f = 0 := by
  rw [dyadicPsi_eq_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hnotmem : k ∉ hyperbolicCross N d := fun hmem ↦ (not_lt_of_ge hn) <|
    sum_lt_of_inter_hyperbolicCross_nonempty hd ⟨k, Finset.mem_inter.mpr ⟨hmem, hk⟩⟩
  rw [fourierCoeffTorus_eq_zero_of_not_mem (hcTrigPolySpace_def N d ▸ hf) hnotmem,
    mul_zero, zero_smul]

/-- The active simplex $M_{L+d} = \{\mathbf{n} \in [L]_0^d : |\mathbf{n}|_1 < L + d\}$. -/
def activeSimplex (d L : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (L + 1)).filter fun n ↦ ∑ i : Fin d, n i < L + d

theorem activeSimplex_def (d L : ℕ) : activeSimplex d L =
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (L + 1)).filter
      fun n ↦ ∑ i : Fin d, n i < L + d := by rfl

theorem mem_activeSimplex {d L : ℕ} {n : Fin d → ℕ} :
    n ∈ activeSimplex d L ↔ (∀ i : Fin d, n i ≤ L) ∧ ∑ i : Fin d, n i < L + d := by
  simp only [activeSimplex_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

/-- The simplex boundary $S_{L+d} = \{\mathbf{n} \in [L]_0^d : |\mathbf{n}|_1 = L + d\}$. -/
def simplexBoundary (d L : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (L + 1)).filter fun n ↦ ∑ i : Fin d, n i = L + d

theorem simplexBoundary_def (d L : ℕ) : simplexBoundary d L =
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (L + 1)).filter
      fun n ↦ ∑ i : Fin d, n i = L + d := by rfl

theorem mem_simplexBoundary {d L : ℕ} {n : Fin d → ℕ} :
    n ∈ simplexBoundary d L ↔ (∀ i : Fin d, n i ≤ L) ∧ ∑ i : Fin d, n i = L + d := by
  simp only [simplexBoundary_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

/-- Active-simplex decomposition for $f \in \mathcal{T}(N, d)$ ($d \ge 1$,
$L = \lceil \log_2 N \rceil$): $f = \sum_{\mathbf{n} \in M_{L+d}} \Psi_{\mathbf{n}} f$. -/
theorem sum_activeSimplex_dyadicPsi_eq {d N : ℕ} (hd : 1 ≤ d) {f : C(Torus d, ℂ)}
    (hf : f ∈ hcTrigPolySpace N d) :
    f = ∑ n ∈ activeSimplex d (Nat.clog 2 N), dyadicPsi n f := by
  have hbox : f ∈ trigPolySpace (boxSpectrum (fun _ : Fin d ↦ N)) :=
    trigPolySpace_mono (hyperbolicCross_subset_boxSpectrum N d) (hcTrigPolySpace_def N d ▸ hf)
  conv_lhs => rw [sum_dyadicPsi_eq hbox]
  have hsub : activeSimplex d (Nat.clog 2 N) ⊆
      Fintype.piFinset fun _ : Fin d ↦ Finset.range (Nat.clog 2 N + 1) := by
    rw [activeSimplex_def]; exact Finset.filter_subset _ _
  symm
  refine Finset.sum_subset hsub fun n hn hnot ↦ ?_
  rw [activeSimplex_def, Finset.mem_filter, not_and_or] at hnot
  have hge : Nat.clog 2 N + d ≤ ∑ i : Fin d, n i :=
    le_of_not_gt (hnot.resolve_left fun h ↦ h hn)
  exact dyadicPsi_eq_zero_of_sum_ge hd hge hf

private lemma exists_mem_simplexBoundary_ge_aux {d L : ℕ} (hLd : L + d ≤ L * d) :
    ∀ g : ℕ, ∀ n : Fin d → ℕ, (∀ i : Fin d, n i ≤ L) → ∑ i : Fin d, n i ≤ L + d →
      L + d - ∑ i : Fin d, n i = g → ∃ m ∈ simplexBoundary d L, ∀ i : Fin d, n i ≤ m i := by
  intro g; induction g with
  | zero => intro n hn hle hgap; exact ⟨n, mem_simplexBoundary.mpr ⟨hn, by omega⟩, fun _ ↦ le_rfl⟩
  | succ r ih =>
    intro n hn hle hgap
    have hex : ∃ i₀ : Fin d, n i₀ < L := by
      by_contra hall; push Not at hall
      have hge : L * d ≤ ∑ i : Fin d, n i :=
        (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm] :
          L * d = ∑ _i : Fin d, L).trans_le (Finset.sum_le_sum fun i _ ↦ hall i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let n' : Fin d → ℕ := Function.update n i₀ (n i₀ + 1)
    have hn' : ∀ i : Fin d, n' i ≤ L := fun i ↦ by
      by_cases h : i = i₀
      · subst h; simp only [n', Function.update_self]; omega
      · simp only [n', Function.update_of_ne h]; exact hn i
    have hsum' : ∑ i : Fin d, n' i = (∑ i : Fin d, n i) + 1 := by
      have hupd := Finset.sum_update_of_mem (Finset.mem_univ i₀) n (n i₀ + 1)
      rw [Finset.sdiff_singleton_eq_erase] at hupd
      have hsplit := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i₀)
      dsimp only [n']; omega
    obtain ⟨m, hm, hle'⟩ := ih n' hn' (by omega) (by omega)
    refine ⟨m, hm, fun i ↦ (?_ : n i ≤ n' i).trans (hle' i)⟩
    by_cases h : i = i₀
    · subst h; simp [n']
    · simp [n', Function.update_of_ne h]

/-- Dominating boundary multi-index: for $d \ge 2$ and $L \ge 2$, every
$\mathbf{n} \in M_{L+d}$ is dominated coordinatewise by some $\mathbf{m} \in S_{L+d}$. -/
theorem exists_mem_simplexBoundary_ge {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) {n : Fin d → ℕ}
    (hn : n ∈ activeSimplex d L) :
    ∃ m ∈ simplexBoundary d L, ∀ i : Fin d, n i ≤ m i := by
  obtain ⟨hn_le, hn_lt⟩ := mem_activeSimplex.mp hn
  exact exists_mem_simplexBoundary_ge_aux (by nlinarith) (L + d - ∑ i : Fin d, n i) n
    hn_le hn_lt.le rfl

end CellwiseAndSimplex

end

end

end Papers.arxiv_2610_07679
