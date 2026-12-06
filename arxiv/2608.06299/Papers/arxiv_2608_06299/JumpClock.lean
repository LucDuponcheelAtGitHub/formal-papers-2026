module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06299.ShiftedStopping
public import Papers.arxiv_2608_06299.Slope

import Mathlib.FieldTheory.Finiteness
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Positive-Jump Clock Law, Uniform Jump Tail Bound, and Exact Two-Series Clock

This module proves the positive-jump clock law and uniform conditional jump tail estimate for
minimal common-denominator profiles of independent Haar-random fractional Laurent series in
$\mathfrak{p}^r$, together with the explicit two-series specialization ($r = 2$), adapted from
Sanghoon Kwon, *Exact Renewal Laws for Minimal Common-Denominator Profiles in Simultaneous
Laurent-Series Approximation* (`arXiv:2608.06299v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Epoch survival events and stopped measurability**: `jumpClockSurvival`,
  `jumpClockSurvival_def`, `mem_jumpClockSurvival_iff`, `jumpClockSurvival_one`,
  `mem_jumpClockSurvival_iff_hankelKernel_eq_bot`, and `measurableSet_jumpClockSurvival_stopped`.
- **Random-epoch hazard and positive-jump clock law**:
  `haarProd_inter_profileJump_eq_kernelGrowthEpoch`,
  `condExp_profileJump_eq_kernelGrowthEpoch`, `haarProd_inter_jumpClockSurvival_eq`,
  `condExp_jumpClockSurvival_eq`, `haarProd_inter_jumpClockIndex_eq`,
  `haarProd_real_inter_jumpClockIndex_eq`, `condExp_jumpClockIndex_eq`,
  `cond_real_jumpClockIndex_eq`, `condExp_jumpClockIndex_zero_eq`, and
  `sum_jumpClockWeight_eq_one`.
- **Uniform conditional jump tail estimate**: `cond_real_profileJump_ge_lt` and
  `cond_real_profileJump_ge_le`.
- **Exact two-series clock ($r = 2$)**: `condExp_jumpClockIndex_two_one`,
  `condExp_jumpClockIndex_two_two`, `cond_real_jumpClockIndex_two_one`,
  `cond_real_jumpClockIndex_two_two`, `profileJump_two_le`, `cond_real_profileJump_two_ge_lt`, and
  `cond_real_profileJump_two_ge_le`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 4 (`\label{thm:jump-clock}`, `\label{eq:jump-clock-law}`,
  `\label{eq:jump-deterministic-bound}`, `\label{eq:jump-tail}`, `\label{eq:column-hazard}`,
  `\label{eq:random-epoch-hazard}`): positive-jump clock law (`haarProd_inter_jumpClockIndex_eq`,
  `condExp_jumpClockIndex_eq`, `cond_real_jumpClockIndex_eq`, `condExp_jumpClockIndex_zero_eq`) and
  uniform conditional jump tail (`cond_real_profileJump_ge_lt`, `cond_real_profileJump_ge_le`).
- Section 4 (`\label{cor:r-two-clock}`): exact two-series clock (`condExp_jumpClockIndex_two_one`,
  `condExp_jumpClockIndex_two_two`, `cond_real_jumpClockIndex_two_one`,
  `cond_real_jumpClockIndex_two_two`, `profileJump_two_le`, `cond_real_profileJump_two_ge_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2608_06299

section SurvivalAndEpochAlgebra

/-- Survival event $E_{n, j} \subseteq \mathfrak{p}^r$ that the step-$n$ denominator update jumps
and survives strictly past the first $j - 1$ kernel-growth epochs ($E_{n, 1} = \{J_n^{(r)} = 1\}$
and $E_{n, j} = \{J_n^{(r)} = 1, \Delta_n^{(r)} > \tau_{n, j - 1}\}$ for $j \ge 2$). -/
def jumpClockSurvival {F : Type*} [Field F] {r : ℕ} (n j : ℕ) :
    Set (Fin r → LaurentSeries.FracIdeal F) :=
  {α | jumpInd (toLaurentVec α) n = 1 ∧
    (j = 1 ∨ kernelGrowthEpoch (toLaurentVec α) n (j - 1) < profileJump (toLaurentVec α) n)}

section

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

omit [Fintype F] in
/-- Definitional formula for `jumpClockSurvival`. -/
theorem jumpClockSurvival_def (n j : ℕ) :
    jumpClockSurvival (F := F) (r := r) n j =
      {α | jumpInd (toLaurentVec α) n = 1 ∧
        (j = 1 ∨ kernelGrowthEpoch (toLaurentVec α) n (j - 1) < profileJump (toLaurentVec α) n)} :=
  by rfl

omit [Fintype F] in
/-- Membership characterization for `jumpClockSurvival`. -/
@[simp, grind =] theorem mem_jumpClockSurvival_iff {n j : ℕ}
    {α : Fin r → LaurentSeries.FracIdeal F} :
    α ∈ jumpClockSurvival n j ↔
      jumpInd (toLaurentVec α) n = 1 ∧
        (j = 1 ∨ kernelGrowthEpoch (toLaurentVec α) n (j - 1) < profileJump (toLaurentVec α) n) :=
  by rfl

omit [Fintype F] in
/-- At $j = 1$, $E_{n, 1}$ is the jump event $\{J_n^{(r)} = 1\}$. -/
@[simp, grind =] theorem jumpClockSurvival_one (n : ℕ) :
    jumpClockSurvival (F := F) (r := r) n 1 =
      {α | jumpInd (toLaurentVec α) n = 1} := by
  ext α
  simp

omit [Fintype F] in
/-- Kernel characterization of $E_{n, j}$ ($j \ge 1$): $\alpha \in E_{n, j}$ if and only if the
depth-$(n + 1)$ stacked Hankel kernel at length $L_r(n) + (\tau_{n, j} - 1)$ is trivial. -/
theorem mem_jumpClockSurvival_iff_hankelKernel_eq_bot {n j : ℕ} (hj : 1 ≤ j)
    {α : Fin r → LaurentSeries.FracIdeal F} :
    α ∈ jumpClockSurvival n j ↔
      hankelKernel (toLaurentVec α) (n + 1)
        (minDenomLen (toLaurentVec α) n + (kernelGrowthEpoch (toLaurentVec α) n j - 1)) = ⊥ := by
  rw [mem_jumpClockSurvival_iff]
  set β := toLaurentVec α
  set d := minDenomLen β n
  set m := kernelGrowthEpoch β n j
  have hm_pos : 1 ≤ m := one_le_kernelGrowthEpoch β n hj
  have hdΔ : d + profileJump β n = minDenomLen β (n + 1) := minDenomLen_add_profileJump β n
  constructor
  · rintro ⟨hjump, hsurv⟩
    obtain ⟨i, ⟨hi_mem, hΔ_eq⟩, -⟩ := existsUnique_jumpClock β hjump
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
    have hji : j ≤ i := by
      rcases hsurv with rfl | hlt
      · exact hi1
      · by_cases hj1 : j = 1
        · omega
        · have hjm1 : 1 ≤ j - 1 := by omega
          have hlt' : kernelGrowthEpoch β n (j - 1) < kernelGrowthEpoch β n i := hΔ_eq ▸ hlt
          have hij : j - 1 < i :=
            (strictMonoOn_kernelGrowthEpoch β n).lt_iff_lt hjm1 hi1 |>.mp hlt'
          omega
    have hm_le : m ≤ profileJump β n := by
      rw [hΔ_eq]
      exact (strictMonoOn_kernelGrowthEpoch β n).monotoneOn hj hi1 hji
    exact hankelKernel_eq_bot_of_lt_minDenomLen β (by omega)
  · intro hbot
    have hlt_min : d + (m - 1) < minDenomLen β (n + 1) := by
      by_contra hge
      exact minDenomLen_le_iff.mp (not_lt.mp hge) hbot
    have hm_le : m ≤ profileJump β n := by omega
    have hjump : jumpInd β n = 1 := profileJump_pos_iff.mp (by omega)
    refine ⟨hjump, ?_⟩
    by_cases hj1 : j = 1
    · exact Or.inl hj1
    · right
      have hjm1 : 1 ≤ j - 1 := by omega
      have hlt_m : kernelGrowthEpoch β n (j - 1) < m :=
        strictMonoOn_kernelGrowthEpoch β n hjm1 hj (by omega)
      omega

omit [Fintype F] in
private theorem profileJump_eq_kernelGrowthEpoch_subset_survival {n j : ℕ} (hj : 1 ≤ j) :
    {α : Fin r → LaurentSeries.FracIdeal F |
      profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j} ⊆
      jumpClockSurvival n j := by
  intro α hΔ
  simp only [Set.mem_ofPred_eq] at hΔ
  have hm_pos := one_le_kernelGrowthEpoch (toLaurentVec α) n hj
  have hjump : jumpInd (toLaurentVec α) n = 1 := profileJump_pos_iff.mp (by omega)
  rw [mem_jumpClockSurvival_iff]
  refine ⟨hjump, ?_⟩
  by_cases hj1 : j = 1
  · exact Or.inl hj1
  · right
    have hjm1 : 1 ≤ j - 1 := by omega
    rw [hΔ]
    exact strictMonoOn_kernelGrowthEpoch (toLaurentVec α) n hjm1 hj (by omega)

omit [Fintype F] in
private theorem jumpClockIndex_eq_set_eq_profileJump_eq {n j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    {α : Fin r → LaurentSeries.FracIdeal F | jumpClockIndex (toLaurentVec α) n = j} =
      {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j} := by
  ext α
  simp only [Set.mem_ofPred_eq,
    jumpClockIndex_eq_iff_of_mem_Icc (Finset.mem_Icc.mpr ⟨hj1, hjr⟩)]
  refine ⟨fun h ↦ h.2, fun hΔ ↦ ⟨?_, hΔ⟩⟩
  have hm_pos := one_le_kernelGrowthEpoch (toLaurentVec α) n hj1
  exact profileJump_pos_iff.mp (by omega)

omit [Fintype F] in
private theorem disjoint_profileJump_eq_and_survival_succ (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Disjoint
      {α : Fin r → LaurentSeries.FracIdeal F |
        profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j}
      (jumpClockSurvival n (j + 1)) := by
  refine Set.disjoint_left.mpr fun α hΔ hsurv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hΔ
  rw [mem_jumpClockSurvival_iff, Nat.add_sub_cancel] at hsurv
  rcases hsurv.2 with h1 | hlt <;> omega

omit [Fintype F] in
private theorem jumpClockSurvival_eq_union_succ {n j : ℕ} (hj : 1 ≤ j) :
    jumpClockSurvival (F := F) (r := r) n j =
      {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j} ∪
        jumpClockSurvival n (j + 1) := by
  ext α
  constructor
  · intro hsurv
    have hbot := (mem_jumpClockSurvival_iff_hankelKernel_eq_bot hj).mp hsurv
    have hlt_min : minDenomLen (toLaurentVec α) n +
        (kernelGrowthEpoch (toLaurentVec α) n j - 1) <
        minDenomLen (toLaurentVec α) (n + 1) := by
      by_contra hge
      exact minDenomLen_le_iff.mp (not_lt.mp hge) hbot
    have hdΔ := minDenomLen_add_profileJump (toLaurentVec α) n
    have hm_pos := one_le_kernelGrowthEpoch (toLaurentVec α) n hj
    have hm_le : kernelGrowthEpoch (toLaurentVec α) n j ≤ profileJump (toLaurentVec α) n := by
      omega
    rcases eq_or_lt_of_le hm_le with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr ⟨(mem_jumpClockSurvival_iff.mp hsurv).1,
        Or.inr (by rwa [Nat.add_sub_cancel])⟩
  · rintro (hΔ | hsurv_succ)
    · exact profileJump_eq_kernelGrowthEpoch_subset_survival hj hΔ
    · rw [mem_jumpClockSurvival_iff, Nat.add_sub_cancel] at hsurv_succ
      rcases hsurv_succ with ⟨hjump, h1 | hlt⟩
      · omega
      · rw [mem_jumpClockSurvival_iff]
        refine ⟨hjump, ?_⟩
        by_cases hj1 : j = 1
        · exact Or.inl hj1
        · have hjm1 : 1 ≤ j - 1 := by omega
          exact Or.inr ((strictMonoOn_kernelGrowthEpoch (toLaurentVec α) n hjm1 hj
            (by omega)).trans hlt)

/-- For every $j \ge 1$, the survival event $E_{n, j}$ belongs to the stopped $\sigma$-algebra
$\mathcal{G}_{n, \tau_{n, j}}$. -/
theorem measurableSet_jumpClockSurvival_stopped (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    MeasurableSet[(isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj).measurableSpace]
      (jumpClockSurvival n j) := by
  refine measurableSet_kernelGrowthEpoch_stopped_of_eq_on_coeffPrefix hj
    fun N α₁ α₂ hle hpre ↦ ?_
  obtain ⟨hD, _, hm⟩ := kernelGrowthEpoch_eq_of_stopHorizon_add_le hj hle hpre
  have hm_pos := one_le_kernelGrowthEpoch (toLaurentVec α₁) n hj
  have hadd := stopHorizon_add_one_eq (toLaurentVec α₁) n
  have hker := hankelKernel_eq_of_coeffPrefix_eq (n := n + 1)
    (d := minDenomLen (toLaurentVec α₁) n + (kernelGrowthEpoch (toLaurentVec α₁) n j - 1))
    (Or.inr (Or.inr (by omega))) hpre
  rw [mem_jumpClockSurvival_iff_hankelKernel_eq_bot hj,
    mem_jumpClockSurvival_iff_hankelKernel_eq_bot hj, ← hD, ← hm, hker]

omit [Fintype F] in
private theorem mem_degreeLT_of_mem_succ_coeff_zero {d : ℕ} {Q : Polynomial F}
    (hQ : Q ∈ Polynomial.degreeLT F (d + 1)) (hc : Q.coeff d = 0) :
    Q ∈ Polynomial.degreeLT F d := by
  by_cases hQ0 : Q = 0
  · subst hQ0; exact Submodule.zero_mem _
  · rw [mem_degreeLT_iff_denomLen_le hQ0, denomLen_apply] at hQ ⊢
    have hnd : Q.natDegree ≠ d := fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr hQ0
      (by rw [Polynomial.leadingCoeff, heq, hc])
    omega

omit [Fintype F] in
private theorem exists_monic_mem_hankelKernel_of_lt_finrank (α : Fin r → LaurentSeries F)
    (n d : ℕ)
    (hlt : Module.finrank F ↥(hankelKernel α n d) <
      Module.finrank F ↥(hankelKernel α n (d + 1))) :
    ∃ P : Polynomial F, P.Monic ∧ P.natDegree = d ∧ P ∈ hankelKernel α n (d + 1) := by
  have hex : ∃ Q ∈ hankelKernel α n (d + 1), Q.coeff d ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : hankelKernel α n (d + 1) ≤ hankelKernel α n d := by
      intro Q hQ
      have hQ' := mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp hQ
      exact mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mpr
        ⟨mem_degreeLT_of_mem_succ_coeff_zero hQ'.1 (hall Q hQ), hQ'.2⟩
    exact absurd (Submodule.finrank_mono hsub) (not_le.mpr hlt)
  rcases hex with ⟨Q, hQmem, hQc⟩
  let P : Polynomial F := (Q.coeff d)⁻¹ • Q
  have hPmem : P ∈ hankelKernel α n (d + 1) := Submodule.smul_mem _ _ hQmem
  have hPd : P.coeff d = 1 := by
    simp [P, inv_mul_cancel₀ hQc]
  have hP0 : P ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hPd, h0, Polynomial.coeff_zero])
  have hle_deg : P.natDegree ≤ d := by
    have hlen := (mem_degreeLT_iff_denomLen_le hP0).mp (hankelKernel_le_degreeLT α n _ hPmem)
    rw [denomLen_apply] at hlen
    omega
  have hge_deg : d ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hPd]; exact one_ne_zero)
  have hdeg : P.natDegree = d := le_antisymm hle_deg hge_deg
  have hmon : P.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, hPd]
  exact ⟨P, hmon, hdeg, hPmem⟩

private noncomputable def chooseEpochMonic (d : ℕ)
    (K : Submodule F (Polynomial F)) : Polynomial F := by
  classical
  exact if h : ∃ P : Polynomial F, P.Monic ∧ P.natDegree = d ∧ P ∈ K then h.choose else 0

private noncomputable def epochMonicPoly (α : Fin r → LaurentSeries F) (n j : ℕ) :
    Polynomial F :=
  chooseEpochMonic (minDenomLen α n + (kernelGrowthEpoch α n j - 1))
    (hankelKernel α n (minDenomLen α n + kernelGrowthEpoch α n j))

omit [Fintype F] in
private theorem epochMonicPoly_spec (α : Fin r → LaurentSeries F) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (epochMonicPoly α n j).Monic ∧
      (epochMonicPoly α n j).natDegree = minDenomLen α n + (kernelGrowthEpoch α n j - 1) ∧
      epochMonicPoly α n j ∈
        hankelKernel α n (minDenomLen α n + kernelGrowthEpoch α n j) := by
  classical
  have hm_pos := one_le_kernelGrowthEpoch α n hj
  set d := minDenomLen α n + (kernelGrowthEpoch α n j - 1)
  have hadd : d + 1 = minDenomLen α n + kernelGrowthEpoch α n j := by omega
  have hlt : Module.finrank F ↥(hankelKernel α n d) <
      Module.finrank F ↥(hankelKernel α n (d + 1)) := by
    rw [hadd, ← shiftedNullity_def, ← shiftedNullity_def,
      shiftedNullity_kernelGrowthEpoch_pred α n hj, shiftedNullity_kernelGrowthEpoch α n hj]
    omega
  have hex : ∃ P : Polynomial F, P.Monic ∧ P.natDegree = d ∧
      P ∈ hankelKernel α n (minDenomLen α n + kernelGrowthEpoch α n j) :=
    hadd ▸ exists_monic_mem_hankelKernel_of_lt_finrank α n d hlt
  have heq : epochMonicPoly α n j = hex.choose := by
    change (if h : ∃ P : Polynomial F, P.Monic ∧ P.natDegree = d ∧
      P ∈ hankelKernel α n (minDenomLen α n + kernelGrowthEpoch α n j) then h.choose else 0) = _
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact hex.choose_spec

omit [Fintype F] in
private theorem polyAtInf_smul_mul' (c : F) (Q : Polynomial F) (y : LaurentSeries F) :
    LaurentSeries.polyAtInf (c • Q) * y = c • (LaurentSeries.polyAtInf Q * y) := by
  rw [Polynomial.smul_eq_C_mul, map_mul, LaurentSeries.polyAtInf_C]
  ext m
  simp [HahnSeries.C_apply, smul_mul_assoc]

private noncomputable def epochResidualMap (α : Fin r → LaurentSeries F) (n j : ℕ) :
    ↥(hankelKernel α n (minDenomLen α n + (kernelGrowthEpoch α n j - 1))) →ₗ[F] (Fin r → F) where
  toFun Q i := (LaurentSeries.polyAtInf Q.1 * α i).coeff ((n : ℤ) + 1)
  map_add' P Q := by ext i; simp [add_mul]
  map_smul' c P := by
    ext i
    simp only [Submodule.coe_smul, polyAtInf_smul_mul', HahnSeries.coeff_smul, RingHom.id_apply,
      Pi.smul_apply]

private noncomputable def epochResidualRange (α : Fin r → LaurentSeries F) (n j : ℕ) :
    Submodule F (Fin r → F) :=
  LinearMap.range (epochResidualMap α n j)

private noncomputable def knownEpochSum (α : Fin r → LaurentSeries F) (n j : ℕ) : Fin r → F :=
  fun i ↦ ∑ k ∈ Finset.range (minDenomLen α n + (kernelGrowthEpoch α n j - 1)),
    (epochMonicPoly α n j).coeff k * (α i).coeff (((n + 1 + k : ℕ) : ℤ))

private noncomputable def epochTargetFinset (α : Fin r → LaurentSeries.FracIdeal F) (n j : ℕ) :
    Finset (Fin r → F) := by
  classical
  exact ((epochResidualRange (toLaurentVec α) n j : Set (Fin r → F)).toFinset).image
    (fun w ↦ w - knownEpochSum (toLaurentVec α) n j)

omit [Fintype F] in
private theorem epochMonicPoly_residual_eq_fresh_add_known
    (α : Fin r → LaurentSeries.FracIdeal F) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (fun i ↦ (LaurentSeries.polyAtInf (epochMonicPoly (toLaurentVec α) n j) *
      toLaurentVec α i).coeff ((n : ℤ) + 1)) =
      (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n +
        kernelGrowthEpoch (toLaurentVec α) n j)) +
        knownEpochSum (toLaurentVec α) n j := by
  obtain ⟨hmon, hdeg, hmem⟩ := epochMonicPoly_spec (toLaurentVec α) n hj
  set L := minDenomLen (toLaurentVec α) n + (kernelGrowthEpoch (toLaurentVec α) n j - 1)
  have hm_pos := one_le_kernelGrowthEpoch (toLaurentVec α) n hj
  have hL_succ : L + 1 = minDenomLen (toLaurentVec α) n + kernelGrowthEpoch (toLaurentVec α) n j :=
    by omega
  have hdegLT : epochMonicPoly (toLaurentVec α) n j ∈ Polynomial.degreeLT F (L + 1) := by
    rw [hL_succ]
    exact hankelKernel_le_degreeLT (toLaurentVec α) n _ hmem
  have hcoeffL : (epochMonicPoly (toLaurentVec α) n j).coeff L = 1 := by
    rw [← hdeg]
    exact hmon.coeff_natDegree
  ext i
  rw [Pi.add_apply, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega,
    negCoeff_polyAtInf_mul hdegLT (toLaurentVec α i) (n + 1),
    Fin.sum_univ_eq_sum_range (fun k ↦ (epochMonicPoly (toLaurentVec α) n j).coeff k *
      (toLaurentVec α i).coeff (((n + 1 + k : ℕ) : ℤ))),
    Finset.sum_range_succ, hcoeffL, one_mul, add_comm, knownEpochSum]
  congr 1
  have hstop := stopHorizon_add_one_eq (toLaurentVec α) n
  have hcast : (((n + 1 + L : ℕ) : ℤ)) =
      ((stopHorizon (toLaurentVec α) n + kernelGrowthEpoch (toLaurentVec α) n j : ℕ) : ℤ) + 1 := by
    omega
  rw [toLaurentVec_apply, hcast, ← LaurentSeries.FracIdeal.coeffNat_def]

omit [Fintype F] in
private theorem mem_hankelKernel_succ_depth_iff {α : Fin r → LaurentSeries F} {n d : ℕ}
    {P : Polynomial F} (hP : P ∈ hankelKernel α n d) :
    P ∈ hankelKernel α (n + 1) d ↔
      ∀ i : Fin r, (LaurentSeries.polyAtInf P * α i).coeff ((n : ℤ) + 1) = 0 := by
  have hP' := mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp hP
  rw [mem_hankelKernel_iff_commonCancelDepth hP'.1, coe_le_commonCancelDepth_iff]
  refine forall_congr' fun i ↦ ?_
  rw [coe_le_cancelLen_iff]
  constructor
  · intro h
    simpa [Nat.cast_add, Nat.cast_one] using h (n + 1) (by omega) le_rfl
  · intro h0 a ha1 han1
    by_cases han : a ≤ n
    · exact coe_le_cancelLen_iff.mp (coe_le_commonCancelDepth_iff.mp hP'.2 i) a ha1 han
    · obtain rfl : a = n + 1 := by omega
      simpa [Nat.cast_add, Nat.cast_one] using h0

private theorem card_epochTargetFinset_of_mem_survival {n j : ℕ} (hj : 1 ≤ j)
    {α : Fin r → LaurentSeries.FracIdeal F} (hsurv : α ∈ jumpClockSurvival n j) :
    (epochTargetFinset α n j).card = Fintype.card F ^ j := by
  classical
  have hbot := (mem_jumpClockSurvival_iff_hankelKernel_eq_bot hj).mp hsurv
  have hinj : Function.Injective (epochResidualMap (toLaurentVec α) n j) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro Q hQ
    rw [LinearMap.mem_ker] at hQ
    have h0 : ∀ i : Fin r,
        (LaurentSeries.polyAtInf Q.1 * toLaurentVec α i).coeff ((n : ℤ) + 1) = 0 :=
      funext_iff.mp hQ
    have hsucc := (mem_hankelKernel_succ_depth_iff Q.2).mpr h0
    rw [hbot, Submodule.mem_bot] at hsucc
    exact Subtype.ext hsucc
  have hfinrank : Module.finrank F ↥(epochResidualRange (toLaurentVec α) n j) = j := by
    rw [epochResidualRange,
      ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj),
      ← shiftedNullity_def, shiftedNullity_kernelGrowthEpoch_pred (toLaurentVec α) n hj]
  rw [epochTargetFinset, Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)]
  have hnc : Nat.card ↥(epochResidualRange (toLaurentVec α) n j) = Fintype.card F ^ j := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hfinrank]
  rw [← hnc, Nat.card_eq_fintype_card]
  exact Set.toFinset_card _ |>.trans (Fintype.card_congr (Equiv.refl _))

private theorem profileJump_eq_kernelGrowthEpoch_iff_mem_epochTargetFinset {n j : ℕ} (hj : 1 ≤ j)
    {α : Fin r → LaurentSeries.FracIdeal F} (hsurv : α ∈ jumpClockSurvival n j) :
    profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j ↔
      (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n +
        kernelGrowthEpoch (toLaurentVec α) n j)) ∈ epochTargetFinset α n j := by
  classical
  set β := toLaurentVec α
  set d := minDenomLen β n
  set m := kernelGrowthEpoch β n j
  set L := d + (m - 1)
  have hm_pos : 1 ≤ m := one_le_kernelGrowthEpoch β n hj
  have hL_succ : L + 1 = d + m := by omega
  have hbot := (mem_jumpClockSurvival_iff_hankelKernel_eq_bot hj).mp hsurv
  have hlt_min : L < minDenomLen β (n + 1) := by
    by_contra hge
    exact minDenomLen_le_iff.mp (not_lt.mp hge) hbot
  have hdΔ := minDenomLen_add_profileJump β n
  have hm_le : m ≤ profileJump β n := by omega
  obtain ⟨hmon, hdeg, hPmem⟩ := epochMonicPoly_spec β n hj
  set Pstar := epochMonicPoly β n j
  have hdegL : Pstar.natDegree = L := hdeg
  have hPcoeff : Pstar.coeff L = 1 := by
    rw [← hdegL]; exact hmon.coeff_natDegree
  have hΔ_iff_ne_bot : profileJump β n = m ↔ hankelKernel β (n + 1) (d + m) ≠ ⊥ := by
    rw [← minDenomLen_le_iff]
    omega
  have hne_bot_iff_exists : hankelKernel β (n + 1) (d + m) ≠ ⊥ ↔
      ∃ P₀ ∈ hankelKernel β n L, Pstar + P₀ ∈ hankelKernel β (n + 1) (d + m) := by
    constructor
    · intro hne
      obtain ⟨R, hRsucc, hR0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hRn : R ∈ hankelKernel β n (d + m) := hankelKernel_anti_depth β n _ hRsucc
      let c : F := R.coeff L
      have hc_ne : c ≠ 0 := fun hc0 ↦ hR0 <| by
        have hdegR : R ∈ Polynomial.degreeLT F (L + 1) := by
          rw [hL_succ]; exact hankelKernel_le_degreeLT β n _ hRn
        have hdegL := mem_degreeLT_of_mem_succ_coeff_zero hdegR hc0
        have hsuccL := (mem_hankelKernel_iff_commonCancelDepth hdegL).mpr
          (mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp hRsucc).2
        rwa [hbot, Submodule.mem_bot] at hsuccL
      let Q₀ : Polynomial F := c⁻¹ • R - Pstar
      have hQ₀_V : Q₀ ∈ hankelKernel β n (d + m) :=
        Submodule.sub_mem _ (Submodule.smul_mem _ _ hRn) hPmem
      have hQ₀_coeff : Q₀.coeff L = 0 := by
        simp [Q₀, c, hPcoeff, inv_mul_cancel₀ hc_ne]
      have hQ₀_U : Q₀ ∈ hankelKernel β n L := by
        have hQ₀' := mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp hQ₀_V
        have hdeg_succ : Q₀ ∈ Polynomial.degreeLT F (L + 1) := hL_succ.symm ▸ hQ₀'.1
        exact mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mpr
          ⟨mem_degreeLT_of_mem_succ_coeff_zero hdeg_succ hQ₀_coeff, hQ₀'.2⟩
      refine ⟨Q₀, hQ₀_U, ?_⟩
      have hsum : Pstar + Q₀ = c⁻¹ • R := by simp [Q₀]
      rw [hsum]
      exact Submodule.smul_mem _ _ hRsucc
    · rintro ⟨P₀, hP₀U, hsum_succ⟩ hbot_curr
      rw [hbot_curr, Submodule.mem_bot] at hsum_succ
      have hP₀_coeff : P₀.coeff L = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          (Polynomial.mem_degreeLT.mp (hankelKernel_le_degreeLT β n L hP₀U))
      have h1 : (Pstar + P₀).coeff L = 1 := by simp [hPcoeff, hP₀_coeff]
      rw [hsum_succ, Polynomial.coeff_zero] at h1
      exact zero_ne_one h1
  have hexists_iff_range :
      (∃ P₀ ∈ hankelKernel β n L, Pstar + P₀ ∈ hankelKernel β (n + 1) (d + m)) ↔
        (fun i ↦ (LaurentSeries.polyAtInf Pstar * β i).coeff ((n : ℤ) + 1)) ∈
          epochResidualRange β n j := by
    constructor
    · rintro ⟨P₀, hP₀U, hsum_succ⟩
      have hsum_n : Pstar + P₀ ∈ hankelKernel β n (d + m) :=
        Submodule.add_mem _ hPmem (hankelKernel_mono_len β n (by omega) hP₀U)
      have hzero := (mem_hankelKernel_succ_depth_iff hsum_n).mp hsum_succ
      refine ⟨⟨-P₀, Submodule.neg_mem _ hP₀U⟩, ?_⟩
      ext i
      have hi := hzero i
      simp only [map_add, add_mul, HahnSeries.coeff_add] at hi
      simp only [epochResidualMap, LinearMap.coe_mk, AddHom.coe_mk, map_neg, neg_mul,
        HahnSeries.coeff_neg]
      linear_combination -hi
    · rintro ⟨⟨Q₀, hQ₀U⟩, hQ₀_eq⟩
      refine ⟨-Q₀, Submodule.neg_mem _ hQ₀U, ?_⟩
      have hsum_n : Pstar + -Q₀ ∈ hankelKernel β n (d + m) :=
        Submodule.add_mem _ hPmem
          (hankelKernel_mono_len β n (by omega) (Submodule.neg_mem _ hQ₀U))
      refine (mem_hankelKernel_succ_depth_iff hsum_n).mpr fun i ↦ ?_
      have hi := congrFun hQ₀_eq i
      simp only [epochResidualMap, LinearMap.coe_mk, AddHom.coe_mk] at hi
      simp only [map_add, map_neg, add_mul, neg_mul, HahnSeries.coeff_add, HahnSeries.coeff_neg]
      linear_combination -hi
  have hres_eq := epochMonicPoly_residual_eq_fresh_add_known α n hj
  change (fun i ↦ (LaurentSeries.polyAtInf Pstar * β i).coeff ((n : ℤ) + 1)) =
    (fun i ↦ (α i).coeffNat (stopHorizon β n + m)) + knownEpochSum β n j at hres_eq
  rw [hΔ_iff_ne_bot, hne_bot_iff_exists, hexists_iff_range, hres_eq, epochTargetFinset]
  simp only [Finset.mem_image, Set.mem_toFinset, SetLike.mem_coe]
  constructor
  · intro hmem
    exact ⟨_, hmem, add_sub_cancel_right _ _⟩
  · rintro ⟨w, hw, hw_eq⟩
    have hadd : w = (fun i ↦ (α i).coeffNat (stopHorizon β n + m)) + knownEpochSum β n j :=
      eq_add_of_sub_eq hw_eq
    rwa [← hadd]

private theorem measurableSet_epochTargetFinset_eq (n : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (T : Finset (Fin r → F)) :
    MeasurableSet[(isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj).measurableSpace]
      {α : Fin r → LaurentSeries.FracIdeal F | epochTargetFinset α n j = T} := by
  have htarget_eq : ∀ (N : ℕ) (α₁ α₂ : Fin r → LaurentSeries.FracIdeal F),
      stopHorizon (toLaurentVec α₁) n + kernelGrowthEpoch (toLaurentVec α₁) n j ≤ N →
      coeffPrefix N α₁ = coeffPrefix N α₂ →
      epochTargetFinset α₁ n j = epochTargetFinset α₂ n j := by
    intro N α₁ α₂ hle hpre
    classical
    obtain ⟨hD, _, hm⟩ := kernelGrowthEpoch_eq_of_stopHorizon_add_le hj hle hpre
    set d := minDenomLen (toLaurentVec α₁) n
    set m := kernelGrowthEpoch (toLaurentVec α₁) n j
    have hm_pos : 1 ≤ m := one_le_kernelGrowthEpoch (toLaurentVec α₁) n hj
    have hstop := stopHorizon_add_one_eq (toLaurentVec α₁) n
    have hker_prev : hankelKernel (toLaurentVec α₁) n (d + (m - 1)) =
        hankelKernel (toLaurentVec α₂) n (d + (m - 1)) :=
      hankelKernel_eq_of_coeffPrefix_eq (Or.inr (Or.inr (by omega))) hpre
    have hker_curr : hankelKernel (toLaurentVec α₁) n (d + m) =
        hankelKernel (toLaurentVec α₂) n (d + m) :=
      hankelKernel_eq_of_coeffPrefix_eq (Or.inr (Or.inr (by omega))) hpre
    have hmonic : epochMonicPoly (toLaurentVec α₁) n j =
        epochMonicPoly (toLaurentVec α₂) n j := by
      rw [epochMonicPoly, epochMonicPoly, ← hD, ← hm, hker_curr]
    have hcoeff_poly : ∀ {P : Polynomial F}, P ∈ Polynomial.degreeLT F (d + (m - 1)) →
        ∀ i : Fin r,
          (LaurentSeries.polyAtInf P * toLaurentVec α₁ i).coeff ((n : ℤ) + 1) =
            (LaurentSeries.polyAtInf P * toLaurentVec α₂ i).coeff ((n : ℤ) + 1) := by
      intro P hP i
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega,
        negCoeff_polyAtInf_mul hP (toLaurentVec α₁ i) (n + 1),
        negCoeff_polyAtInf_mul hP (toLaurentVec α₂ i) (n + 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_toLaurentVec_eq_of_coeffPrefix_eq hpre i (by omega) (by omega)]
    have hrange : epochResidualRange (toLaurentVec α₁) n j =
        epochResidualRange (toLaurentVec α₂) n j := by
      ext v
      simp only [epochResidualRange, LinearMap.mem_range, Subtype.exists, epochResidualMap,
        LinearMap.coe_mk, AddHom.coe_mk, ← hD, ← hm]
      refine exists_congr fun P ↦ ?_
      rw [hker_prev]
      refine exists_congr fun hPU ↦ ?_
      have hPdeg := hankelKernel_le_degreeLT (toLaurentVec α₂) n _ hPU
      have hfun : (fun i ↦ (LaurentSeries.polyAtInf P * toLaurentVec α₁ i).coeff ((n : ℤ) + 1)) =
          fun i ↦ (LaurentSeries.polyAtInf P * toLaurentVec α₂ i).coeff ((n : ℤ) + 1) :=
        funext (hcoeff_poly hPdeg)
      rw [hfun]
    have hknown : knownEpochSum (toLaurentVec α₁) n j =
        knownEpochSum (toLaurentVec α₂) n j := by
      ext i
      simp only [knownEpochSum, ← hD, ← hm, hmonic]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [coeff_toLaurentVec_eq_of_coeffPrefix_eq hpre i (by omega) (by omega)]
    simp only [epochTargetFinset, hrange, hknown]
  refine measurableSet_kernelGrowthEpoch_stopped_of_eq_on_coeffPrefix hj
    fun N α₁ α₂ hle hpre ↦ ?_
  simp only [Set.mem_ofPred_eq, htarget_eq N α₁ α₂ hle hpre]

end

end SurvivalAndEpochAlgebra

section JumpClockLawAndTail

private theorem measurable_profileJump {F : Type*} [Field F] [Finite F] {r : ℕ} (n : ℕ) :
    Measurable (fun α : Fin r → LaurentSeries.FracIdeal F ↦ profileJump (toLaurentVec α) n) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hm_n : Measurable
      (fun α : Fin r → LaurentSeries.FracIdeal F ↦ minDenomLen (toLaurentVec α) n) :=
    fun s hs ↦ (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace_le _
      (measurable_minDenomLen n hs)
  have hm_succ : Measurable
      (fun α : Fin r → LaurentSeries.FracIdeal F ↦ minDenomLen (toLaurentVec α) (n + 1)) :=
    fun s hs ↦ (isStoppingTime_stopHorizon (F := F) (r := r) (n + 1)).measurableSpace_le _
      (measurable_minDenomLen (n + 1) hs)
  have hfun : (fun α : Fin r → LaurentSeries.FracIdeal F ↦ profileJump (toLaurentVec α) n) =
      (fun p : ℕ × ℕ ↦ p.1 - p.2) ∘
        fun α ↦ (minDenomLen (toLaurentVec α) (n + 1), minDenomLen (toLaurentVec α) n) := by
    ext α; exact profileJump_eq (toLaurentVec α) n
  rw [hfun]
  exact Measurable.of_discrete.comp (hm_succ.prodMk hm_n)

private theorem measurableSet_profileJump_eq_kernelGrowthEpoch {F : Type*} [Field F] [Finite F]
    {r : ℕ} (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F |
        profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j} := by
  let _ : Fintype F := Fintype.ofFinite F
  have hm_epoch : Measurable
      (fun α : Fin r → LaurentSeries.FracIdeal F ↦ kernelGrowthEpoch (toLaurentVec α) n j) :=
    fun s hs ↦ (isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj).measurableSpace_le _
      (measurable_kernelGrowthEpoch_stopped n hj hs)
  have heq : {α : Fin r → LaurentSeries.FracIdeal F |
      profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j} =
      (fun α ↦ (profileJump (toLaurentVec α) n, kernelGrowthEpoch (toLaurentVec α) n j)) ⁻¹'
        {p : ℕ × ℕ | p.1 = p.2} := by
    ext α; rfl
  rw [heq]
  exact ((measurable_profileJump n).prodMk hm_epoch) MeasurableSet.of_discrete

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

private theorem ennreal_card_pow_mul_inv_eq_zpow (j r : ℕ) :
    (Fintype.card F : ℝ≥0∞) ^ j * ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ =
      (Fintype.card F : ℝ≥0∞) ^ ((j : ℤ) - (r : ℤ)) := by
  have h0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := by positivity
  have htop : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.zpow_sub h0 htop, zpow_natCast, zpow_natCast]

omit [Field F] in
private theorem toReal_card_zpow (m : ℤ) :
    ((Fintype.card F : ℝ≥0∞) ^ m).toReal = (Fintype.card F : ℝ) ^ m := by
  cases m with
  | ofNat k =>
    simp [ENNReal.toReal_pow]
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast]

/-- Random-epoch failure factorization: for $j \ge 1$ and $A \in \mathcal{G}_{n, \tau_{n, j}}$,
$\mathbb{P}(A \cap \{\Delta_n^{(r)} = \tau_{n, j}\}) = q^{j - r} \mathbb{P}(A \cap E_{n, j})$. -/
theorem haarProd_inter_profileJump_eq_kernelGrowthEpoch (n : ℕ) {j : ℕ} (hj : 1 ≤ j)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj).measurableSpace]
      A) :
    haarProd F r
        (A ∩ {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j}) =
      (Fintype.card F : ℝ≥0∞) ^ ((j : ℤ) - (r : ℤ)) *
        haarProd F r (A ∩ jumpClockSurvival n j) := by
  classical
  let hτ := isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj
  set B := A ∩ jumpClockSurvival n j
  have hB_stopped : MeasurableSet[hτ.measurableSpace] B :=
    hA.inter (measurableSet_jumpClockSurvival_stopped n hj)
  have habsorb : A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
      profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j} =
      B ∩ {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j} := by
    ext α
    simp only [B, Set.mem_inter_iff]
    exact ⟨fun ⟨ha, hΔ⟩ ↦ ⟨⟨ha, profileJump_eq_kernelGrowthEpoch_subset_survival hj hΔ⟩, hΔ⟩,
      fun ⟨⟨ha, _⟩, hΔ⟩ ↦ ⟨ha, hΔ⟩⟩
  let 𝒯 : Finset (Finset (Fin r → F)) :=
    Finset.univ.filter fun T ↦ T.card = Fintype.card F ^ j
  have hBT_stopped : ∀ T : Finset (Fin r → F),
      MeasurableSet[hτ.measurableSpace] (B ∩ {α | epochTargetFinset α n j = T}) :=
    fun T ↦ hB_stopped.inter (measurableSet_epochTargetFinset_eq n hj T)
  have hBT_meas : ∀ T : Finset (Fin r → F),
      MeasurableSet (B ∩ {α | epochTargetFinset α n j = T}) :=
    fun T ↦ hτ.measurableSpace_le _ (hBT_stopped T)
  have hΔ_meas := measurableSet_profileJump_eq_kernelGrowthEpoch (F := F) (r := r) n hj
  have hB_union : B = ⋃ T ∈ 𝒯, (B ∩ {α | epochTargetFinset α n j = T}) := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, 𝒯, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hB ↦ ⟨epochTargetFinset α n j, card_epochTargetFinset_of_mem_survival hj hB.2,
      hB, rfl⟩, fun ⟨_, _, hB, _⟩ ↦ hB⟩
  have hdisjT : (𝒯 : Set (Finset (Fin r → F))).PairwiseDisjoint
      (fun T ↦ B ∩ {α : Fin r → LaurentSeries.FracIdeal F | epochTargetFinset α n j = T}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hdisjT_inter : (𝒯 : Set (Finset (Fin r → F))).PairwiseDisjoint
      (fun T ↦ (B ∩ {α : Fin r → LaurentSeries.FracIdeal F | epochTargetFinset α n j = T}) ∩
        {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j}) :=
    fun _ h₁ _ h₂ hne ↦ (hdisjT h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [habsorb]
  conv_lhs => rw [hB_union, Set.iUnion₂_inter]
  rw [measure_biUnion_finset hdisjT_inter (fun T _ ↦ (hBT_meas T).inter hΔ_meas)]
  conv_rhs => rw [hB_union, measure_biUnion_finset hdisjT (fun T _ ↦ hBT_meas T), Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTcard : T.card = Fintype.card F ^ j := (Finset.mem_filter.mp hT).2
  have hslice_union :
      (B ∩ {α : Fin r → LaurentSeries.FracIdeal F | epochTargetFinset α n j = T}) ∩
        {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j} =
      ⋃ a ∈ T, ((B ∩ {α | epochTargetFinset α n j = T}) ∩
        {α | (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n +
          kernelGrowthEpoch (toLaurentVec α) n j)) = a}) := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨hB, hTeq⟩, hΔ⟩
      have hmem := (profileJump_eq_kernelGrowthEpoch_iff_mem_epochTargetFinset hj hB.2).mp hΔ
      rw [hTeq] at hmem
      exact ⟨_, hmem, ⟨hB, hTeq⟩, rfl⟩
    · rintro ⟨a, haT, ⟨hB, hTeq⟩, ha_eq⟩
      refine ⟨⟨hB, hTeq⟩,
        (profileJump_eq_kernelGrowthEpoch_iff_mem_epochTargetFinset hj hB.2).mpr ?_⟩
      rwa [hTeq, ha_eq]
  have hfresh_meas : ∀ a : Fin r → F,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n +
          kernelGrowthEpoch (toLaurentVec α) n j)) = a} := by
    intro a
    have hstop : Measurable (fun α : Fin r → LaurentSeries.FracIdeal F ↦
        stopHorizon (toLaurentVec α) n + kernelGrowthEpoch (toLaurentVec α) n j) :=
      fun s hs ↦ (isStoppingTime_stopHorizon_add_natStoppingTime n hτ).measurableSpace_le _
        (measurableSet_stopped_of_nat (isStoppingTime_stopHorizon_add_natStoppingTime n hτ)
          fun N ↦ measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ by
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
            refine ⟨fun ⟨hs₁, hle₁⟩ ↦ ?_, fun ⟨hs₂, hle₂⟩ ↦ ?_⟩
            · obtain ⟨_, hst, hm⟩ := kernelGrowthEpoch_eq_of_stopHorizon_add_le hj hle₁ hpre
              exact ⟨by rwa [← hst, ← hm], by omega⟩
            · obtain ⟨_, hst, hm⟩ := kernelGrowthEpoch_eq_of_stopHorizon_add_le hj hle₂ hpre.symm
              exact ⟨by rwa [← hst, ← hm], by omega⟩)
    have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
        (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n +
          kernelGrowthEpoch (toLaurentVec α) n j)) = a} =
        ⋃ N : ℕ, ({α | stopHorizon (toLaurentVec α) n +
          kernelGrowthEpoch (toLaurentVec α) n j = N} ∩
          {α | (fun i ↦ (α i).coeffNat N) = a}) := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ha ↦ ⟨_, rfl, ha⟩, fun ⟨N, hN, ha⟩ ↦ by rwa [hN]⟩
    rw [hunion]
    refine MeasurableSet.iUnion fun N ↦ (hstop (measurableSet_singleton N)).inter ?_
    have heq : {α : Fin r → LaurentSeries.FracIdeal F | (fun i ↦ (α i).coeffNat N) = a} =
        ⋂ i : Fin r, (fun α : Fin r → LaurentSeries.FracIdeal F ↦ α i) ⁻¹'
          {x : LaurentSeries.FracIdeal F | x.coeffNat N = a i} := by
      ext α; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i) (LaurentSeries.FracIdeal.measurableSet_coeffNat_eq N (a i))
  have hdisj_a : (T : Set (Fin r → F)).PairwiseDisjoint
      (fun a ↦ (B ∩ {α : Fin r → LaurentSeries.FracIdeal F | epochTargetFinset α n j = T}) ∩
        {α | (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n +
          kernelGrowthEpoch (toLaurentVec α) n j)) = a}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hslice_union, measure_biUnion_finset hdisj_a (fun a _ ↦ (hBT_meas T).inter (hfresh_meas a))]
  simp_rw [haarProd_inter_fresh_coeffVec_shiftedStopping_nat n hτ (hBT_stopped T),
    Finset.sum_const, nsmul_eq_mul, hTcard, Nat.cast_pow, ← mul_assoc,
    ennreal_card_pow_mul_inv_eq_zpow]

/-- Almost-sure conditional hazard at the $j$-th kernel-growth epoch ($j \ge 1$):
$\mathbb{P}(\Delta_n^{(r)} = \tau_{n, j} \mid \mathcal{G}_{n, \tau_{n, j}}) =
\mathbf{1}_{E_{n, j}} q^{j - r}$. -/
theorem condExp_profileJump_eq_kernelGrowthEpoch (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (haarProd F r)[Set.indicator
        {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        (isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj).measurableSpace] =ᵐ[haarProd F r]
      Set.indicator (jumpClockSurvival n j)
        (fun _ ↦ (Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ))) := by
  let hτ := isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj
  have hm := hτ.measurableSpace_le
  have _ : @SigmaFinite _ hτ.measurableSpace ((haarProd F r).trim hm) :=
    @IsFiniteMeasure.toSigmaFinite _ hτ.measurableSpace ((haarProd F r).trim hm)
      ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ hτ.measurableSpace)]
          exact measure_lt_top _ _⟩
  have hE_meas := measurableSet_profileJump_eq_kernelGrowthEpoch (F := F) (r := r) n hj
  have hsurv_stopped := measurableSet_jumpClockSurvival_stopped (F := F) (r := r) n hj
  have hsurv_meas := hm _ hsurv_stopped
  have hf_int : Integrable
      (Set.indicator
        {α : Fin r → LaurentSeries.FracIdeal F |
          profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ))) (haarProd F r) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hg_sm : StronglyMeasurable[hτ.measurableSpace]
      (Set.indicator (jumpClockSurvival (F := F) (r := r) n j)
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦
          (Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ)))) :=
    stronglyMeasurable_const.indicator hsurv_stopped
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ _ ↦ ((integrable_const _).indicator hsurv_meas).integrableOn) ?_
    hg_sm.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_indicator hsurv_meas, setIntegral_const, smul_eq_mul,
    setIntegral_indicator hE_meas, setIntegral_one_eq_measureReal, Measure.real_def,
    Measure.real_def, haarProd_inter_profileJump_eq_kernelGrowthEpoch n hj hs,
    ENNReal.toReal_mul, toReal_card_zpow, mul_comm]

/-- Survival factorization on $\mathcal{F}_{T_n + 1}$: for $1 \le j \le r + 1$ and
$A \in \mathcal{F}_{T_n + 1}$,
$\mathbb{P}(A \cap E_{n, j}) = \prod_{a = 1}^{j - 1} (1 - q^{a - r})
\mathbb{P}(A \cap \{J_n^{(r)} = 1\})$. -/
theorem haarProd_inter_jumpClockSurvival_eq (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r + 1)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace]
      A) :
    haarProd F r (A ∩ jumpClockSurvival n j) =
      (∏ a ∈ Finset.Icc 1 (j - 1),
        (1 - (Fintype.card F : ℝ≥0∞) ^ ((a : ℤ) - (r : ℤ)))) *
        haarProd F r (A ∩ {α | jumpInd (toLaurentVec α) n = 1}) := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    simp [jumpClockSurvival_one]
  | succ k hk1 ih =>
    have hA_meas : MeasurableSet A :=
      (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace_le _ hA
    have hA_stopped :
        MeasurableSet[(isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hk1).measurableSpace]
          A :=
      shiftedFiltration_one_le_kernelGrowthEpoch n hk1 A hA
    have hk_succ_pos : 1 ≤ k + 1 := by omega
    have hsurv_succ_meas : MeasurableSet (jumpClockSurvival (F := F) (r := r) n (k + 1)) :=
      (isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hk_succ_pos).measurableSpace_le
        _ (measurableSet_jumpClockSurvival_stopped n hk_succ_pos)
    have hpart : A ∩ jumpClockSurvival n k =
        (A ∩ {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n k}) ∪
          (A ∩ jumpClockSurvival n (k + 1)) := by
      rw [← Set.inter_union_distrib_left, ← jumpClockSurvival_eq_union_succ hk1]
    have hdisj : Disjoint
        (A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
          profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n k})
        (A ∩ jumpClockSurvival n (k + 1)) :=
      (disjoint_profileJump_eq_and_survival_succ n hk1).mono
        Set.inter_subset_right Set.inter_subset_right
    have hsum : haarProd F r (A ∩ jumpClockSurvival n k) =
        haarProd F r (A ∩ jumpClockSurvival n (k + 1)) +
          (Fintype.card F : ℝ≥0∞) ^ ((k : ℤ) - (r : ℤ)) *
            haarProd F r (A ∩ jumpClockSurvival n k) := by
      conv_lhs => rw [hpart]
      rw [measure_union hdisj (hA_meas.inter hsurv_succ_meas),
        haarProd_inter_profileJump_eq_kernelGrowthEpoch n hk1 hA_stopped, add_comm]
    have hq0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := by positivity
    have hqtop : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hfin : (Fintype.card F : ℝ≥0∞) ^ ((k : ℤ) - (r : ℤ)) *
        haarProd F r (A ∩ jumpClockSurvival n k) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.zpow_ne_top hq0 hqtop _) (measure_ne_top _ _)
    have hstep : haarProd F r (A ∩ jumpClockSurvival n (k + 1)) =
        (1 - (Fintype.card F : ℝ≥0∞) ^ ((k : ℤ) - (r : ℤ))) *
          haarProd F r (A ∩ jumpClockSurvival n k) := by
      rw [ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ _), one_mul]
      exact ENNReal.eq_sub_of_add_eq hfin hsum.symm
    have hprod : ∏ a ∈ Finset.Icc 1 k,
          (1 - (Fintype.card F : ℝ≥0∞) ^ ((a : ℤ) - (r : ℤ))) =
        (1 - (Fintype.card F : ℝ≥0∞) ^ ((k : ℤ) - (r : ℤ))) *
          ∏ a ∈ Finset.Icc 1 (k - 1),
            (1 - (Fintype.card F : ℝ≥0∞) ^ ((a : ℤ) - (r : ℤ))) := by
      have hk_eq : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hk_eq, Finset.prod_insert (by simp; omega)]
    rw [Nat.add_sub_cancel, hstep, ih (by omega), ← mul_assoc, ← hprod]

/-- Tower-property conditional survival identity on $\mathcal{F}_{T_n + 1}$: for
$1 \le j \le r + 1$,
$\mathbb{P}(E_{n, j} \mid \mathcal{F}_{T_n + 1}) = \mathbf{1}_{\{J_n^{(r)} = 1\}}
\prod_{a = 1}^{j - 1} (1 - q^{a - r})$ almost surely. -/
theorem condExp_jumpClockSurvival_eq (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r + 1) :
    (haarProd F r)[Set.indicator (jumpClockSurvival n j)
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace] =ᵐ[haarProd F r]
      Set.indicator {α | jumpInd (toLaurentVec α) n = 1}
        (fun _ ↦ ∏ a ∈ Finset.Icc 1 (j - 1),
          (1 - (Fintype.card F : ℝ) ^ ((a : ℤ) - (r : ℤ)))) := by
  let hℱ₁ := isStoppingTime_stopHorizon_add (F := F) (r := r) n 1
  have hm₁ := hℱ₁.measurableSpace_le
  have _ : @SigmaFinite _ hℱ₁.measurableSpace ((haarProd F r).trim hm₁) :=
    @IsFiniteMeasure.toSigmaFinite _ hℱ₁.measurableSpace ((haarProd F r).trim hm₁)
      ⟨by rw [trim_measurableSet_eq hm₁ (@MeasurableSet.univ _ hℱ₁.measurableSpace)]
          exact measure_lt_top _ _⟩
  induction j, hj1 using Nat.le_induction with
  | base =>
    have hJ_stopped : MeasurableSet[hℱ₁.measurableSpace]
        {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 1} :=
      measurable_jumpInd_stopped_add_one n (measurableSet_singleton 1)
    have hJ_meas : MeasurableSet
        {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 1} :=
      hm₁ _ hJ_stopped
    simp only [jumpClockSurvival_one, Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.prod_empty]
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable hm₁ (stronglyMeasurable_const.indicator hJ_stopped)
        ((integrable_const (1 : ℝ)).indicator hJ_meas))
  | succ k hk1 ih =>
    let h𝒢 := isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hk1
    have hm𝒢 := h𝒢.measurableSpace_le
    have hle := shiftedFiltration_one_le_kernelGrowthEpoch (F := F) (r := r) n hk1
    have _ : @SigmaFinite _ h𝒢.measurableSpace ((haarProd F r).trim hm𝒢) :=
      @IsFiniteMeasure.toSigmaFinite _ h𝒢.measurableSpace ((haarProd F r).trim hm𝒢)
        ⟨by rw [trim_measurableSet_eq hm𝒢 (@MeasurableSet.univ _ h𝒢.measurableSpace)]
            exact measure_lt_top _ _⟩
    have hΔ_meas := measurableSet_profileJump_eq_kernelGrowthEpoch (F := F) (r := r) n hk1
    have hk_succ_pos : 1 ≤ k + 1 := by omega
    have hsurv_succ_meas :=
      (isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hk_succ_pos).measurableSpace_le
        _ (measurableSet_jumpClockSurvival_stopped n hk_succ_pos)
    have htower :
        (haarProd F r)[Set.indicator
            {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n k}
            (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace] =ᵐ[haarProd F r]
          ((Fintype.card F : ℝ) ^ ((k : ℤ) - (r : ℤ))) •
            (haarProd F r)[Set.indicator (jumpClockSurvival n k)
              (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace] := by
      have hsmul_eq :
          Set.indicator (jumpClockSurvival (F := F) (r := r) n k)
            (fun _ : Fin r → LaurentSeries.FracIdeal F ↦
              (Fintype.card F : ℝ) ^ ((k : ℤ) - (r : ℤ))) =
          ((Fintype.card F : ℝ) ^ ((k : ℤ) - (r : ℤ))) •
            Set.indicator (jumpClockSurvival n k) (fun _ ↦ (1 : ℝ)) := by
        ext α; by_cases hα : α ∈ jumpClockSurvival n k <;> simp [hα]
      calc
        (haarProd F r)[Set.indicator
            {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n k}
            (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace]
          =ᵐ[haarProd F r]
            (haarProd F r)[(haarProd F r)[Set.indicator
              {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n k}
              (fun _ ↦ (1 : ℝ)) | h𝒢.measurableSpace] | hℱ₁.measurableSpace] :=
            (condExp_condExp_of_le hle hm𝒢).symm
        _ =ᵐ[haarProd F r]
            (haarProd F r)[((Fintype.card F : ℝ) ^ ((k : ℤ) - (r : ℤ))) •
              Set.indicator (jumpClockSurvival n k) (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace] :=
            condExp_congr_ae ((condExp_profileJump_eq_kernelGrowthEpoch n hk1).trans
              (Filter.EventuallyEq.of_eq hsmul_eq))
        _ =ᵐ[haarProd F r]
            ((Fintype.card F : ℝ) ^ ((k : ℤ) - (r : ℤ))) •
              (haarProd F r)[Set.indicator (jumpClockSurvival n k)
                (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace] :=
            condExp_smul _ _ _
    have hind_add :
        Set.indicator (jumpClockSurvival (F := F) (r := r) n k) (fun _ ↦ (1 : ℝ)) =
          Set.indicator
            {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n k}
            (fun _ ↦ (1 : ℝ)) +
          Set.indicator (jumpClockSurvival n (k + 1)) (fun _ ↦ (1 : ℝ)) := by
      rw [jumpClockSurvival_eq_union_succ hk1]
      exact Set.indicator_union_of_disjoint (disjoint_profileJump_eq_and_survival_succ n hk1) _
    have hcond_add := condExp_add
      ((integrable_const (μ := haarProd F r) (1 : ℝ)).indicator hΔ_meas)
      ((integrable_const (μ := haarProd F r) (1 : ℝ)).indicator hsurv_succ_meas)
      hℱ₁.measurableSpace
    rw [← hind_add] at hcond_add
    have hprod : ∏ a ∈ Finset.Icc 1 k,
          (1 - (Fintype.card F : ℝ) ^ ((a : ℤ) - (r : ℤ))) =
        (1 - (Fintype.card F : ℝ) ^ ((k : ℤ) - (r : ℤ))) *
          ∏ a ∈ Finset.Icc 1 (k - 1),
            (1 - (Fintype.card F : ℝ) ^ ((a : ℤ) - (r : ℤ))) := by
      have hk_eq : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hk_eq, Finset.prod_insert (by simp; omega)]
    filter_upwards [hcond_add, htower, ih (by omega)] with α hadd_α htow_α hih_α
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd_α htow_α
    rw [htow_α] at hadd_α
    change (haarProd F r)[Set.indicator (jumpClockSurvival n k)
      (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace] α = _ at hih_α
    rw [hih_α] at hadd_α
    rw [Nat.add_sub_cancel, hprod]
    by_cases hJ : jumpInd (toLaurentVec α) n = 1
    · simp only [Set.mem_ofPred_eq, hJ, Set.indicator_of_mem] at hadd_α ⊢
      linear_combination -hadd_α
    · simp only [Set.mem_ofPred_eq, hJ, not_false_eq_true, Set.indicator_of_notMem] at hadd_α ⊢
      linear_combination -hadd_α

/-- Positive-jump clock law (set-measure form): for $1 \le j \le r$ and
$A \in \mathcal{F}_{T_n + 1}$,
$\mathbb{P}(A \cap \{I_n = j\}) = q^{j - r} \prod_{a = 1}^{j - 1} (1 - q^{a - r})
\mathbb{P}(A \cap \{J_n^{(r)} = 1\})$. -/
theorem haarProd_inter_jumpClockIndex_eq (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace]
      A) :
    haarProd F r (A ∩ {α | jumpClockIndex (toLaurentVec α) n = j}) =
      ((Fintype.card F : ℝ≥0∞) ^ ((j : ℤ) - (r : ℤ)) *
        ∏ a ∈ Finset.Icc 1 (j - 1),
          (1 - (Fintype.card F : ℝ≥0∞) ^ ((a : ℤ) - (r : ℤ)))) *
        haarProd F r (A ∩ {α | jumpInd (toLaurentVec α) n = 1}) := by
  have hA_stopped := shiftedFiltration_one_le_kernelGrowthEpoch n hj1 A hA
  rw [jumpClockIndex_eq_set_eq_profileJump_eq hj1 hjr,
    haarProd_inter_profileJump_eq_kernelGrowthEpoch n hj1 hA_stopped,
    haarProd_inter_jumpClockSurvival_eq n hj1 (by omega) hA, ← mul_assoc]

/-- Real-valued set-measure form of the positive-jump clock law on $\mathcal{F}_{T_n + 1}$ for
$1 \le j \le r$. -/
theorem haarProd_real_inter_jumpClockIndex_eq (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace]
      A) :
    (haarProd F r).real (A ∩ {α | jumpClockIndex (toLaurentVec α) n = j}) =
      ((Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ)) *
        ∏ a ∈ Finset.Icc 1 (j - 1),
          (1 - (Fintype.card F : ℝ) ^ ((a : ℤ) - (r : ℤ)))) *
        (haarProd F r).real (A ∩ {α | jumpInd (toLaurentVec α) n = 1}) := by
  have hq1 : (1 : ℝ≥0∞) ≤ (Fintype.card F : ℝ≥0∞) := by
    exact_mod_cast Fintype.card_pos (α := F)
  rw [Measure.real_def, haarProd_inter_jumpClockIndex_eq n hj1 hjr hA, ENNReal.toReal_mul,
    ENNReal.toReal_mul, toReal_card_zpow, ENNReal.toReal_prod, ← Measure.real_def]
  congr 2
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  have har : (a : ℤ) - (r : ℤ) ≤ 0 := by
    have := (Finset.mem_Icc.mp ha).2; omega
  have hle1 : (Fintype.card F : ℝ≥0∞) ^ ((a : ℤ) - (r : ℤ)) ≤ 1 :=
    ENNReal.zpow_le_one_of_nonpos har hq1
  rw [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one, toReal_card_zpow]

/-- Global conditional expectation law of the positive-jump clock index $I_n$ given
$\mathcal{F}_{T_n + 1}$: for $1 \le j \le r$,
$\mathbb{P}(I_n = j \mid \mathcal{F}_{T_n + 1}) =
\mathbf{1}_{\{J_n^{(r)} = 1\}} q^{j - r} \prod_{a = 1}^{j - 1} (1 - q^{a - r})$ almost surely. -/
theorem condExp_jumpClockIndex_eq (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (haarProd F r)[Set.indicator {α | jumpClockIndex (toLaurentVec α) n = j}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace] =ᵐ[haarProd F r]
      Set.indicator {α | jumpInd (toLaurentVec α) n = 1}
        (fun _ ↦ (Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ)) *
          ∏ a ∈ Finset.Icc 1 (j - 1),
            (1 - (Fintype.card F : ℝ) ^ ((a : ℤ) - (r : ℤ)))) := by
  let hℱ₁ := isStoppingTime_stopHorizon_add (F := F) (r := r) n 1
  let h𝒢 := isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj1
  have hm𝒢 := h𝒢.measurableSpace_le
  have hle := shiftedFiltration_one_le_kernelGrowthEpoch (F := F) (r := r) n hj1
  have _ : @SigmaFinite _ h𝒢.measurableSpace ((haarProd F r).trim hm𝒢) :=
    @IsFiniteMeasure.toSigmaFinite _ h𝒢.measurableSpace ((haarProd F r).trim hm𝒢)
      ⟨by rw [trim_measurableSet_eq hm𝒢 (@MeasurableSet.univ _ h𝒢.measurableSpace)]
          exact measure_lt_top _ _⟩
  have hsmul_eq :
      Set.indicator (jumpClockSurvival (F := F) (r := r) n j)
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦
          (Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ))) =
      ((Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ))) •
        Set.indicator (jumpClockSurvival n j) (fun _ ↦ (1 : ℝ)) := by
    ext α; by_cases hα : α ∈ jumpClockSurvival n j <;> simp [hα]
  rw [jumpClockIndex_eq_set_eq_profileJump_eq hj1 hjr]
  calc
    (haarProd F r)[Set.indicator
        {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j}
        (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace]
      =ᵐ[haarProd F r]
        (haarProd F r)[(haarProd F r)[Set.indicator
          {α | profileJump (toLaurentVec α) n = kernelGrowthEpoch (toLaurentVec α) n j}
          (fun _ ↦ (1 : ℝ)) | h𝒢.measurableSpace] | hℱ₁.measurableSpace] :=
        (condExp_condExp_of_le hle hm𝒢).symm
    _ =ᵐ[haarProd F r]
        (haarProd F r)[((Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ))) •
          Set.indicator (jumpClockSurvival n j) (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace] :=
        condExp_congr_ae ((condExp_profileJump_eq_kernelGrowthEpoch n hj1).trans
          (Filter.EventuallyEq.of_eq hsmul_eq))
    _ =ᵐ[haarProd F r]
        ((Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ))) •
          (haarProd F r)[Set.indicator (jumpClockSurvival n j)
            (fun _ ↦ (1 : ℝ)) | hℱ₁.measurableSpace] :=
        condExp_smul _ _ _
    _ =ᵐ[haarProd F r]
        Set.indicator {α | jumpInd (toLaurentVec α) n = 1}
          (fun _ ↦ (Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ)) *
            ∏ a ∈ Finset.Icc 1 (j - 1),
              (1 - (Fintype.card F : ℝ) ^ ((a : ℤ) - (r : ℤ)))) := by
        filter_upwards [condExp_jumpClockSurvival_eq (F := F) (r := r) n hj1 (by omega)] with α hα
        simp only [Pi.smul_apply, smul_eq_mul, hα]
        by_cases hJ : jumpInd (toLaurentVec α) n = 1 <;> simp [hJ]

/-- Conditional distribution of the jump-clock index $I_n$ given $J_n^{(r)} = 1$: for
$1 \le j \le r$,
$\mathbb{P}(I_n = j \mid J_n^{(r)} = 1) = q^{j - r} \prod_{a = 1}^{j - 1} (1 - q^{a - r})$. -/
theorem cond_real_jumpClockIndex_eq (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (ProbabilityTheory.cond (haarProd F r) {α | jumpInd (toLaurentVec α) n = 1}).real
        {α | jumpClockIndex (toLaurentVec α) n = j} =
      (Fintype.card F : ℝ) ^ ((j : ℤ) - (r : ℤ)) *
        ∏ a ∈ Finset.Icc 1 (j - 1),
          (1 - (Fintype.card F : ℝ) ^ ((a : ℤ) - (r : ℤ))) := by
  have hr : 1 ≤ r := hj1.trans hjr
  have hJ_meas : MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 1} :=
    measurable_jumpInd n (measurableSet_singleton 1)
  have hsub : {α : Fin r → LaurentSeries.FracIdeal F | jumpClockIndex (toLaurentVec α) n = j} ⊆
      {α | jumpInd (toLaurentVec α) n = 1} :=
    fun _ h ↦ ((jumpClockIndex_eq_iff_of_mem_Icc (Finset.mem_Icc.mpr ⟨hj1, hjr⟩)).mp h).1
  have hJ_pos : 0 < (haarProd F r).real {α | jumpInd (toLaurentVec α) n = 1} := by
    rw [haarProd_real_jumpInd_eq_one, ← coe_jumpProb]
    exact jumpProb_pos hr
  have huniv := haarProd_real_inter_jumpClockIndex_eq (F := F) (r := r) n hj1 hjr
    (@MeasurableSet.univ _ (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace)
  rw [Set.univ_inter, Set.univ_inter] at huniv
  rw [Measure.real_def, ProbabilityTheory.cond_apply hJ_meas,
    Set.inter_eq_self_of_subset_right hsub, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real_def, ← Measure.real_def, huniv, mul_comm _ ((haarProd F r).real _),
    ← mul_assoc, inv_mul_cancel₀ hJ_pos.ne', one_mul]

/-- Global conditional expectation identity for $I_n = 0$ given $\mathcal{F}_{T_n + 1}$:
$\mathbb{P}(I_n = 0 \mid \mathcal{F}_{T_n + 1}) = \mathbf{1}_{\{J_n^{(r)} = 0\}}$ almost surely. -/
theorem condExp_jumpClockIndex_zero_eq (n : ℕ) :
    (haarProd F r)[Set.indicator {α | jumpClockIndex (toLaurentVec α) n = 0}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace] =ᵐ[haarProd F r]
      Set.indicator {α | jumpInd (toLaurentVec α) n = 0} (fun _ ↦ (1 : ℝ)) := by
  let hℱ₁ := isStoppingTime_stopHorizon_add (F := F) (r := r) n 1
  have hm₁ := hℱ₁.measurableSpace_le
  have heq : {α : Fin r → LaurentSeries.FracIdeal F | jumpClockIndex (toLaurentVec α) n = 0} =
      {α | jumpInd (toLaurentVec α) n = 0} := by
    ext α; exact jumpClockIndex_eq_zero_iff
  have hJ0_stopped : MeasurableSet[hℱ₁.measurableSpace]
      {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 0} :=
    measurable_jumpInd_stopped_add_one n (measurableSet_singleton 0)
  rw [heq]
  exact Filter.EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable hm₁ (stronglyMeasurable_const.indicator hJ0_stopped)
      ((integrable_const (1 : ℝ)).indicator (hm₁ _ hJ0_stopped)))

/-- Normalization of the positive-jump clock weights: for $r \ge 1$ and $q \in \mathbb{R}$,
$\sum_{j = 1}^r q^{j - r} \prod_{a = 1}^{j - 1} (1 - q^{a - r}) = 1$. -/
theorem sum_jumpClockWeight_eq_one (hr : 1 ≤ r) (q : ℝ) :
    (∑ j ∈ Finset.Icc 1 r,
      q ^ ((j : ℤ) - (r : ℤ)) *
        ∏ a ∈ Finset.Icc 1 (j - 1), (1 - q ^ ((a : ℤ) - (r : ℤ)))) = 1 := by
  have htelesc : ∀ m : ℕ,
      (∑ j ∈ Finset.Icc 1 m,
        q ^ ((j : ℤ) - (r : ℤ)) *
          ∏ a ∈ Finset.Icc 1 (j - 1), (1 - q ^ ((a : ℤ) - (r : ℤ)))) =
        1 - ∏ a ∈ Finset.Icc 1 m, (1 - q ^ ((a : ℤ) - (r : ℤ))) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.prod_insert (by simp),
        Nat.add_sub_cancel, ih]
      ring
  rw [htelesc r]
  have hprod0 : (∏ a ∈ Finset.Icc 1 r, (1 - q ^ ((a : ℤ) - (r : ℤ)))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩) (by simp)
  rw [hprod0, sub_zero]

/-- Strict uniform conditional jump tail estimate: for $r \ge 1$, every depth $n$, and every
$h \ge r + 1$,
$\mathbb{P}(\Delta_n^{(r)} \ge h \mid J_n^{(r)} = 1) < q^{r + 1 - h} / (q - 1)$. -/
theorem cond_real_profileJump_ge_lt (hr : 1 ≤ r) (n : ℕ) {h : ℕ} (hh : r + 1 ≤ h) :
    (ProbabilityTheory.cond (haarProd F r) {α | jumpInd (toLaurentVec α) n = 1}).real
        {α | h ≤ profileJump (toLaurentVec α) n} <
      (Fintype.card F : ℝ) ^ ((r : ℤ) + 1 - (h : ℤ)) / ((Fintype.card F : ℝ) - 1) := by
  have hs : 1 ≤ h - r := by omega
  have hJ_meas : MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 1} :=
    measurable_jumpInd n (measurableSet_singleton 1)
  have hS_stopped :
      MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace]
        {α : Fin r → LaurentSeries.FracIdeal F | h - r ≤ dimSlack (toLaurentVec α) n} :=
    measurable_dimSlack n (MeasurableSet.of_discrete (s := Set.Ici (h - r)))
  have hsub :
      {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 1} ∩
        {α | h ≤ profileJump (toLaurentVec α) n} ⊆
      {α | h - r ≤ dimSlack (toLaurentVec α) n} ∩ {α | jumpInd (toLaurentVec α) n = 1} := by
    rintro α ⟨hJ, hh_le⟩
    simp only [Set.mem_ofPred_eq] at hJ hh_le ⊢
    exact ⟨Nat.sub_le_of_le_add (hh_le.trans (profileJump_le_dimSlack_add (toLaurentVec α) n)), hJ⟩
  have hJ_pos : 0 < (haarProd F r).real {α | jumpInd (toLaurentVec α) n = 1} := by
    rw [haarProd_real_jumpInd_eq_one, ← coe_jumpProb]
    exact jumpProb_pos hr
  have hmono : (haarProd F r).real
      ({α | jumpInd (toLaurentVec α) n = 1} ∩ {α | h ≤ profileJump (toLaurentVec α) n}) ≤
      (haarProd F r).real
        ({α | h - r ≤ dimSlack (toLaurentVec α) n} ∩ {α | jumpInd (toLaurentVec α) n = 1}) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hcond_le :
      (ProbabilityTheory.cond (haarProd F r) {α | jumpInd (toLaurentVec α) n = 1}).real
        {α | h ≤ profileJump (toLaurentVec α) n} ≤
      (haarProd F r).real {α | h - r ≤ dimSlack (toLaurentVec α) n} := by
    rw [Measure.real_def, ProbabilityTheory.cond_apply hJ_meas, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def]
    calc
      ((haarProd F r).real {α | jumpInd (toLaurentVec α) n = 1})⁻¹ *
          (haarProd F r).real
            ({α | jumpInd (toLaurentVec α) n = 1} ∩ {α | h ≤ profileJump (toLaurentVec α) n})
        ≤ ((haarProd F r).real {α | jumpInd (toLaurentVec α) n = 1})⁻¹ *
            (haarProd F r).real
              ({α | h - r ≤ dimSlack (toLaurentVec α) n} ∩ {α | jumpInd (toLaurentVec α) n = 1}) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hJ_pos.le)
      _ = ((haarProd F r).real {α | jumpInd (toLaurentVec α) n = 1})⁻¹ *
            ((haarProd F r).real {α | jumpInd (toLaurentVec α) n = 1} *
              (haarProd F r).real {α | h - r ≤ dimSlack (toLaurentVec α) n}) := by
          rw [haarProd_real_inter_jumpInd_eq_one n hS_stopped, haarProd_real_jumpInd_eq_one]
      _ = (haarProd F r).real {α | h - r ≤ dimSlack (toLaurentVec α) n} := by
          rw [← mul_assoc, inv_mul_cancel₀ hJ_pos.ne', one_mul]
  have hexp : (1 : ℤ) - ((h - r : ℕ) : ℤ) = (r : ℤ) + 1 - (h : ℤ) := by omega
  rw [← hexp]
  refine lt_of_le_of_lt hcond_le ?_
  simp_rw [toLaurentVec_def]
  exact measureReal_dimSlack_ge_lt (F := F) (r := r) n hs

/-- Uniform conditional jump tail estimate: for $r \ge 1$, every depth $n$, and every
$h \ge r + 1$,
$\mathbb{P}(\Delta_n^{(r)} \ge h \mid J_n^{(r)} = 1) \le q^{r + 1 - h} / (q - 1)$. -/
theorem cond_real_profileJump_ge_le (hr : 1 ≤ r) (n : ℕ) {h : ℕ} (hh : r + 1 ≤ h) :
    (ProbabilityTheory.cond (haarProd F r) {α | jumpInd (toLaurentVec α) n = 1}).real
        {α | h ≤ profileJump (toLaurentVec α) n} ≤
      (Fintype.card F : ℝ) ^ ((r : ℤ) + 1 - (h : ℤ)) / ((Fintype.card F : ℝ) - 1) :=
  (cond_real_profileJump_ge_lt hr n hh).le

end JumpClockLawAndTail

section TwoSeriesClock

variable {F : Type*} [Field F] [Fintype F]

/-- Exact two-series clock law at $j = 1$ (conditional expectation form):
$\mathbb{P}(I_n = 1 \mid \mathcal{F}_{T_n + 1}) = \mathbf{1}_{\{J_n^{(2)} = 1\}} / q$ almost
surely. -/
theorem condExp_jumpClockIndex_two_one (n : ℕ) :
    (haarProd F 2)[Set.indicator {α | jumpClockIndex (toLaurentVec α) n = 1}
        (fun _ : Fin 2 → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        (isStoppingTime_stopHorizon_add (F := F) (r := 2) n 1).measurableSpace] =ᵐ[haarProd F 2]
      Set.indicator {α | jumpInd (toLaurentVec α) n = 1}
        (fun _ ↦ 1 / (Fintype.card F : ℝ)) := by
  refine (condExp_jumpClockIndex_eq (F := F) (r := 2) n le_rfl (by omega)).trans
    (Filter.EventuallyEq.of_eq ?_)
  ext α
  congr 1
  ext _
  simp [show (1 : ℤ) - (2 : ℤ) = -1 by norm_num, one_div]

/-- Exact two-series clock law at $j = 2$ (conditional expectation form):
$\mathbb{P}(I_n = 2 \mid \mathcal{F}_{T_n + 1}) = \mathbf{1}_{\{J_n^{(2)} = 1\}} (1 - 1 / q)$
almost surely. -/
theorem condExp_jumpClockIndex_two_two (n : ℕ) :
    (haarProd F 2)[Set.indicator {α | jumpClockIndex (toLaurentVec α) n = 2}
        (fun _ : Fin 2 → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        (isStoppingTime_stopHorizon_add (F := F) (r := 2) n 1).measurableSpace] =ᵐ[haarProd F 2]
      Set.indicator {α | jumpInd (toLaurentVec α) n = 1}
        (fun _ ↦ 1 - 1 / (Fintype.card F : ℝ)) := by
  refine (condExp_jumpClockIndex_eq (F := F) (r := 2) n (by omega) le_rfl).trans
    (Filter.EventuallyEq.of_eq ?_)
  ext α
  congr 1
  ext _
  simp [show (1 : ℤ) - (2 : ℤ) = -1 by norm_num, one_div]

/-- Conditional probability $\mathbb{P}(I_n = 1 \mid J_n^{(2)} = 1) = 1 / q$ for $r = 2$. -/
theorem cond_real_jumpClockIndex_two_one (n : ℕ) :
    (ProbabilityTheory.cond (haarProd F 2) {α | jumpInd (toLaurentVec α) n = 1}).real
        {α | jumpClockIndex (toLaurentVec α) n = 1} =
      1 / (Fintype.card F : ℝ) := by
  rw [cond_real_jumpClockIndex_eq (F := F) (r := 2) n le_rfl (by omega)]
  simp [show (1 : ℤ) - (2 : ℤ) = -1 by norm_num, one_div]

/-- Conditional probability $\mathbb{P}(I_n = 2 \mid J_n^{(2)} = 1) = 1 - 1 / q$ for $r = 2$. -/
theorem cond_real_jumpClockIndex_two_two (n : ℕ) :
    (ProbabilityTheory.cond (haarProd F 2) {α | jumpInd (toLaurentVec α) n = 1}).real
        {α | jumpClockIndex (toLaurentVec α) n = 2} =
      1 - 1 / (Fintype.card F : ℝ) := by
  rw [cond_real_jumpClockIndex_eq (F := F) (r := 2) n (by omega) le_rfl]
  simp [show (1 : ℤ) - (2 : ℤ) = -1 by norm_num, one_div]

omit [Fintype F] in
/-- Deterministic jump bound $\Delta_n^{(2)} \le 2n + 3 - L_2(n)$ for two simultaneous Laurent
series ($r = 2$). -/
theorem profileJump_two_le (α : Fin 2 → LaurentSeries F) (n : ℕ) :
    profileJump α n ≤ 2 * n + 3 - minDenomLen α n := by
  have hmin := minDenomLen_le_rn_add_one α n
  have hslack := profileJump_le_dimSlack_add α n
  rw [dimSlack_eq] at hslack
  omega

/-- Strict uniform conditional jump tail estimate $\mathbb{P}(\Delta_n^{(2)} \ge h \mid
J_n^{(2)} = 1) < q^{3 - h} / (q - 1)$ for $r = 2$ and $h \ge 3$. -/
theorem cond_real_profileJump_two_ge_lt (n : ℕ) {h : ℕ} (hh : 3 ≤ h) :
    (ProbabilityTheory.cond (haarProd F 2) {α | jumpInd (toLaurentVec α) n = 1}).real
        {α | h ≤ profileJump (toLaurentVec α) n} <
      (Fintype.card F : ℝ) ^ ((3 : ℤ) - (h : ℤ)) / ((Fintype.card F : ℝ) - 1) := by
  have hexp : (2 : ℤ) + 1 - (h : ℤ) = (3 : ℤ) - (h : ℤ) := by ring
  rw [← hexp]
  exact cond_real_profileJump_ge_lt (F := F) (r := 2) (by omega) n hh

/-- Uniform conditional jump tail estimate $\mathbb{P}(\Delta_n^{(2)} \ge h \mid
J_n^{(2)} = 1) \le q^{3 - h} / (q - 1)$ for $r = 2$ and $h \ge 3$. -/
theorem cond_real_profileJump_two_ge_le (n : ℕ) {h : ℕ} (hh : 3 ≤ h) :
    (ProbabilityTheory.cond (haarProd F 2) {α | jumpInd (toLaurentVec α) n = 1}).real
        {α | h ≤ profileJump (toLaurentVec α) n} ≤
      (Fintype.card F : ℝ) ^ ((3 : ℤ) - (h : ℤ)) / ((Fintype.card F : ℝ) - 1) :=
  (cond_real_profileJump_two_ge_lt n hh).le

end TwoSeriesClock

end Papers.arxiv_2608_06299
