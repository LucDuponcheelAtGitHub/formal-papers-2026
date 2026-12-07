module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.ExampleThree

/-!
# Section 10.3, Section 7.1, and Section 8.1: `mdvZ`, Errata 3 & 4, Proposition 7, and Proposition 9

Completes the Example III second-order analysis (`sections/toy_3.tex:380-458`), **Proposition 7**
(`prop:mdvZ-range:general-case`, `sections/mdvZ_range.tex:15`), and **Proposition 9**
(`prop:mdvZ-continuity:discontinuity`, `sections/mdvZ_continuity.tex:13`) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms:

1. Explicit closed-form `mdvZ` formulas (`exampleThreeSdp_mdvZ_case1_zero`,
   `exampleThreeSdp_mdvZ_case1_pos`, `exampleThreeSdp_mdvZ_case2`) and penalty update laws
   (`exampleThreeSdp_sigma_update`).
2. Machine-checked theorems for **Erratum 3** (`exampleThreeSdp_mdvZ_35_eq_zero`) and
   **Erratum 4** (`exampleThreeSdp_mdvZ_23_eq_sqrt_two_div_twelve`).
3. **Proposition 7 (`prop:mdvZ-range:general-case`)**: `prop_mdvZ_range_general_case` showing
   $\mathrm{range}(\mathrm{mdvZ}[\bar{Z}; \cdot]) \nsubseteq \mathrm{aff}(\mathcal{C}(\bar{Z}))$
   in general under strict complementarity.
4. **Proposition 9 (`prop:mdvZ-continuity:discontinuity`)**: `prop_mdvZ_continuity_discontinuity`
   showing $\mathrm{mdvZ}[\bar{Z}; \cdot]$ can be discontinuous at singular $\bar{H}[0][0]$.
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Matrix Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

private lemma symm6_eq_of_simp_entries (A B : SymmFrobenius (Fin 6))
    (h00 : A.toMatrix 0 0 = B.toMatrix 0 0) (h01 : A.toMatrix 0 1 = B.toMatrix 0 1)
    (h02 : A.toMatrix 0 2 = B.toMatrix 0 2) (h03 : A.toMatrix 0 3 = B.toMatrix 0 3)
    (h04 : A.toMatrix 0 4 = B.toMatrix 0 4) (h05 : A.toMatrix 0 5 = B.toMatrix 0 5)
    (h11 : A.toMatrix 1 1 = B.toMatrix 1 1) (h12 : A.toMatrix 1 2 = B.toMatrix 1 2)
    (h13 : A.toMatrix 1 3 = B.toMatrix 1 3) (h14 : A.toMatrix 1 4 = B.toMatrix 1 4)
    (h15 : A.toMatrix 1 5 = B.toMatrix 1 5)
    (h22 : A.toMatrix 2 2 = B.toMatrix 2 2) (h23 : A.toMatrix 2 3 = B.toMatrix 2 3)
    (h24 : A.toMatrix 2 4 = B.toMatrix 2 4) (h25 : A.toMatrix 2 5 = B.toMatrix 2 5)
    (h33 : A.toMatrix 3 3 = B.toMatrix 3 3) (h34 : A.toMatrix 3 4 = B.toMatrix 3 4)
    (h35 : A.toMatrix 3 5 = B.toMatrix 3 5)
    (h44 : A.toMatrix 4 4 = B.toMatrix 4 4) (h45 : A.toMatrix 4 5 = B.toMatrix 4 5)
    (h55 : A.toMatrix 5 5 = B.toMatrix 5 5) : A = B := by
  ext i j
  have h10 : A.toMatrix 1 0 = B.toMatrix 1 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h01]
  have h20 : A.toMatrix 2 0 = B.toMatrix 2 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h02]
  have h30 : A.toMatrix 3 0 = B.toMatrix 3 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h03]
  have h40 : A.toMatrix 4 0 = B.toMatrix 4 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h04]
  have h50 : A.toMatrix 5 0 = B.toMatrix 5 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h05]
  have h21 : A.toMatrix 2 1 = B.toMatrix 2 1 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h12]
  have h31 : A.toMatrix 3 1 = B.toMatrix 3 1 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h13]
  have h41 : A.toMatrix 4 1 = B.toMatrix 4 1 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h14]
  have h51 : A.toMatrix 5 1 = B.toMatrix 5 1 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h15]
  have h32 : A.toMatrix 3 2 = B.toMatrix 3 2 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h23]
  have h42 : A.toMatrix 4 2 = B.toMatrix 4 2 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h24]
  have h52 : A.toMatrix 5 2 = B.toMatrix 5 2 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h25]
  have h43 : A.toMatrix 4 3 = B.toMatrix 4 3 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h34]
  have h53 : A.toMatrix 5 3 = B.toMatrix 5 3 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h35]
  have h54 : A.toMatrix 5 4 = B.toMatrix 5 4 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h45]
  fin_cases i <;> fin_cases j <;>
    first
    | exact h00 | exact h01 | exact h02 | exact h03 | exact h04 | exact h05
    | exact h10 | exact h11 | exact h12 | exact h13 | exact h14 | exact h15
    | exact h20 | exact h21 | exact h22 | exact h23 | exact h24 | exact h25
    | exact h30 | exact h31 | exact h32 | exact h33 | exact h34 | exact h35
    | exact h40 | exact h41 | exact h42 | exact h43 | exact h44 | exact h45
    | exact h50 | exact h51 | exact h52 | exact h53 | exact h54 | exact h55

section SecondOrderMdvZ

/-- Explicit formula for $\mathrm{mdvZ}[\bar{Z}(\sigma); \bar{H}(h, 0)]$
in Case I with $\epsilon = 0$ and $|h| \le \sqrt{2}$ (`eq:toy3:mdvZ-1`). Note the `(3, 5)` entry
is `0` (Erratum 3). -/
theorem exampleThreeSdp_mdvZ_case1_zero {σ h : ℝ} (hσ : 0 < σ) (hh : |h| ≤ √2) :
    exampleThreeSdp.mdvZ (exampleThreeZbar σ) (exampleThreeH h 0) =
      symm6 (-(4 / (9 * σ))) (-(2 * √2 / (9 * σ))) 0 0 (-(h / 3)) 0
            (2 / (9 * σ)) (4 / (9 * σ)) 0 0 (-(2 / (3 * σ)))
            (2 / (9 * σ)) 0 (√2 * h / 12) 0
            ((h ^ 2 - 2) / 9) (-(h / 3)) 0
            (-((2 * h ^ 2 - 1) / 9)) 0
            ((h ^ 2 + 1) / 9) := by
  rw [exampleThreeSdp.mdvZ_eq_mdvX_sub_smul_mdvS hσ.ne',
    exampleThreeSdp_mdvX hσ le_rfl, sub_eq_add_neg, ← neg_smul,
    exampleThreeSdp_neg_sigma_mdvS_case1_zero hσ hh, symm6_add]
  refine symm6_eq_of_simp_entries _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ <;> simp

/-- Explicit formula for $\mathrm{mdvZ}[\bar{Z}(\sigma); \bar{H}(h, \epsilon)]$
in Case I with `0 < ε` (`eq:toy3:mdvZ-1`). Note the `(2, 3)` entry (1-based `(3, 4)`) is
`√2 / 12` (Erratum 4) and the `(3, 5)` entry (1-based `(4, 6)`) is `0` (Erratum 3). -/
theorem exampleThreeSdp_mdvZ_case1_pos {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    exampleThreeSdp.mdvZ (exampleThreeZbar σ) (exampleThreeH h ε) =
      symm6 (-(4 / (9 * σ))) (-(2 * √2 / (9 * σ))) 0 (-(ε / 3)) (-(h / 3)) 0
            (2 / (9 * σ)) (4 / (9 * σ)) 0 0 (-(2 / (3 * σ)))
            (2 / (9 * σ)) (√2 / 12) (√2 * h / 12) 0
            ((h ^ 2 - 2) / 9) (-(h / 3)) 0
            (-((2 * h ^ 2 - 1) / 9)) 0
            ((h ^ 2 + 1) / 9) := by
  rw [exampleThreeSdp.mdvZ_eq_mdvX_sub_smul_mdvS hσ.ne',
    exampleThreeSdp_mdvX hσ hε.le, sub_eq_add_neg, ← neg_smul,
    exampleThreeSdp_neg_sigma_mdvS_case1_pos hσ hε, symm6_add]
  refine symm6_eq_of_simp_entries _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ <;> simp

/-- Explicit formula for $\mathrm{mdvZ}[\bar{Z}(\sigma); \bar{H}(h, 0)]$
in Case II (`√2 < |h|` and `ε = 0`, `eq:toy3:mdvZ-2`). -/
theorem exampleThreeSdp_mdvZ_case2 {σ h : ℝ} (hσ : 0 < σ) (hh : √2 < |h|) :
    exampleThreeSdp.mdvZ (exampleThreeZbar σ) (exampleThreeH h 0) =
      symm6 (-(4 / (9 * σ))) (-(2 * √2 / (9 * σ))) 0 0 (-(h / 3)) 0
            (2 / (9 * σ)) (4 / (9 * σ)) 0 0 (-(2 / (3 * σ)))
            (2 / (9 * σ)) 0 (√2 * h / 12) 0
            0 (-(h / 3)) 0
            (-(h ^ 2 / 6)) 0
            (h ^ 2 / 6) := by
  rw [exampleThreeSdp.mdvZ_eq_mdvX_sub_smul_mdvS hσ.ne',
    exampleThreeSdp_mdvX hσ le_rfl, sub_eq_add_neg, ← neg_smul,
    exampleThreeSdp_neg_sigma_mdvS_case2 hσ hh, symm6_add]
  refine symm6_eq_of_simp_entries _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ <;> simp

/-- **Erratum 3 (`sections/toy_3.tex:127,228,384,398,425`, `sections/mdvZ_continuity.tex:38`)**:
for all `0 < σ`, `0 ≤ ε`, and `h : ℝ`, the `(3, 5)` entry (1-based `(4, 6)`) of
`calEP (exampleThreeZbar σ) (exampleThreeH h ε)`, `calE (exampleThreeZbar σ) (exampleThreeH h ε)`,
and `exampleThreeSdp.mdvZ (exampleThreeZbar σ) (exampleThreeH h ε)` is `0` (not
`± 2 * ε / (3 * σ)`). -/
theorem exampleThreeSdp_mdvZ_35_eq_zero {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    (calEP (exampleThreeZbar σ) (exampleThreeH h ε)).toMatrix 3 5 = 0 ∧
      (calE (exampleThreeZbar σ) (exampleThreeH h ε)).toMatrix 3 5 = 0 ∧
      (exampleThreeSdp.mdvZ (exampleThreeZbar σ) (exampleThreeH h ε)).toMatrix 3 5 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exampleThree_calEP hσ hε]; simp
  · rw [exampleThree_calE hσ hε]; simp
  · rcases lt_or_eq_of_le hε with hε_pos | rfl
    · rw [exampleThreeSdp_mdvZ_case1_pos hσ hε_pos]; simp
    · rcases le_or_gt |h| √2 with hh | hh
      · rw [exampleThreeSdp_mdvZ_case1_zero hσ hh]; simp
      · rw [exampleThreeSdp_mdvZ_case2 hσ hh]; simp

/-- **Erratum 4 (`sections/toy_3.tex:337,394,421`, `sections/mdvZ_continuity.tex:34,53`)**:
for all `0 < σ`, `0 < ε`, and `h : ℝ`, the `(2, 3)` entry (1-based `(3, 4)`) of
`(-σ • exampleThreeSdp.mdvS σ (exampleThreeZbar σ) (exampleThreeH h ε))` and
`exampleThreeSdp.mdvZ (exampleThreeZbar σ) (exampleThreeH h ε)` is `√2 / 12 ≠ 0` (not `0`),
because `e0 2 = 0` and `e0 3 = -ε < 0` places `(2, 3)` in the unconstrained
$(\beta_{0,\mathsf{P}}^0, \beta_{0,\mathsf{D}}^-)$ block of $\mathcal{K}^\circ_{\mathsf{D}}$. -/
theorem exampleThreeSdp_mdvZ_23_eq_sqrt_two_div_twelve {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    (-σ • exampleThreeSdp.mdvS σ (exampleThreeZbar σ) (exampleThreeH h ε)).toMatrix 2 3 =
        √2 / 12 ∧
      (exampleThreeSdp.mdvZ (exampleThreeZbar σ) (exampleThreeH h ε)).toMatrix 2 3 = √2 / 12 ∧
      (exampleThreeSdp.mdvZ (exampleThreeZbar σ) (exampleThreeH h ε)).toMatrix 2 3 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exampleThreeSdp_neg_sigma_mdvS_case1_pos hσ hε]; simp
  · rw [exampleThreeSdp_mdvZ_case1_pos hσ hε]; simp
  · rw [exampleThreeSdp_mdvZ_case1_pos hσ hε, symm6_23]; positivity

/-- Penalty parameter update laws for Example III (`sections/toy_3.tex:458`). -/
theorem exampleThreeSdp_sigma_update {σ σ' h ε : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hε : 0 ≤ ε) :
    let Zbar' := (exampleThreeZbar σ).posPart + (σ' / σ) • (exampleThreeZbar σ).negPart
    let Hbar' := firstDirDeriv SymmFrobenius.posPart (exampleThreeZbar σ) (exampleThreeH h ε) +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart (exampleThreeZbar σ) (exampleThreeH h ε)
    exampleThreeSdp.mdvX Zbar' Hbar' =
        (σ' / σ) • exampleThreeSdp.mdvX (exampleThreeZbar σ) (exampleThreeH h ε) ∧
      exampleThreeSdp.mdvS σ' Zbar' Hbar' =
        (σ / σ') • exampleThreeSdp.mdvS σ (exampleThreeZbar σ) (exampleThreeH h ε) := by
  have h := exampleThreeSdp.mdv_sigma_update exampleThreeSdp_hasStrictComplementarity hσ hσ'
    (exampleThreeZbar_mem_diffOptSet hσ) (exampleThreeH_mem_coneC (h := h) (ε := ε) hσ hε)
  exact ⟨h.1, h.2.1⟩

end SecondOrderMdvZ

/-! ### Proposition 7 (`prop:mdvZ-range:general-case`) and Proposition 9
(`prop:mdvZ-continuity:discontinuity`) -/

section RangeAndContinuityCounterexamples

/-- **Proposition 7 (`prop:mdvZ-range:general-case`, `sections/mdvZ_range.tex:15`)**:
there exist an SDP `(A, b, C)` satisfying `HasStrictComplementarity` and an optimal reference
point `Zbar ∈ diffOptSet σ` (`0 < σ`) such that
`P.mdvZ Zbar '' (P.coneC Zbar) ⊈ affineSpan ℝ (P.coneC Zbar)`. -/
theorem prop_mdvZ_range_general_case :
    ∃ (P : StandardSdp (Fin 6) (Fin 15)) (σ : ℝ) (Zbar : SymmFrobenius (Fin 6)),
      P.HasStrictComplementarity ∧ 0 < σ ∧ Zbar ∈ P.diffOptSet σ ∧
        ¬ (P.mdvZ Zbar '' (P.coneC Zbar : Set (SymmFrobenius (Fin 6))) ⊆
          (affineSpan ℝ (P.coneC Zbar : Set (SymmFrobenius (Fin 6))) :
            Set (SymmFrobenius (Fin 6)))) := by
  refine ⟨exampleThreeSdp, 1, exampleThreeZbar 1, exampleThreeSdp_hasStrictComplementarity,
    zero_lt_one, exampleThreeZbar_mem_diffOptSet zero_lt_one, ?_⟩
  have hAlign := exampleThreeSdp_isAlignedDiag zero_lt_one
  let S24 : Submodule ℝ (SymmFrobenius (Fin 6)) :=
    { carrier := {H | H.toMatrix 2 4 = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by simp_all
      smul_mem' := fun c _ ha ↦ by simp_all }
  have hcone_sub : (exampleThreeSdp.coneC (exampleThreeZbar 1) : Set (SymmFrobenius (Fin 6))) ⊆
      (S24.toAffineSubspace : Set (SymmFrobenius (Fin 6))) := by
    intro H hH
    obtain ⟨_, _, _, h00, _, _⟩ := exampleThreeSdp.mem_coneC_aligned_decomp hAlign hH
    exact h00 2 4 (by simp) (by simp) (Or.inl ⟨by decide, by decide⟩)
  have haff_sub : (affineSpan ℝ (exampleThreeSdp.coneC (exampleThreeZbar 1) :
      Set (SymmFrobenius (Fin 6))) : Set (SymmFrobenius (Fin 6))) ⊆
      (S24.toAffineSubspace : Set (SymmFrobenius (Fin 6))) :=
    affineSpan_le.mpr hcone_sub
  intro hsub
  have hh2 : √2 < |(2 : ℝ)| := by
    rw [abs_of_pos (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hmem_aff := hsub ⟨exampleThreeH 2 0, exampleThreeH_mem_coneC zero_lt_one le_rfl, rfl⟩
  have h24_zero : (exampleThreeSdp.mdvZ (exampleThreeZbar 1) (exampleThreeH 2 0)).toMatrix 2 4 =
      0 := haff_sub hmem_aff
  rw [exampleThreeSdp_mdvZ_case2 zero_lt_one hh2, symm6_24] at h24_zero
  have hne : √2 * (2 : ℝ) / 12 ≠ 0 := by positivity
  exact hne h24_zero

/-- **Proposition 9 (`prop:mdvZ-continuity:discontinuity`, `sections/mdvZ_continuity.tex:13`)**:
there exist an SDP `(A, b, C)` satisfying `HasStrictComplementarity`, `Zbar ∈ diffOptSet σ`
(`0 < σ`), a sequence `Hseq : ℕ → SymmFrobenius (Fin 6)` in `coneC Zbar`, and a limit
`Hbar ∈ coneC Zbar` with `Tendsto Hseq atTop (𝓝 Hbar)` such that
`¬ Tendsto (fun i ↦ P.mdvZ Zbar (Hseq i)) atTop (𝓝 (P.mdvZ Zbar Hbar))`. -/
theorem prop_mdvZ_continuity_discontinuity :
    ∃ (P : StandardSdp (Fin 6) (Fin 15)) (σ : ℝ) (Zbar : SymmFrobenius (Fin 6))
      (Hseq : ℕ → SymmFrobenius (Fin 6)) (Hbar : SymmFrobenius (Fin 6)),
      P.HasStrictComplementarity ∧ 0 < σ ∧ Zbar ∈ P.diffOptSet σ ∧
        (∀ i, Hseq i ∈ P.coneC Zbar) ∧ Hbar ∈ P.coneC Zbar ∧
        Tendsto Hseq atTop (𝓝 Hbar) ∧
        ¬ Tendsto (fun i ↦ P.mdvZ Zbar (Hseq i)) atTop (𝓝 (P.mdvZ Zbar Hbar)) := by
  let ε : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  let Hseq : ℕ → SymmFrobenius (Fin 6) := fun i ↦ exampleThreeH 2 (ε i)
  let Hbar : SymmFrobenius (Fin 6) := exampleThreeH 2 0
  have hε_pos : ∀ i : ℕ, 0 < ε i := fun i ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hH_eq : exampleThreeH 2 = fun r : ℝ ↦
      exampleThreeH 2 0 + r • symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  (-1) 0 0  0 0  1 := by
    funext r
    simp only [exampleThreeH_def, symm6_smul, symm6_add]
    refine symm6_eq_of_simp_entries _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ <;> simp
  have hH_cont : Continuous (exampleThreeH 2) := by
    rw [hH_eq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hH_tendsto : Tendsto Hseq atTop (𝓝 Hbar) :=
    (hH_cont.tendsto 0).comp hε_tendsto
  have hh2 : √2 < |(2 : ℝ)| := by
    rw [abs_of_pos (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨exampleThreeSdp, 1, exampleThreeZbar 1, Hseq, Hbar,
    exampleThreeSdp_hasStrictComplementarity, zero_lt_one,
    exampleThreeZbar_mem_diffOptSet zero_lt_one,
    fun i ↦ exampleThreeH_mem_coneC zero_lt_one (hε_pos i).le,
    exampleThreeH_mem_coneC zero_lt_one le_rfl, hH_tendsto, fun htend ↦ ?_⟩
  have heval_cont : Continuous (fun M : SymmFrobenius (Fin 6) ↦ M.toMatrix 3 3) := by
    have hlin : IsBoundedLinearMap ℝ (fun M : SymmFrobenius (Fin 6) ↦ M.toMatrix 3 3) :=
      { map_add := fun A B ↦ rfl
        map_smul := fun c A ↦ rfl
        bound := ⟨1, zero_lt_one, fun M ↦ by
          have hle := M.norm_sq_eq_sum_sq
          have hterm : M.toMatrix 3 3 ^ 2 ≤ ∑ i, ∑ j, M.toMatrix i j ^ 2 :=
            Finset.single_le_sum (f := fun i ↦ ∑ j, M.toMatrix i j ^ 2)
              (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ 3) |>.trans'
              (Finset.single_le_sum (f := fun j ↦ M.toMatrix 3 j ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 3))
          nlinarith [Real.norm_eq_abs (M.toMatrix 3 3), sq_abs (M.toMatrix 3 3), norm_nonneg M]⟩ }
    exact hlin.continuous
  have htend_33 :
      Tendsto (fun i ↦ (exampleThreeSdp.mdvZ (exampleThreeZbar 1) (Hseq i)).toMatrix 3 3)
        atTop (𝓝 ((exampleThreeSdp.mdvZ (exampleThreeZbar 1) Hbar).toMatrix 3 3)) :=
    (heval_cont.tendsto (exampleThreeSdp.mdvZ (exampleThreeZbar 1) Hbar)).comp htend
  have hseq_33 : (fun i ↦ (exampleThreeSdp.mdvZ (exampleThreeZbar 1) (Hseq i)).toMatrix 3 3) =
      fun _ ↦ ((2 ^ 2 - 2 : ℝ) / 9) := by
    ext i
    dsimp only [Hseq]
    rw [exampleThreeSdp_mdvZ_case1_pos zero_lt_one (hε_pos i)]
    simp
  have hbar_33 : (exampleThreeSdp.mdvZ (exampleThreeZbar 1) Hbar).toMatrix 3 3 = 0 := by
    dsimp only [Hbar]
    rw [exampleThreeSdp_mdvZ_case2 zero_lt_one hh2]
    simp
  rw [hseq_33, hbar_33, tendsto_const_nhds_iff] at htend_33
  norm_num at htend_33

/-- Joint non-vacuity witness for Example III (`sections/toy_3.tex`). -/
theorem exampleThree_joint_nonvacuity :
    exampleThreeSdp.HasStrictComplementarity ∧
      exampleThreeSdp.IsAlignedDiag 1 (exampleThreeZbar 1) exampleThreeXsc exampleThreeSsc
        (fun i : Fin 6 ↦ i ≤ 2) ![6, 0, 0, 0, 0, -3] ∧
      exampleThreeH 2 0 ∈ exampleThreeSdp.coneC (exampleThreeZbar 1) ∧
      exampleThreeH 2 0 ∉ exampleThreeSdp.coneT 1 (exampleThreeZbar 1) ∧
      exampleThreeH 2 1 ∈ exampleThreeSdp.coneC (exampleThreeZbar 1) ∧
      exampleThreeH 2 1 ∉ exampleThreeSdp.coneT 1 (exampleThreeZbar 1) := by
  refine ⟨exampleThreeSdp_hasStrictComplementarity, ?_,
    exampleThreeH_mem_coneC zero_lt_one le_rfl, exampleThreeH_not_mem_coneT zero_lt_one,
    exampleThreeH_mem_coneC zero_lt_one zero_le_one, exampleThreeH_not_mem_coneT zero_lt_one⟩
  simpa using exampleThreeSdp_isAlignedDiag zero_lt_one

end RangeAndContinuityCounterexamples

end Papers.arxiv_2602_20103
