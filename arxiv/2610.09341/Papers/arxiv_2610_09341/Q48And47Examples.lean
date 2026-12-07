module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Lu, Kenneth R. Brown, "Building codes
   with transversal CCZ using projective geometry and SAT solvers", arXiv:2610.09341 (v2),
   https://arxiv.org/abs/2610.09341. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09341.TransversalCriteria
public import Papers.arxiv_2610_09341.ProjectiveAndXDist
public import Papers.arxiv_2610_09341.SubspaceComplement

/-!
# Worked Examples: `Q_{48}` Parameters, Transversal Pattern, and `[[47, 3, 3]]` Obstruction

Formalizes the concrete code examples and Appendix C.5 computations of Lu and Brown
(`arXiv:2610.09341v2`) using standard Lean axioms:

1. **Worked Example and `Q_{48}` parameters (`\label{eq:exp-chiS}`, `\label{tab:exp-labelmap}`)**:
   connects `colIndicator_fg48Matrix_append` (`\chi_S(u, w) = w_1 + w_2 + w_1 w_2`) to the full
   graph indicator (`\label{eq:exp-graphind}`), proves `SatisfiesCH q48LogicalMatrix fg48Matrix`,
   establishes the degree-6 Reed--Muller coset characterization (`colIndicator_q48Stacked_deg6`),
   verifies `rank = 9`, `d_X = 16`, and `d_Z = 3`, and constructs a realizing parity-check
   `CSSCode` (`exists_cssCode_q48`).
2. **Proposition 3.9 (`\label{prop:exp-q48-tpattern}`, Appendix C.5, Figure 1)**:
   verifies the closed-form flip vector `q48FlipVec` (`hammingNorm q48FlipVec = 22`, block flip
   counts `(6, 6, 10)` on `(1, 0), (0, 1), (1, 1)`, and `26 T + 22 T^\dagger` counts), all exact
   integer signed-weight tables of Appendix C.5 and block-weight sums of
   `\label{table:exp-block-weights}`, `IsSingleQubitTransversalCCZ`, `AdmitsTTdagCCZ`,
   `RealizesLogicalCCZ`, and single-qubit diagonal Clifford witness `q48CliffordCorrection`.
3. **Example 3.7 (`\label{prop:exp-nonnative47}`)**:
   Note that `arXiv:2610.09341v2` cites the `[[47, 3, 3]]` code of Jacinto et al.
   (`[jacintoCompactFactories2026]`) in Example 3.7 without printing its `9 \times 47` generator
   matrix in the source TeX. Here we formalize an explicit projective `s = 6` `[[47, 3, 3]]` CH
   witness (`p47Pts`, `s47Matrix`, `k47Matrix`, `q47CSSCode`) on the affine-4-flat complement
   `P = {v \in \mathbb{F}_2^6 \setminus \{0\} \mid \neg(v_0 = 1 \wedge v_1 = 1)}` exhibiting all
   parameters (`n = 47, k = 3, s = 6, d_X = 16, d_Z = 3`), together with a 15-term linear
   inconsistency certificate over `ZMod 4` proving `¬ AdmitsTTdagCCZ k47Matrix s47Matrix` and
   ruling out every single-qubit diagonal Clifford correction, while confirming existence of an
   entangling `CZ`-assisted diagonal Clifford correction via Theorem 3.3.

## Main declarations

* `Papers.«arxiv-2610.09341».q48Coset10`, `Papers.«arxiv-2610.09341».q48Coset01`,
  `Papers.«arxiv-2610.09341».q48Coset11`, `Papers.«arxiv-2610.09341».q48ExtLabelMap`.
* `Papers.«arxiv-2610.09341».colIndicator_fg48Matrix_eq`,
  `Papers.«arxiv-2610.09341».colIndicator_fg48Matrix_mem_reedMullerCode_two`,
  `Papers.«arxiv-2610.09341».colIndicator_q48Stacked_append`,
  `Papers.«arxiv-2610.09341».colIndicator_q48Stacked_deg6`.
* `Papers.«arxiv-2610.09341».satisfiesCHK_q48`, `Papers.«arxiv-2610.09341».satisfiesCHKS_q48`,
  `Papers.«arxiv-2610.09341».satisfiesCH_q48`, `Papers.«arxiv-2610.09341».rank_fromRows_q48`,
  `Papers.«arxiv-2610.09341».xDist_q48CSSCode`, `Papers.«arxiv-2610.09341».zDist_q48CSSCode`,
  `Papers.«arxiv-2610.09341».parameters_q48CSSCode`, `Papers.«arxiv-2610.09341».exists_cssCode_q48`.
* `Papers.«arxiv-2610.09341».hammingNorm_q48FlipVec`,
  `Papers.«arxiv-2610.09341».q48BlockFlipCounts`,
  `Papers.«arxiv-2610.09341».card_q48SignVec_eq_one_and_neg_one`,
  `Papers.«arxiv-2610.09341».signedWeight_q48SignVec_stabRow`,
  `Papers.«arxiv-2610.09341».signedWeight_q48SignVec_log_mul_stab`,
  `Papers.«arxiv-2610.09341».signedWeight_q48SignVec_stab_mul_stab`,
  `Papers.«arxiv-2610.09341».q48_block_weights`,
  `Papers.«arxiv-2610.09341».isSignVec_q48SignVec`,
  `Papers.«arxiv-2610.09341».isSingleQubitTransversalCCZ_q48`,
  `Papers.«arxiv-2610.09341».admitsTTdagCCZ_q48`,
  `Papers.«arxiv-2610.09341».realizesLogicalCCZ_q48`,
  `Papers.«arxiv-2610.09341».q48CliffordCorrection`,
  `Papers.«arxiv-2610.09341».isSingleQubitDiagCliffordOp_q48CliffordCorrection`,
  `Papers.«arxiv-2610.09341».realizesLogicalCCZ_q48CliffordCorrection`.
* `Papers.«arxiv-2610.09341».p47Pts`, `Papers.«arxiv-2610.09341».s47Matrix`,
  `Papers.«arxiv-2610.09341».k47Matrix`, `Papers.«arxiv-2610.09341».q47CSSCode`,
  `Papers.«arxiv-2610.09341».isProjective_s47Matrix`,
  `Papers.«arxiv-2610.09341».satisfiesCH_q47`,
  `Papers.«arxiv-2610.09341».finrank_s47Matrix`,
  `Papers.«arxiv-2610.09341».rank_fromRows_q47`,
  `Papers.«arxiv-2610.09341».xDist_q47`, `Papers.«arxiv-2610.09341».zDist_q47`,
  `Papers.«arxiv-2610.09341».parameters_q47CSSCode`,
  `Papers.«arxiv-2610.09341».not_exists_zmod4_solution_q47`,
  `Papers.«arxiv-2610.09341».not_admitsTTdagCCZ_q47`,
  `Papers.«arxiv-2610.09341».not_exists_singleQubitDiagCliffordOp_q47`,
  `Papers.«arxiv-2610.09341».exists_isDiagCliffordProduct_q47`.

## Source correspondence

* `arXiv:2610.09341v2`:
  * Section 3.1 (`sections/expedited_criterion.tex`): `\label{eq:exp-graphind}`,
    `\label{eq:exp-chiS}`, `\label{tab:exp-labelmap}`.
  * Section 3.2 (`sections/expedited_criterion.tex`, lines 336–405): Example 3.7
    (`\label{prop:exp-nonnative47}`), `Q_{48}` parameters, and Proposition 3.9
    (`\label{prop:exp-q48-tpattern}`, `\label{eq:exp-tpattern}`).
  * Appendix C.5 (`sections/expedited_appendix_artifacts.tex`, lines 562–675): signed-weight
    tables and `\label{table:exp-block-weights}`.
  * Figure 1 (`figures/tpattern_closedform.tex`, `\label{fig:exp-tpattern-grid}`).
-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. Coset labels and fast computable bridge for `FGBlockCoord 4 2` -/

/-- Coset label `w^{(1)} = (1, 0) ∈ 𝔽₂² \ {0}` (`\label{tab:exp-labelmap}`). -/
def q48Coset10 : NonzeroBitVec 2 := ⟨![1, 0], by decide⟩

theorem q48Coset10_def : q48Coset10 = ⟨![1, 0], by decide⟩ := by rfl

/-- Coset label `w^{(2)} = (0, 1) ∈ 𝔽₂² \ {0}` (`\label{tab:exp-labelmap}`). -/
def q48Coset01 : NonzeroBitVec 2 := ⟨![0, 1], by decide⟩

theorem q48Coset01_def : q48Coset01 = ⟨![0, 1], by decide⟩ := by rfl

/-- Coset label `w^{(3)} = (1, 1) ∈ 𝔽₂² \ {0}` (`\label{tab:exp-labelmap}`). -/
def q48Coset11 : NonzeroBitVec 2 := ⟨![1, 1], by decide⟩

theorem q48Coset11_def : q48Coset11 = ⟨![1, 1], by decide⟩ := by rfl

private lemma q48Coset_pairwise_ne :
    q48Coset10 ≠ q48Coset01 ∧ q48Coset10 ≠ q48Coset11 ∧ q48Coset01 ≠ q48Coset11 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hc := congrArg (fun w : NonzeroBitVec 2 ↦ w.1 0) h <;>
    have hc1 := congrArg (fun w : NonzeroBitVec 2 ↦ w.1 1) h <;>
    simp [q48Coset10_def, q48Coset01_def, q48Coset11_def] at hc hc1

private def bitZ (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private lemma bitZ_false : bitZ false = 0 := rfl

private lemma bitZ_true : bitZ true = 1 := rfl

private lemma bitZ_add (a b : Bool) : bitZ a + bitZ b = bitZ (xor a b) := by
  cases a <;> cases b <;> decide

private lemma bitZ_mul (a b : Bool) : bitZ a * bitZ b = bitZ (a && b) := by
  cases a <;> cases b <;> decide

private lemma bitZ_one_add (a : Bool) : 1 + bitZ a = bitZ (!a) := by
  cases a <;> decide

private lemma bitZ_ne_zero_iff (a : Bool) : bitZ a ≠ 0 ↔ a = true := by
  cases a <;> decide

private lemma zmod2_smul_bitZ (c : ZMod 2) (a : Bool) :
    c * bitZ a = bitZ (decide (c = 1) && a) := by
  have hc : c = 0 ∨ c = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c
  rcases hc with rfl | rfl <;> cases a <;> decide

private def vec4OfBools (u0 u1 u2 u3 : Bool) : Fin 4 → ZMod 2 :=
  ![bitZ u0, bitZ u1, bitZ u2, bitZ u3]

private def fg48Coord (b : Fin 3) (u0 u1 u2 u3 : Bool) : FGBlockCoord 4 2 :=
  (match b with | 0 => q48Coset10 | 1 => q48Coset01 | 2 => q48Coset11, vec4OfBools u0 u1 u2 u3)

private def nz2EquivFin3 : Fin 3 ≃ NonzeroBitVec 2 where
  toFun | 0 => q48Coset10 | 1 => q48Coset01 | 2 => q48Coset11
  invFun w := if w.1 0 = 1 then (if w.1 1 = 0 then 0 else 2) else 1
  left_inv b := by
    fin_cases b <;> simp [q48Coset10_def, q48Coset01_def, q48Coset11_def]
  right_inv w := by
    have hz : w.1 0 = 0 ∨ w.1 0 = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (w.1 0)
    have ho : w.1 1 = 0 ∨ w.1 1 = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (w.1 1)
    rcases hz with h0 | h0 <;> rcases ho with h1 | h1
    · exfalso; apply w.2; ext i; fin_cases i <;> assumption
    · apply NonzeroBitVec.ext; ext i; fin_cases i <;> simp [h0, h1, q48Coset01_def]
    · apply NonzeroBitVec.ext; ext i; fin_cases i <;> simp [h0, h1, q48Coset10_def]
    · apply NonzeroBitVec.ext; ext i; fin_cases i <;> simp [h0, h1, q48Coset11_def]

private def bool4EquivVec4 : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → ZMod 2) where
  toFun p := vec4OfBools p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun u := (decide (u 0 = 1), decide (u 1 = 1), decide (u 2 = 1), decide (u 3 = 1))
  left_inv p := by
    rcases p with ⟨u0, u1, u2, u3⟩; cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> rfl
  right_inv u := by
    have hb : ∀ x : ZMod 2, bitZ (decide (x = 1)) = x := by decide
    ext i; fin_cases i <;> simp [vec4OfBools, hb]

private def fg48Equiv : (Fin 3 × Bool × Bool × Bool × Bool) ≃ FGBlockCoord 4 2 where
  toFun p := fg48Coord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  invFun c := (nz2EquivFin3.symm c.1, bool4EquivVec4.symm c.2)
  left_inv p := by
    rcases p with ⟨b, u0, u1, u2, u3⟩
    exact Prod.ext (nz2EquivFin3.left_inv b) (bool4EquivVec4.left_inv (u0, u1, u2, u3))
  right_inv c := Prod.ext (nz2EquivFin3.right_inv c.1) (bool4EquivVec4.right_inv c.2)

private def sumBool4 (f : Bool → Bool → Bool → Bool → ℕ) : ℕ :=
  let s2 (g : Bool → Bool → ℕ) := g false false + g false true + g true false + g true true
  s2 fun u0 u1 ↦ s2 fun u2 u3 ↦ f u0 u1 u2 u3

private def sumBlock48 (f : Fin 3 → Bool → Bool → Bool → Bool → ℕ) : ℕ :=
  sumBool4 (f 0) + sumBool4 (f 1) + sumBool4 (f 2)

private def sumBlock48Int (f : Fin 3 → Bool → Bool → Bool → Bool → ℤ) : ℤ :=
  let s2 (g : Bool → Bool → ℤ) := g false false + g false true + g true false + g true true
  let s4 (h : Bool → Bool → Bool → Bool → ℤ) := s2 fun u0 u1 ↦ s2 fun u2 u3 ↦ h u0 u1 u2 u3
  s4 (f 0) + s4 (f 1) + s4 (f 2)

private lemma hammingNorm_fg48Coord {v : FGBlockCoord 4 2 → ZMod 2}
    {p : Fin 3 → Bool → Bool → Bool → Bool → Bool}
    (hv : ∀ b u0 u1 u2 u3, v (fg48Coord b u0 u1 u2 u3) = bitZ (p b u0 u1 u2 u3)) :
    hammingNorm v = sumBlock48 (fun b u0 u1 u2 u3 ↦ if p b u0 u1 u2 u3 then 1 else 0) := by
  rw [hammingNorm, Finset.card_filter, ← Equiv.sum_comp fg48Equiv]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, fg48Equiv, Equiv.coe_fn_mk, hv,
    bitZ_ne_zero_iff, Fintype.sum_bool, sumBlock48, sumBool4]
  ac_rfl

private lemma hammingNorm_block4_eq_sumBool4 {w : (Fin 4 → ZMod 2) → ZMod 2}
    {p : Bool → Bool → Bool → Bool → Bool}
    (hw : ∀ u0 u1 u2 u3, w (vec4OfBools u0 u1 u2 u3) = bitZ (p u0 u1 u2 u3)) :
    hammingNorm w = sumBool4 (fun u0 u1 u2 u3 ↦ if p u0 u1 u2 u3 then 1 else 0) := by
  rw [hammingNorm, Finset.card_filter, ← Equiv.sum_comp bool4EquivVec4]
  simp only [bool4EquivVec4, Equiv.coe_fn_mk, hw, bitZ_ne_zero_iff, Fintype.sum_prod_type,
    Fintype.sum_bool, sumBool4]
  ac_rfl

private lemma signedWeight_fg48Coord {Γ : FGBlockCoord 4 2 → ℤ} {v : FGBlockCoord 4 2 → ZMod 2}
    {g : Fin 3 → Bool → Bool → Bool → Bool → ℤ}
    {p : Fin 3 → Bool → Bool → Bool → Bool → Bool}
    (hΓ : ∀ b u0 u1 u2 u3, Γ (fg48Coord b u0 u1 u2 u3) = g b u0 u1 u2 u3)
    (hv : ∀ b u0 u1 u2 u3, v (fg48Coord b u0 u1 u2 u3) = bitZ (p b u0 u1 u2 u3)) :
    signedWeight Γ v =
      sumBlock48Int (fun b u0 u1 u2 u3 ↦ if p b u0 u1 u2 u3 then g b u0 u1 u2 u3 else 0) := by
  rw [signedWeight_def, ← Equiv.sum_comp fg48Equiv]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, fg48Equiv, Equiv.coe_fn_mk, hΓ, hv]
  have hbit : ∀ (a : Bool) (z : ℤ), (if bitZ a = 0 then (0 : ℤ) else z) = if a then z else 0 := by
    intro a z; cases a <;> simp [bitZ]
  simp_rw [hbit]
  simp only [Fintype.sum_bool, sumBlock48Int]
  ac_rfl

private def q48SBit (l : Fin 6) (b : Fin 3) (u0 u1 u2 u3 : Bool) : Bool :=
  match l with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => b != 1 | 5 => b != 0

private def q48KBit (i : Fin 3) (b : Fin 3) (u0 u1 u2 u3 : Bool) : Bool :=
  match b, i with
  | 0, 0 => xor u0 u2
  | 0, 1 => !(xor u0 (xor u1 (xor u2 u3)))
  | 0, 2 => !(xor u0 (xor (u0 && u1) (xor (u0 && u3) (u2 && u3))))
  | 1, 0 => !u2
  | 1, 1 => !(xor u0 (xor u2 (xor (u0 && u2) (u0 && u3))))
  | 1, 2 => xor u0 (xor (u0 && u1) (xor (u1 && u2) (xor (u1 && u3) (u2 && u3))))
  | 2, 0 => u3
  | 2, 1 => xor u2 (xor u3 (xor (u0 && u2) (u0 && u3)))
  | 2, 2 => xor u0 (xor u2 (xor (u0 && u3) (xor (u1 && u2) (u1 && u3))))

private def q48FlipBit (b : Fin 3) (u0 u1 u2 u3 : Bool) : Bool :=
  let q1 := xor u0 (xor u1 (xor u2 (xor (u0 && u2) (xor (u1 && u2) (u1 && u3)))))
  let q2 := xor u2 (xor u3 (xor (u0 && u1) (xor (u0 && u3) (u2 && u3))))
  xor u2 (xor ((b != 1) && q1) ((b != 0) && q2))

private lemma fg48Matrix_row_fg48Coord (l : Fin 6) (b : Fin 3) (u0 u1 u2 u3 : Bool) :
    fg48Matrix.row l (fg48Coord b u0 u1 u2 u3) = bitZ (q48SBit l b u0 u1 u2 u3) := by
  rw [Matrix.row_apply, fg48Matrix_def, subspaceComplementBlockMatrix_def, Matrix.of_apply]
  fin_cases l <;> fin_cases b <;>
    simp [fg48Coord, q48SBit, vec4OfBools, q48Coset10_def, q48Coset01_def, q48Coset11_def, bitZ] <;>
    split_ifs <;> simp_all

private lemma q48LogicalMatrix_row_fg48Coord (i : Fin 3) (b : Fin 3) (u0 u1 u2 u3 : Bool) :
    q48LogicalMatrix.row i (fg48Coord b u0 u1 u2 u3) = bitZ (q48KBit i b u0 u1 u2 u3) := by
  rw [Matrix.row_apply, q48LogicalMatrix_apply, q48LabelMap_def]
  fin_cases i <;> fin_cases b <;>
    simp [fg48Coord, q48KBit, vec4OfBools, q48Coset10_def, q48Coset01_def, q48Coset11_def,
      bitZ_add, bitZ_mul, bitZ_one_add]

private lemma q48FlipVec_fg48Coord (b : Fin 3) (u0 u1 u2 u3 : Bool) :
    q48FlipVec (fg48Coord b u0 u1 u2 u3) = bitZ (q48FlipBit b u0 u1 u2 u3) := by
  rw [q48FlipVec_apply, q48FlipPoly_def, q48PolyQ1_def, q48PolyQ2_def]
  fin_cases b <;>
    simp [fg48Coord, q48FlipBit, vec4OfBools, q48Coset10_def, q48Coset01_def, q48Coset11_def,
      bitZ_add, bitZ_mul]

private lemma q48SignVec_fg48Coord (b : Fin 3) (u0 u1 u2 u3 : Bool) :
    q48SignVec (fg48Coord b u0 u1 u2 u3) = if q48FlipBit b u0 u1 u2 u3 then -1 else 1 := by
  rw [q48SignVec_apply, q48FlipVec_fg48Coord]
  cases q48FlipBit b u0 u1 u2 u3 <;> decide

/-! ### 2. Column indicators (`\label{eq:exp-chiS}`, `\label{eq:exp-graphind}`) -/

/-- Extended quadratic label map `κ : (Fin 6 → ZMod 2) → (Fin 3 → ZMod 2)` on syndromes
`(u, w) ∈ 𝔽₂⁴ × 𝔽₂²` (`\label{tab:exp-labelmap}`). -/
def q48ExtLabelMap (β : Fin 6 → ZMod 2) : Fin 3 → ZMod 2 :=
  let u : Fin 4 → ZMod 2 := fun i ↦ β (Fin.castAdd 2 i)
  let w : Fin 2 → ZMod 2 := fun l ↦ β (Fin.natAdd 4 l)
  if w 0 = 1 ∧ w 1 = 0 then
    ![u 0 + u 2,
      1 + u 0 + u 1 + u 2 + u 3,
      1 + u 0 + u 0 * u 1 + u 0 * u 3 + u 2 * u 3]
  else if w 0 = 0 ∧ w 1 = 1 then
    ![1 + u 2,
      1 + u 0 + u 2 + u 0 * u 2 + u 0 * u 3,
      u 0 + u 0 * u 1 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3]
  else
    ![u 3,
      u 2 + u 3 + u 0 * u 2 + u 0 * u 3,
      u 0 + u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3]

theorem q48ExtLabelMap_def (β : Fin 6 → ZMod 2) :
    q48ExtLabelMap β =
      (let u : Fin 4 → ZMod 2 := fun i ↦ β (Fin.castAdd 2 i)
      let w : Fin 2 → ZMod 2 := fun l ↦ β (Fin.natAdd 4 l)
      if w 0 = 1 ∧ w 1 = 0 then
        ![u 0 + u 2,
          1 + u 0 + u 1 + u 2 + u 3,
          1 + u 0 + u 0 * u 1 + u 0 * u 3 + u 2 * u 3]
      else if w 0 = 0 ∧ w 1 = 1 then
        ![1 + u 2,
          1 + u 0 + u 2 + u 0 * u 2 + u 0 * u 3,
          u 0 + u 0 * u 1 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3]
      else
        ![u 3,
          u 2 + u 3 + u 0 * u 2 + u 0 * u 3,
          u 0 + u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3]) := by rfl

private lemma q48ExtLabelMap_col_fg48Matrix (c : FGBlockCoord 4 2) :
    q48ExtLabelMap (fg48Matrix.col c) = q48LogicalMatrix.col c := by
  ext i
  rw [q48ExtLabelMap_def, Matrix.col_apply, q48LogicalMatrix_apply, q48LabelMap_def]
  have hu (k : Fin 4) : fg48Matrix.col c (Fin.castAdd 2 k) = c.2 k := by
    simp [fg48Matrix_def, Matrix.col_apply]
  have hw (l : Fin 2) : fg48Matrix.col c (Fin.natAdd 4 l) = c.1.1 l := by
    simp [fg48Matrix_def, Matrix.col_apply]
  dsimp only
  simp only [hu, hw]

/-- **Worked Example (`FG48` column indicator, `\label{eq:exp-chiS}`)**:
`χ_{S_{FG48}}(v) = v_4 + v_5 + v_4 v_5` on `𝔽₂⁶`. -/
theorem colIndicator_fg48Matrix_eq :
    colIndicator fg48Matrix = fun v : Fin 6 → ZMod 2 ↦
      v (Fin.natAdd 4 (0 : Fin 2)) + v (Fin.natAdd 4 (1 : Fin 2)) +
        v (Fin.natAdd 4 (0 : Fin 2)) * v (Fin.natAdd 4 (1 : Fin 2)) := by
  ext v
  have hv : v = Fin.append (fun i : Fin 4 ↦ v (Fin.castAdd 2 i))
      (fun l : Fin 2 ↦ v (Fin.natAdd 4 l)) := by
    ext r; fin_cases r <;> rfl
  conv_lhs => rw [hv]
  exact colIndicator_fg48Matrix_append _ _

/-- The stabilizer column indicator `χ_{S_{FG48}}` has exact Reed--Muller degree `2`:
`χ_{S_{FG48}} ∈ RM(2, 6) \ RM(1, 6)` (`\label{eq:exp-chiS}`). -/
theorem colIndicator_fg48Matrix_mem_reedMullerCode_two :
    colIndicator fg48Matrix ∈ TauCeti.reedMullerCode (ZMod 2) 2 6 ∧
      colIndicator fg48Matrix ∉ TauCeti.reedMullerCode (ZMod 2) 1 6 := by
  rw [colIndicator_fg48Matrix_eq]
  let i4 : Fin 6 := Fin.natAdd 4 (0 : Fin 2)
  let i5 : Fin 6 := Fin.natAdd 4 (1 : Fin 2)
  have hmem : (fun v : Fin 6 → ZMod 2 ↦ v i4 + v i5 + v i4 * v i5) =
      TauCeti.monomialFun (ZMod 2) (Pi.single i4 1) +
      TauCeti.monomialFun (ZMod 2) (Pi.single i5 1) +
      TauCeti.monomialFun (ZMod 2) (Pi.single i4 1 + Pi.single i5 1) := by
    ext v
    have h4 : TauCeti.monomialFun (ZMod 2) (Pi.single i4 1) v = v i4 := by
      rw [TauCeti.monomialFun_apply, Finset.prod_eq_single i4]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h5 : TauCeti.monomialFun (ZMod 2) (Pi.single i5 1) v = v i5 := by
      rw [TauCeti.monomialFun_apply, Finset.prod_eq_single i5]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Pi.add_apply, Pi.add_apply, TauCeti.monomialFun_add, Pi.mul_apply, h4, h5]
  refine ⟨?_, fun h1 ↦ ?_⟩
  · rw [hmem]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)
    · exact TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)
    · refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) ?_
      rw [Pi.add_def, Finset.sum_add_distrib]
      simp
  · have hdual : Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) 4 6) =
        TauCeti.reedMullerCode (ZMod 2) 1 6 := by
      rw [TauCeti.euclideanDual_reedMullerCode, ZMod.card 2]; norm_num
    rw [← hdual, Submodule.mem_euclideanDual] at h1
    let g : (Fin 6 → ZMod 2) → ZMod 2 :=
      TauCeti.monomialFun (ZMod 2) (fun r : Fin 6 ↦ if r.val < 4 then 1 else 0)
    have hg_mem : g ∈ TauCeti.reedMullerCode (ZMod 2) 4 6 := by
      refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) ?_
      decide
    have hzero := h1 g hg_mem
    have hneq : g ⬝ᵥ (fun v : Fin 6 → ZMod 2 ↦ v i4 + v i5 + v i4 * v i5) = 1 := by
      have heq : g ⬝ᵥ (fun v : Fin 6 → ZMod 2 ↦ v i4 + v i5 + v i4 * v i5) =
          (∑ u : Fin 4 → ZMod 2, ∏ i : Fin 4, u i) *
            (∑ w : Fin 2 → ZMod 2, (w 0 + w 1 + w 0 * w 1)) := by
        let e6 : ((Fin 4 → ZMod 2) × (Fin 2 → ZMod 2)) ≃ (Fin 6 → ZMod 2) :=
          { toFun := fun p ↦ Fin.append p.1 p.2
            invFun := fun v ↦ (fun i ↦ v (Fin.castAdd 2 i), fun l ↦ v (Fin.natAdd 4 l))
            left_inv := fun ⟨u, w⟩ ↦ by ext <;> simp
            right_inv := fun v ↦ by ext r; fin_cases r <;> rfl }
        rw [dotProduct, ← Equiv.sum_comp e6, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hg_app : g (Fin.append u w) = ∏ i : Fin 4, u i := by
          dsimp only [g]
          rw [TauCeti.monomialFun_apply]
          change (∏ j : Fin (4 + 2), Fin.append u w j ^ if j.val < 4 then 1 else 0) =
            ∏ i : Fin 4, u i
          rw [Fin.prod_univ_add]
          have h1 : (∏ i : Fin 4, Fin.append u w (Fin.castAdd 2 i) ^
              if (Fin.castAdd 2 i).val < 4 then 1 else 0) = ∏ i : Fin 4, u i :=
            Finset.prod_congr rfl fun i _ ↦ by
              have hi : (Fin.castAdd 2 i).val < 4 := i.isLt
              rw [Fin.append_left, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), pow_one]
          have h2 : (∏ l : Fin 2, Fin.append u w (Fin.natAdd 4 l) ^
              if (Fin.natAdd 4 l).val < 4 then 1 else 0) = 1 :=
            Finset.prod_eq_one fun l _ ↦ by
              have hl : ¬ ((Fin.natAdd 4 l).val < 4) := by rw [Fin.val_natAdd]; omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl), pow_zero]
          rw [h1, h2, mul_one]
        change g (Fin.append u w) *
            (Fin.append u w i4 + Fin.append u w i5 + Fin.append u w i4 * Fin.append u w i5) =
          (∏ i : Fin 4, u i) * (w 0 + w 1 + w 0 * w 1)
        rw [hg_app, Fin.append_right u w 0, Fin.append_right u w 1]
      rw [heq]
      have h1u : (∑ u : Fin 4 → ZMod 2, ∏ i : Fin 4, u i) = 1 := by
        rw [← Equiv.sum_comp bool4EquivVec4]
        simp only [bool4EquivVec4, Equiv.coe_fn_mk, vec4OfBools, Fin.prod_univ_four, bitZ,
          Fintype.sum_prod_type, Fintype.sum_bool]
        decide
      have h2w : (∑ w : Fin 2 → ZMod 2, (w 0 + w 1 + w 0 * w 1)) = 1 := by
        let e2 : (Bool × Bool) ≃ (Fin 2 → ZMod 2) :=
          { toFun := fun p ↦ ![bitZ p.1, bitZ p.2]
            invFun := fun w ↦ (decide (w 0 = 1), decide (w 1 = 1))
            left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
            right_inv := fun w ↦ by
              have hb : ∀ x : ZMod 2, bitZ (decide (x = 1)) = x := by decide
              ext i; fin_cases i <;> simp [hb] }
        rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
        decide
      rw [h1u, h2w, one_mul]
    exact one_ne_zero (hneq.symm.trans hzero)

/-- Explicit graph-indicator formula (`\label{eq:exp-graphind}`, `\label{eq:exp-chiS}`) for the
`9 × 48` stacked generator matrix of `Q_{48}` on `𝔽₂⁹`. -/
theorem colIndicator_q48Stacked_append (x : Fin 3 → ZMod 2)
    (u : Fin 4 → ZMod 2) (w : Fin 2 → ZMod 2) :
    colIndicator ((Matrix.fromRows q48LogicalMatrix fg48Matrix).submatrix
        finSumFinEquiv.symm id) (Fin.append x (Fin.append u w)) =
      (w 0 + w 1 + w 0 * w 1) *
        ∏ i : Fin 3, (1 + x i + q48ExtLabelMap (Fin.append u w) i) := by
  rw [colIndicator_stacked_append q48ExtLabelMap_col_fg48Matrix, colIndicator_fg48Matrix_append]

/-! ### 3. Campbell--Howard conditions, degree-6 indicator, and `[[48, 3, 3]]` parameters -/

/-- `q48LogicalMatrix` satisfies the logical-only Campbell--Howard conditions **K1--K3**. -/
theorem satisfiesCHK_q48 : SatisfiesCHK q48LogicalMatrix := by
  rw [satisfiesCHK_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hv := q48LogicalMatrix_row_fg48Coord i
    rw [hammingNorm_fg48Coord hv, Nat.even_iff]
    clear hv; revert i; decide
  · intro i i' hne
    have hv : ∀ b u0 u1 u2 u3, (q48LogicalMatrix.row i * q48LogicalMatrix.row i')
        (fg48Coord b u0 u1 u2 u3) = bitZ (q48KBit i b u0 u1 u2 u3 && q48KBit i' b u0 u1 u2 u3) :=
      fun b u0 u1 u2 u3 ↦ by
        rw [Pi.mul_apply, q48LogicalMatrix_row_fg48Coord, q48LogicalMatrix_row_fg48Coord, bitZ_mul]
    rw [hammingNorm_fg48Coord hv, Nat.even_iff]
    clear hv; revert i i' hne; decide
  · have hv : ∀ b u0 u1 u2 u3,
        (q48LogicalMatrix.row 0 * q48LogicalMatrix.row 1 * q48LogicalMatrix.row 2)
          (fg48Coord b u0 u1 u2 u3) =
          bitZ (q48KBit 0 b u0 u1 u2 u3 && q48KBit 1 b u0 u1 u2 u3 && q48KBit 2 b u0 u1 u2 u3) :=
      fun b u0 u1 u2 u3 ↦ by
        rw [Pi.mul_apply, Pi.mul_apply, q48LogicalMatrix_row_fg48Coord,
          q48LogicalMatrix_row_fg48Coord, q48LogicalMatrix_row_fg48Coord, bitZ_mul, bitZ_mul]
    rw [hammingNorm_fg48Coord hv, Nat.odd_iff]
    decide

/-- `q48LogicalMatrix` and `fg48Matrix` satisfy the mixed Campbell--Howard conditions **KS1--KS3**.
-/
theorem satisfiesCHKS_q48 : SatisfiesCHKS q48LogicalMatrix fg48Matrix := by
  rw [satisfiesCHKS_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i l
    have hv : ∀ b u0 u1 u2 u3, (q48LogicalMatrix.row i * fg48Matrix.row l)
        (fg48Coord b u0 u1 u2 u3) = bitZ (q48KBit i b u0 u1 u2 u3 && q48SBit l b u0 u1 u2 u3) :=
      fun b u0 u1 u2 u3 ↦ by
        rw [Pi.mul_apply, q48LogicalMatrix_row_fg48Coord, fg48Matrix_row_fg48Coord, bitZ_mul]
    rw [hammingNorm_fg48Coord hv, Nat.even_iff]
    clear hv; revert i l; decide
  · intro i i' l hne
    have hv : ∀ b u0 u1 u2 u3, (q48LogicalMatrix.row i * q48LogicalMatrix.row i' * fg48Matrix.row l)
        (fg48Coord b u0 u1 u2 u3) = bitZ (q48KBit i b u0 u1 u2 u3 &&
          q48KBit i' b u0 u1 u2 u3 && q48SBit l b u0 u1 u2 u3) :=
      fun b u0 u1 u2 u3 ↦ by
        rw [Pi.mul_apply, Pi.mul_apply, q48LogicalMatrix_row_fg48Coord,
          q48LogicalMatrix_row_fg48Coord, fg48Matrix_row_fg48Coord, bitZ_mul, bitZ_mul]
    rw [hammingNorm_fg48Coord hv, Nat.even_iff]
    clear hv; revert i i' l hne; decide
  · intro i l l' hne
    have hv : ∀ b u0 u1 u2 u3, (q48LogicalMatrix.row i * fg48Matrix.row l * fg48Matrix.row l')
        (fg48Coord b u0 u1 u2 u3) = bitZ (q48KBit i b u0 u1 u2 u3 &&
          q48SBit l b u0 u1 u2 u3 && q48SBit l' b u0 u1 u2 u3) :=
      fun b u0 u1 u2 u3 ↦ by
        rw [Pi.mul_apply, Pi.mul_apply, q48LogicalMatrix_row_fg48Coord, fg48Matrix_row_fg48Coord,
          fg48Matrix_row_fg48Coord, bitZ_mul, bitZ_mul]
    rw [hammingNorm_fg48Coord hv, Nat.even_iff]
    clear hv; revert i l l' hne; decide

/-- `Q_{48}` satisfies all nine Campbell--Howard conditions (`\label{tab:exp-labelmap}`). -/
theorem satisfiesCH_q48 : SatisfiesCH q48LogicalMatrix fg48Matrix :=
  satisfiesCH_iff.mpr ⟨satisfiesCHK_q48, satisfiesCHKS_q48, satisfiesCHS_fg48Matrix⟩

/-- **Lemma 3.2 specialization to `Q_{48}`**: the `9 × 48` stacked column indicator belongs to
`specialCosetRep 6 + RM(5, 9)` and has exact degree `6` (`∈ RM(6, 9) \ RM(5, 9)`). -/
theorem colIndicator_q48Stacked_deg6 :
    let G := (Matrix.fromRows q48LogicalMatrix fg48Matrix).submatrix finSumFinEquiv.symm id
    colIndicator G - specialCosetRep 6 ∈ TauCeti.reedMullerCode (ZMod 2) (5 : ℤ) 9 ∧
      colIndicator G ∈ TauCeti.reedMullerCode (ZMod 2) (6 : ℤ) 9 ∧
      colIndicator G ∉ TauCeti.reedMullerCode (ZMod 2) (5 : ℤ) 9 := by
  have hproj : Function.Injective fg48Matrix.col :=
    (isProjective_generatedBy_iff.mp (fg48Code_def ▸ isProjective_fg48Code)).2
  have hinjG : Function.Injective
      ((Matrix.fromRows q48LogicalMatrix fg48Matrix).submatrix finSumFinEquiv.symm id).col := by
    intro c₁ c₂ h
    apply hproj
    ext l
    simpa [Matrix.col_apply] using congrFun h (finSumFinEquiv (Sum.inr l))
  have heven : Even (Fintype.card (FGBlockCoord 4 2)) := by
    rw [card_fg48Coord]; exact ⟨24, rfl⟩
  simpa using colIndicator_mem_reedMullerCode_exact (s := 6) heven hinjG satisfiesCH_q48

/-- The `9 × 48` stacked generator matrix of `Q_{48}` has rank `9` over `𝔽₂`. -/
theorem rank_fromRows_q48 : (Matrix.fromRows q48LogicalMatrix fg48Matrix).rank = 9 := by
  rw [← Matrix.finrank_generatedBy, ← NestedCSSCode.ofStacked_c₁, ← q48CSSCode_def,
    ← q48CSSCode.xStabRank_add_logicalDim]
  have hx : q48CSSCode.xStabRank = 6 := by
    rw [NestedCSSCode.xStabRank_def, q48CSSCode_def, NestedCSSCode.ofStacked_c₂, ← fg48Code_def,
      finrank_fg48Code]
  have hk : q48CSSCode.logicalDim = 3 := q48CSSCode_def ▸ satisfiesCH_q48.logicalDim_eq_three
  omega

/-- Exact `X`-distance `d_X = 16` of `Q_{48}` (`sections/expedited_criterion.tex`, L376). -/
theorem xDist_q48CSSCode : q48CSSCode.xDist = 16 := by
  have hmf : IsMultiplicityFree q48LogicalMatrix fg48Matrix :=
    isMultiplicityFree_of_isProjective q48LogicalMatrix (fg48Code_def ▸ isProjective_fg48Code)
  have hge : 16 ≤ q48CSSCode.xDist := by
    rw [q48CSSCode_def]
    exact sixteen_le_xDist_of_satisfiesCH satisfiesCH_q48 hmf
  let w : FGBlockCoord 4 2 → ZMod 2 :=
    q48LogicalMatrix.row 0 + fg48Matrix.row 0 + fg48Matrix.row 2
  have hw_c1 : w ∈ q48CSSCode.c₁ := by
    rw [q48CSSCode_def, NestedCSSCode.mem_ofStacked_c₁_iff]
    refine ⟨Pi.single 0 1, Pi.single 0 1 + Pi.single 2 1, ?_⟩
    ext c
    simp [w, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Pi.single_apply, add_assoc]
  have hw_not_c2 : w ∉ q48CSSCode.c₂ := by
    rw [q48CSSCode_def, NestedCSSCode.ofStacked_c₂]
    intro hmem
    have hK0 : Pi.single (0 : Fin 3) (1 : ZMod 2) ᵥ* q48LogicalMatrix ∈ fg48Matrix.generatedBy := by
      have hsub : w - (Pi.single 0 1 + Pi.single 2 1) ᵥ* fg48Matrix ∈ fg48Matrix.generatedBy := by
        refine fg48Matrix.generatedBy.sub_mem hmem (Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩)
      have heq : w - (Pi.single 0 1 + Pi.single 2 1) ᵥ* fg48Matrix =
          Pi.single (0 : Fin 3) (1 : ZMod 2) ᵥ* q48LogicalMatrix := by
        ext c
        simp [w, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Pi.single_apply, add_assoc]
      exact heq ▸ hsub
    have h0 := satisfiesCH_q48.eq_zero_of_vecMul_mem_generatedBy hK0
    have h10 : (1 : ZMod 2) = 0 := by simpa using congrFun h0 0
    exact one_ne_zero h10
  have hwt16 : hammingNorm w = 16 := by
    have hw : ∀ b u0 u1 u2 u3, w (fg48Coord b u0 u1 u2 u3) =
        bitZ (xor (xor (q48KBit 0 b u0 u1 u2 u3) (q48SBit 0 b u0 u1 u2 u3))
          (q48SBit 2 b u0 u1 u2 u3)) := fun b u0 u1 u2 u3 ↦ by
      simp only [w, Pi.add_apply, q48LogicalMatrix_row_fg48Coord, fg48Matrix_row_fg48Coord,
        bitZ_add]
    rw [hammingNorm_fg48Coord hw]
    decide
  have hle : q48CSSCode.xDist ≤ 16 :=
    hwt16 ▸ q48CSSCode.xDist_le_hammingNorm (NestedCSSCode.mem_xLogicals_iff.mpr ⟨hw_c1, hw_not_c2⟩)
  exact le_antisymm hle hge

/-- Exact `Z`-distance `d_Z = 3` of `Q_{48}` (`sections/expedited_criterion.tex`, L376). -/
theorem zDist_q48CSSCode : q48CSSCode.zDist = 3 := by
  have hk3 : q48CSSCode.logicalDim = 3 := q48CSSCode_def ▸ satisfiesCH_q48.logicalDim_eq_three
  have hlt : q48CSSCode.c₂ < q48CSSCode.c₁ :=
    q48CSSCode.c₂_lt_c₁_iff_pos_logicalDim.mpr (by omega)
  have hge : 3 ≤ q48CSSCode.zDist := by
    rw [← ENat.natCast_le_natCast, ← q48CSSCode.enatZDist_eq_coe_zDist hlt]
    exact three_le_enatZDist_q48CSSCode
  let c1 : FGBlockCoord 4 2 := (q48Coset10, 0)
  let c2 : FGBlockCoord 4 2 := (q48Coset01, 0)
  let c3 : FGBlockCoord 4 2 := (q48Coset11, 0)
  let v : FGBlockCoord 4 2 → ZMod 2 := Pi.single c1 1 + Pi.single c2 1 + Pi.single c3 1
  have hne12 : c1 ≠ c2 := fun h ↦ q48Coset_pairwise_ne.1 (congrArg Prod.fst h)
  have hne13 : c1 ≠ c3 := fun h ↦ q48Coset_pairwise_ne.2.1 (congrArg Prod.fst h)
  have hne23 : c2 ≠ c3 := fun h ↦ q48Coset_pairwise_ne.2.2 (congrArg Prod.fst h)
  have hc1 : c1 = fg48Coord 0 false false false false :=
    Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)
  have hc2 : c2 = fg48Coord 1 false false false false :=
    Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)
  have hc3 : c3 = fg48Coord 2 false false false false :=
    Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)
  have hv_c2dual : fg48Matrix *ᵥ v = 0 := by
    ext l
    simp only [v, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.single_apply, mul_add, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply]
    change fg48Matrix.row l c1 + fg48Matrix.row l c2 + fg48Matrix.row l c3 = 0
    rw [hc1, hc2, hc3, fg48Matrix_row_fg48Coord, fg48Matrix_row_fg48Coord,
      fg48Matrix_row_fg48Coord]
    fin_cases l <;> decide
  have hv_not_c1dual : q48LogicalMatrix *ᵥ v ≠ 0 := by
    intro h0
    have hr0 := congrFun h0 0
    simp only [v, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.single_apply, mul_add, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply] at hr0
    change q48LogicalMatrix.row 0 c1 + q48LogicalMatrix.row 0 c2 + q48LogicalMatrix.row 0 c3 = 0
      at hr0
    rw [hc1, hc2, hc3, q48LogicalMatrix_row_fg48Coord, q48LogicalMatrix_row_fg48Coord,
      q48LogicalMatrix_row_fg48Coord] at hr0
    revert hr0; decide
  have hv_zlog : v ∈ q48CSSCode.zLogicals := by
    rw [q48CSSCode_def, NestedCSSCode.mem_zLogicals_ofStacked_iff]
    exact ⟨hv_c2dual, hv_not_c1dual⟩
  have hv_wt : hammingNorm v ≤ 3 := by
    have hsub : (Finset.univ.filter fun c : FGBlockCoord 4 2 ↦ v c ≠ 0) ⊆ {c1, c2, c3} := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      apply hc
      simp [v, hnot.1, hnot.2.1, hnot.2.2]
    calc hammingNorm v ≤ ({c1, c2, c3} : Finset (FGBlockCoord 4 2)).card :=
          Finset.card_le_card hsub
      _ = 3 := by simp [hne12, hne13, hne23]
  have hle : q48CSSCode.zDist ≤ 3 := le_trans (q48CSSCode.zDist_le_hammingNorm hv_zlog) hv_wt
  exact le_antisymm hle hge

/-- Complete `[[48, 3, 3]]` parameter bundle for `q48CSSCode`
(`sections/expedited_criterion.tex`, L373–377). -/
theorem parameters_q48CSSCode :
    Fintype.card (FGBlockCoord 4 2) = 48 ∧
      q48CSSCode.xStabRank = 6 ∧
      q48CSSCode.logicalDim = 3 ∧
      q48CSSCode.xDist = 16 ∧
      q48CSSCode.zDist = 3 ∧
      q48CSSCode.minDist = 3 := by
  have hx : q48CSSCode.xStabRank = 6 := by
    rw [NestedCSSCode.xStabRank_def, q48CSSCode_def, NestedCSSCode.ofStacked_c₂, ← fg48Code_def,
      finrank_fg48Code]
  have hk : q48CSSCode.logicalDim = 3 := q48CSSCode_def ▸ satisfiesCH_q48.logicalDim_eq_three
  refine ⟨card_fg48Coord, hx, hk, xDist_q48CSSCode, zDist_q48CSSCode, ?_⟩
  rw [NestedCSSCode.minDist_def, xDist_q48CSSCode, zDist_q48CSSCode]
  decide

/-- Parity-check `CSSCode` realization of `q48CSSCode` with `6` `X`-checks and `39` `Z`-checks. -/
theorem exists_cssCode_q48 :
    ∃ P : CSSCode (ZMod 2) (Fin 6) (Fin 39) (FGBlockCoord 4 2),
      P.toNestedCSSCode = q48CSSCode ∧
      P.logicalDim = 3 ∧
      P.xMinDistance = 16 ∧
      P.zMinDistance = 3 ∧
      P.minDistance = 3 := by
  obtain ⟨P0, hP0⟩ := q48CSSCode.exists_cssCode
  have hx : q48CSSCode.xStabRank = 6 := parameters_q48CSSCode.2.1
  have hz : q48CSSCode.zStabRank = 39 := by
    have hsum := q48CSSCode.logicalDim_add_xStabRank_add_zStabRank
    rw [card_fg48Coord, parameters_q48CSSCode.2.1, parameters_q48CSSCode.2.2.1] at hsum
    omega
  let eX : Fin 6 ≃ Fin q48CSSCode.xStabRank := finCongr hx.symm
  let eZ : Fin 39 ≃ Fin q48CSSCode.zStabRank := finCongr hz.symm
  let P : CSSCode (ZMod 2) (Fin 6) (Fin 39) (FGBlockCoord 4 2) :=
    { hX := P0.hX.submatrix eX id
      hZ := P0.hZ.submatrix eZ id
      comm := by
        ext a b
        have hc := congrFun (congrFun P0.comm (eX a)) (eZ b)
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using hc }
  have hP : P.toNestedCSSCode = q48CSSCode := by
    rw [← hP0]
    refine NestedCSSCode.ext ?_ ?_
    · simp only [CSSCode.toNestedCSSCode_c₁, CSSCode.zCode_def, P]
      ext v
      simp only [Matrix.mem_checkedBy_iff]
      constructor
      · intro hv
        ext l
        have h := congrFun hv (eZ.symm l)
        simpa [Matrix.mulVec, dotProduct] using h
      · intro hv
        ext l
        have h := congrFun hv (eZ l)
        simpa [Matrix.mulVec, dotProduct] using h
    · simp only [CSSCode.toNestedCSSCode_c₂, CSSCode.xStabilizer_def, P]
      exact Matrix.generatedBy_submatrix_rows_eq_of_surjective P0.hX eX eX.surjective
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  · rw [← CSSCode.toNestedCSSCode_logicalDim, hP]; exact parameters_q48CSSCode.2.2.1
  · rw [← CSSCode.toNestedCSSCode_xDist, hP]; exact xDist_q48CSSCode
  · rw [← CSSCode.toNestedCSSCode_zDist, hP]; exact zDist_q48CSSCode
  · rw [← CSSCode.toNestedCSSCode_minDist, hP]; exact parameters_q48CSSCode.2.2.2.2.2

/-! ### 4. Proposition 3.9 (`\label{prop:exp-q48-tpattern}`, Appendix C.5, Figure 1) -/

/-- Total flip-vector Hamming weight `|γ| = 22` (`\label{prop:exp-q48-tpattern}`). -/
theorem hammingNorm_q48FlipVec : hammingNorm q48FlipVec = 22 := by
  rw [hammingNorm_fg48Coord q48FlipVec_fg48Coord]
  decide

/-- Figure 1 (`\label{fig:exp-tpattern-grid}`) block flip counts: `(6, 6, 10)` on the three
coset blocks `(1, 0)`, `(0, 1)`, and `(1, 1)`. -/
theorem q48BlockFlipCounts :
    hammingNorm (fun u : Fin 4 → ZMod 2 ↦ q48FlipVec (q48Coset10, u)) = 6 ∧
      hammingNorm (fun u : Fin 4 → ZMod 2 ↦ q48FlipVec (q48Coset01, u)) = 6 ∧
      hammingNorm (fun u : Fin 4 → ZMod 2 ↦ q48FlipVec (q48Coset11, u)) = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hammingNorm_block4_eq_sumBool4 fun u0 u1 u2 u3 ↦ q48FlipVec_fg48Coord 0 u0 u1 u2 u3]
    decide
  · rw [hammingNorm_block4_eq_sumBool4 fun u0 u1 u2 u3 ↦ q48FlipVec_fg48Coord 1 u0 u1 u2 u3]
    decide
  · rw [hammingNorm_block4_eq_sumBool4 fun u0 u1 u2 u3 ↦ q48FlipVec_fg48Coord 2 u0 u1 u2 u3]
    decide

/-- Exact `26 T + 22 T^\dagger` physical gate counts (`\label{prop:exp-q48-tpattern}`,
`\label{fig:exp-tpattern-grid}`). -/
theorem card_q48SignVec_eq_one_and_neg_one :
    (Finset.univ.filter fun c : FGBlockCoord 4 2 ↦ q48SignVec c = 1).card = 26 ∧
      (Finset.univ.filter fun c : FGBlockCoord 4 2 ↦ q48SignVec c = -1).card = 22 := by
  have h26 : (Finset.univ.filter fun c : FGBlockCoord 4 2 ↦ q48SignVec c = 1).card = 26 := by
    rw [Finset.card_filter, ← Equiv.sum_comp fg48Equiv]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, fg48Equiv, Equiv.coe_fn_mk,
      q48SignVec_fg48Coord, Fintype.sum_bool]
    decide
  have h22 : (Finset.univ.filter fun c : FGBlockCoord 4 2 ↦ q48SignVec c = -1).card = 22 := by
    rw [Finset.card_filter, ← Equiv.sum_comp fg48Equiv]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, fg48Equiv, Equiv.coe_fn_mk,
      q48SignVec_fg48Coord, Fintype.sum_bool]
    decide
  exact ⟨h26, h22⟩

/-- Exact Appendix C.5 single stabilizer signed-weight table `sw_Γ(S_l)` for `l = 0..5`:
`0, 0, 8, 0, 0, 0` (all `≡ 0 [ZMOD 8]`). -/
theorem signedWeight_q48SignVec_stabRow (l : Fin 6) :
    signedWeight q48SignVec (fg48Matrix.row l) = ![0, 0, 8, 0, 0, 0] l := by
  have hv := fg48Matrix_row_fg48Coord l
  rw [signedWeight_fg48Coord q48SignVec_fg48Coord hv]
  clear hv; revert l; decide

/-- Exact Appendix C.5 mixed logical-stabilizer signed-weight table `sw_Γ(K_i ∧ S_l)` (all
entries `≡ 0 [ZMOD 4]`). -/
theorem signedWeight_q48SignVec_log_mul_stab (i : Fin 3) (l : Fin 6) :
    signedWeight q48SignVec (q48LogicalMatrix.row i * fg48Matrix.row l) =
      ![![0, 0, 4, -4, 0, 0], ![0, 0, 0, -4, 0, -4], ![4, 4, 8, 4, 4, 4]] i l := by
  have hv : ∀ b u0 u1 u2 u3, (q48LogicalMatrix.row i * fg48Matrix.row l)
      (fg48Coord b u0 u1 u2 u3) = bitZ (q48KBit i b u0 u1 u2 u3 && q48SBit l b u0 u1 u2 u3) :=
    fun b u0 u1 u2 u3 ↦ by
      rw [Pi.mul_apply, q48LogicalMatrix_row_fg48Coord, fg48Matrix_row_fg48Coord, bitZ_mul]
  rw [signedWeight_fg48Coord q48SignVec_fg48Coord hv]
  clear hv; revert i l; decide

/-- Exact Appendix C.5 pairwise stabilizer signed-weight table `sw_Γ(S_l ∧ S_{l'})` (all
off-diagonal entries `≡ 0 [ZMOD 4]`). -/
theorem signedWeight_q48SignVec_stab_mul_stab (l l' : Fin 6) :
    signedWeight q48SignVec (fg48Matrix.row l * fg48Matrix.row l') =
      ![![0, 0, 4, 0, 0, 0],
        ![0, 0, 4, 0, 0, 0],
        ![4, 4, 8, 4, 4, 4],
        ![0, 0, 4, 0, 0, 0],
        ![0, 0, 4, 0, 0, -4],
        ![0, 0, 4, 0, -4, 0]] l l' := by
  have hv : ∀ b u0 u1 u2 u3, (fg48Matrix.row l * fg48Matrix.row l')
      (fg48Coord b u0 u1 u2 u3) = bitZ (q48SBit l b u0 u1 u2 u3 && q48SBit l' b u0 u1 u2 u3) :=
    fun b u0 u1 u2 u3 ↦ by
      rw [Pi.mul_apply, fg48Matrix_row_fg48Coord, fg48Matrix_row_fg48Coord, bitZ_mul]
  rw [signedWeight_fg48Coord q48SignVec_fg48Coord hv]
  clear hv; revert l l'; decide

private lemma zmod2_exists_bool (a : ZMod 2) : ∃ b : Bool, a = bitZ b := by
  have ha : a = 0 ∨ a = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a
  rcases ha with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private def fin8OfBools (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 4 else 0) + (if b1 then 2 else 0) + (if b2 then 1 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

private lemma fin8_of_bitZ {a0 a1 a2 : ZMod 2} {b0 b1 b2 : Bool}
    (h0 : a0 = bitZ b0) (h1 : a1 = bitZ b1) (h2 : a2 = bitZ b2)
    (hn : a0.val * 4 + a1.val * 2 + a2.val < 8) :
    (⟨a0.val * 4 + a1.val * 2 + a2.val, hn⟩ : Fin 8) = fin8OfBools b0 b1 b2 :=
  Fin.ext (by
    cases b0 <;> cases b1 <;> cases b2 <;> simp only [fin8OfBools, h0, h1, h2, bitZ] <;> decide)

/-- Exact Appendix C.5 block-weight table (`\label{table:exp-block-weights}`) for all eight logical
inputs `x ∈ 𝔽₂³`: block weights `(|f_1|, |f_2|, |f_3|)` and sums `22, 30, 22, 30, 22, 22, 22, 18`.
-/
theorem q48_block_weights (x : Fin 3 → ZMod 2) :
    let f (w : NonzeroBitVec 2) (u : Fin 4 → ZMod 2) :=
      q48FlipVec (w, u) + (x ᵥ* q48LogicalMatrix) (w, u)
    let w1 := hammingNorm (f q48Coset10)
    let w2 := hammingNorm (f q48Coset01)
    let w3 := hammingNorm (f q48Coset11)
    (w1, w2, w3, w1 + w2 + w3) =
      ![(6, 6, 10, 22), (10, 10, 10, 30), (10, 6, 6, 22), (10, 10, 10, 30),
        (6, 6, 10, 22), (6, 10, 6, 22), (6, 6, 10, 22), (6, 6, 6, 18)]
        ⟨(x 0).val * 4 + (x 1).val * 2 + (x 2).val, by
          have := ZMod.val_lt (x 0); have := ZMod.val_lt (x 1)
          have := ZMod.val_lt (x 2); omega⟩ := by
  obtain ⟨b0, hb0⟩ := zmod2_exists_bool (x 0)
  obtain ⟨b1, hb1⟩ := zmod2_exists_bool (x 1)
  obtain ⟨b2, hb2⟩ := zmod2_exists_bool (x 2)
  have hvec (b : Fin 3) (u0 u1 u2 u3 : Bool) :
      (q48FlipVec (fg48Coord b u0 u1 u2 u3) + (x ᵥ* q48LogicalMatrix) (fg48Coord b u0 u1 u2 u3)) =
        bitZ (xor (q48FlipBit b u0 u1 u2 u3)
          (xor (b0 && q48KBit 0 b u0 u1 u2 u3)
            (xor (b1 && q48KBit 1 b u0 u1 u2 u3) (b2 && q48KBit 2 b u0 u1 u2 u3)))) := by
    have hvm : (x ᵥ* q48LogicalMatrix) (fg48Coord b u0 u1 u2 u3) =
        x 0 * q48LogicalMatrix.row 0 (fg48Coord b u0 u1 u2 u3) +
        (x 1 * q48LogicalMatrix.row 1 (fg48Coord b u0 u1 u2 u3) +
          x 2 * q48LogicalMatrix.row 2 (fg48Coord b u0 u1 u2 u3)) := by
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_assoc]
    have hdec : ∀ a : Bool, decide (bitZ a = 1) = a := by decide
    rw [hvm, q48FlipVec_fg48Coord, q48LogicalMatrix_row_fg48Coord,
      q48LogicalMatrix_row_fg48Coord, q48LogicalMatrix_row_fg48Coord,
      hb0, hb1, hb2, zmod2_smul_bitZ, zmod2_smul_bitZ, zmod2_smul_bitZ,
      hdec, hdec, hdec, bitZ_add, bitZ_add, bitZ_add]
  intro f w1 w2 w3
  let g (b : Fin 3) := sumBool4 fun u0 u1 u2 u3 ↦
    if xor (q48FlipBit b u0 u1 u2 u3)
      (xor (b0 && q48KBit 0 b u0 u1 u2 u3)
        (xor (b1 && q48KBit 1 b u0 u1 u2 u3) (b2 && q48KBit 2 b u0 u1 u2 u3))) then 1 else 0
  have hw1 : w1 = g 0 := hammingNorm_block4_eq_sumBool4 fun u0 u1 u2 u3 ↦ hvec 0 u0 u1 u2 u3
  have hw2 : w2 = g 1 := hammingNorm_block4_eq_sumBool4 fun u0 u1 u2 u3 ↦ hvec 1 u0 u1 u2 u3
  have hw3 : w3 = g 2 := hammingNorm_block4_eq_sumBool4 fun u0 u1 u2 u3 ↦ hvec 2 u0 u1 u2 u3
  rw [hw1, hw2, hw3, fin8_of_bitZ hb0 hb1 hb2 _]
  dsimp only [g]
  clear hw1 hw2 hw3 w1 w2 w3 f g hvec hb0 hb1 hb2 x
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- `q48SignVec` takes values strictly in `{+1, -1}`. -/
theorem isSignVec_q48SignVec : IsSignVec q48SignVec := by
  rw [isSignVec_iff]
  intro c
  rw [q48SignVec_apply]
  split_ifs <;> simp

/-- **Proposition 3.9** (`\label{prop:exp-q48-tpattern}`, `\label{eq:exp-tpattern}`):
`q48SignVec` satisfies the single-qubit transversal CCZ criterion on `Q_{48}`. -/
theorem isSingleQubitTransversalCCZ_q48 :
    IsSingleQubitTransversalCCZ q48LogicalMatrix fg48Matrix q48SignVec := by
  have hsign : (fun c : FGBlockCoord 4 2 ↦ if q48FlipVec c = 0 then (1 : ℤ) else -1) =
      q48SignVec := by
    ext c; exact (q48SignVec_apply c).symm
  rw [← hsign]
  refine isSingleQubitTransversalCCZ_fgBlockCoord_of_satisfiesCH_stabilizer satisfiesCH_q48
    q48FlipVec ?_ ?_ ?_ ?_
  · intro l
    rw [hsign, signedWeight_q48SignVec_stabRow l]
    fin_cases l <;> decide
  · intro i l
    rw [hsign, signedWeight_q48SignVec_log_mul_stab i l]
    fin_cases i <;> fin_cases l <;> decide
  · intro l l' hne
    rw [hsign, signedWeight_q48SignVec_stab_mul_stab l l']
    fin_cases l <;> fin_cases l' <;> first | contradiction | decide
  · intro x
    have hsum_gam : (∑ b : NonzeroBitVec 2,
        (hammingNorm (fun u ↦ q48FlipVec (b, u)) : ℤ)) = 22 := by
      rw [← Equiv.sum_comp nz2EquivFin3, Fin.sum_univ_three]
      have hf := q48BlockFlipCounts
      dsimp only [nz2EquivFin3, Equiv.coe_fn_mk]
      omega
    have hsum_x : (∑ b : NonzeroBitVec 2,
        (hammingNorm (fun u ↦ q48FlipVec (b, u) + (x ᵥ* q48LogicalMatrix) (b, u)) : ℤ)) =
        ((hammingNorm (fun u ↦ q48FlipVec (q48Coset10, u) +
            (x ᵥ* q48LogicalMatrix) (q48Coset10, u)) +
          hammingNorm (fun u ↦ q48FlipVec (q48Coset01, u) +
            (x ᵥ* q48LogicalMatrix) (q48Coset01, u)) +
          hammingNorm (fun u ↦ q48FlipVec (q48Coset11, u) +
            (x ᵥ* q48LogicalMatrix) (q48Coset11, u)) : ℕ) : ℤ) := by
      rw [← Equiv.sum_comp nz2EquivFin3, Fin.sum_univ_three]
      dsimp only [nz2EquivFin3, Equiv.coe_fn_mk]
      push_cast; ring
    have hbw := q48_block_weights x
    dsimp only at hbw
    have hsum_val := congrArg (fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2) hbw
    dsimp only at hsum_val
    rw [hsum_gam, hsum_x, hsum_val]
    obtain ⟨b0, hb0⟩ := zmod2_exists_bool (x 0)
    obtain ⟨b1, hb1⟩ := zmod2_exists_bool (x 1)
    obtain ⟨b2, hb2⟩ := zmod2_exists_bool (x 2)
    rw [fin8_of_bitZ hb0 hb1 hb2 _, cczCubicBit_apply, hb0, hb1, hb2]
    clear hsum_val hbw hsum_x hsum_gam hb0 hb1 hb2 x
    cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- `Q_{48}` admits a single-qubit `T/T^\dagger` implementation of logical CCZ
(`\label{prop:exp-q48-tpattern}`). -/
theorem admitsTTdagCCZ_q48 : AdmitsTTdagCCZ q48LogicalMatrix fg48Matrix :=
  admitsTTdagCCZ_iff.mpr ⟨q48SignVec, isSignVec_q48SignVec, isSingleQubitTransversalCCZ_q48⟩

/-- `transversalTPattern q48SignVec` realizes logical CCZ on `Q_{48}`
(`\label{prop:exp-q48-tpattern}`). -/
theorem realizesLogicalCCZ_q48 :
    RealizesLogicalCCZ q48LogicalMatrix fg48Matrix (transversalTPattern q48SignVec) :=
  (realizesLogicalCCZ_transversalTPattern_iff q48LogicalMatrix fg48Matrix q48SignVec).mpr
    isSingleQubitTransversalCCZ_q48

private lemma physS_pow_three_comm (c₁ c₂ : FGBlockCoord 4 2) :
    Commute (physS c₁ ^ 3) (physS c₂ ^ 3) := by
  have hcomm : physS c₁ ∘ₗ physS c₂ = physS c₂ ∘ₗ physS c₁ := by
    rw [physS_def, physS_def, diagQubitOp_comp, diagQubitOp_comp]
    congr 1; ext v; exact mul_comm _ _
  have hm : physS c₁ * physS c₂ = physS c₂ * physS c₁ := by
    simpa only [Module.End.mul_eq_comp] using hcomm
  exact (Commute.pow_right (Commute.pow_left hm 3) 3)

/-- Explicit single-qubit diagonal Clifford correction `∏_{q48SignVec c = -1} (S_c)^3` realizing
the `26 T + 22 T^\dagger` transversal CCZ pattern of `Q_{48}` as `q48CliffordCorrection ∘ₗ
transversalT`. -/
noncomputable def q48CliffordCorrection :
    QubitSpace (FGBlockCoord 4 2) →ₗ[ℂ] QubitSpace (FGBlockCoord 4 2) :=
  (Finset.univ.filter fun c : FGBlockCoord 4 2 ↦ q48SignVec c = -1).noncommProd
    (fun c ↦ physS c ^ 3) (fun c₁ _ c₂ _ _ ↦ physS_pow_three_comm c₁ c₂)

theorem q48CliffordCorrection_def
    (hcomm : ((Finset.univ.filter fun c : FGBlockCoord 4 2 ↦
        q48SignVec c = -1 : Finset (FGBlockCoord 4 2)) :
      Set (FGBlockCoord 4 2)).Pairwise (Function.onFun Commute fun c ↦ physS c ^ 3)) :
    q48CliffordCorrection =
      (Finset.univ.filter fun c : FGBlockCoord 4 2 ↦ q48SignVec c = -1).noncommProd
        (fun c ↦ physS c ^ 3) hcomm := by rfl

/-- `q48CliffordCorrection` is a product of single-qubit diagonal Clifford gates (`CZ`-free). -/
theorem isSingleQubitDiagCliffordOp_q48CliffordCorrection :
    IsSingleQubitDiagCliffordOp q48CliffordCorrection := by
  rw [isSingleQubitDiagCliffordOp_def,
    q48CliffordCorrection_def (fun c₁ _ c₂ _ _ ↦ physS_pow_three_comm c₁ c₂)]
  refine Submonoid.noncommProd_mem _ _ _ _ fun c _ ↦ ?_
  exact Submonoid.pow_mem _ (Submonoid.subset_closure (Or.inl (Or.inr ⟨c, rfl⟩))) 3

/-- `q48CliffordCorrection ∘ₗ transversalT` realizes logical CCZ on `Q_{48}`. -/
theorem realizesLogicalCCZ_q48CliffordCorrection :
    RealizesLogicalCCZ q48LogicalMatrix fg48Matrix (q48CliffordCorrection ∘ₗ transversalT) := by
  have heq : q48CliffordCorrection ∘ₗ transversalT = transversalTPattern q48SignVec := by
    let Sneg := Finset.univ.filter fun c : FGBlockCoord 4 2 ↦ q48SignVec c = -1
    have hpow3 (c : FGBlockCoord 4 2) :
        physS c ^ 3 = diagQubitOp fun v ↦ if v c = 0 then 1 else omega8 ^ 6 := by
      rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, physS_def, diagQubitOp_comp, diagQubitOp_comp]
      congr 1; ext v; simp only [Pi.mul_apply]; split_ifs <;> ring
    have hprod_eq : ∀ s : Finset (FGBlockCoord 4 2),
        ∀ hcomm : (s : Set (FGBlockCoord 4 2)).Pairwise
          (Function.onFun Commute fun c ↦ physS c ^ 3),
        s.noncommProd (fun c ↦ physS c ^ 3) hcomm =
          diagQubitOp fun v ↦ ∏ c ∈ s, if v c = 0 then 1 else omega8 ^ 6 := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _; simp only [Finset.noncommProd_empty, Finset.prod_empty]
        rw [Module.End.one_eq_id, ← diagQubitOp_one]; rfl
      | insert a s ha ih =>
        intro hcomm
        have hcomm_s : (s : Set (FGBlockCoord 4 2)).Pairwise
            (Function.onFun Commute fun c ↦ physS c ^ 3) :=
          hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
        rw [Finset.noncommProd_insert_of_notMem s a _ hcomm ha, ih hcomm_s, hpow3,
          Module.End.mul_eq_comp, diagQubitOp_comp]
        congr 1; ext v
        simp [Finset.prod_insert ha]
    have hC_eq : q48CliffordCorrection =
        diagQubitOp fun v ↦ ∏ c ∈ Sneg, if v c = 0 then 1 else omega8 ^ 6 := by
      rw [q48CliffordCorrection_def (fun c₁ _ c₂ _ _ ↦ physS_pow_three_comm c₁ c₂)]
      exact hprod_eq Sneg _
    rw [hC_eq, diagQubitOp_comp_transversalT, transversalTPattern_def]
    congr 1; ext v
    have hprod_sneg : (∏ c ∈ Sneg, if v c = 0 then (1 : ℂ) else omega8 ^ 6) =
        ∏ c : FGBlockCoord 4 2,
          if q48SignVec c = -1 then (if v c = 0 then 1 else omega8 ^ 6) else 1 := by
      rw [← Finset.prod_filter]
    have hham : omega8 ^ (hammingNorm v : ℤ) =
        ∏ c : FGBlockCoord 4 2, if v c = 0 then (1 : ℂ) else omega8 := by
      rw [hammingNorm, zpow_natCast, ← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      by_cases hc : v c = 0 <;> simp [hc]
    have hprod_zpow : ∀ (s : Finset (FGBlockCoord 4 2)) (e : FGBlockCoord 4 2 → ℤ),
        (∏ c ∈ s, omega8 ^ e c) = omega8 ^ (∑ c ∈ s, e c) := by
      intro s e
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ omega8_ne_zero]
    have h7 : omega8 ^ 6 * omega8 = omega8 ^ (-1 : ℤ) := by
      apply mul_right_cancel₀ omega8_ne_zero
      calc (omega8 ^ 6 * omega8) * omega8 = omega8 ^ 8 := by ring
        _ = 1 := omega8_pow_eight
        _ = omega8 ^ (-1 : ℤ) * omega8 := by
          rw [_root_.zpow_neg_one omega8, inv_mul_cancel₀ omega8_ne_zero]
    rw [hprod_sneg, hham, ← Finset.prod_mul_distrib, signedWeight_def, ← hprod_zpow]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    by_cases hv : v c = 0
    · simp only [hv, ↓reduceIte, ite_self, mul_one, zpow_zero]
    · rcases isSignVec_iff.mp isSignVec_q48SignVec c with hc | hc
      · simp only [hv, hc, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide, one_mul, zpow_one]
      · simp only [hv, hc, ↓reduceIte, h7]
  rw [heq]
  exact realizesLogicalCCZ_q48

/-! ### 5. Example 3.7 (`\label{prop:exp-nonnative47}`): `[[47, 3, 3]]` Witness and `ZMod 4`
Obstruction -/

private def p47Bool (j : Fin 47) (l : Fin 6) : Bool :=
  (((j.val + 1 + (j.val + 1) / 3) / 2 ^ l.val) % 2) != 0

private def k47Mask (i : Fin 3) : ℕ :=
  match i with | 0 => 21059402708239 | 1 => 76432110093834 | 2 => 318566958782

private def k47Bool (i : Fin 3) (j : Fin 47) : Bool :=
  ((k47Mask i / 2 ^ j.val) % 2) != 0

/-- The 47 nonzero points of the affine-4-flat complement
`P = {v ∈ 𝔽₂⁶ \ {0} | ¬(v₀ = 1 ∧ v₁ = 1)}` used in the explicit `[[47, 3, 3]]` CH witness for
Example 3.7 (`\label{prop:exp-nonnative47}`). Note that `arXiv:2610.09341v2` cites
`[jacintoCompactFactories2026]` for the `[[47, 3, 3]]` code without printing its `9 × 47` generator
matrix in the source TeX. -/
def p47Pts (j : Fin 47) : Fin 6 → ZMod 2 :=
  fun l ↦ bitZ (p47Bool j l)

theorem p47Pts_def (j : Fin 47) :
    p47Pts j = fun l : Fin 6 ↦
      if (((j.val + 1 + (j.val + 1) / 3) / 2 ^ l.val) % 2) != 0 then 1 else 0 := by rfl

theorem p47Pts_apply (j : Fin 47) (l : Fin 6) :
    p47Pts j l =
      if (((j.val + 1 + (j.val + 1) / 3) / 2 ^ l.val) % 2) != 0 then 1 else 0 := by rfl

/-- The `6 × 47` stabilizer generator matrix `S_{47}` whose columns are `p47Pts`. -/
def s47Matrix : Matrix (Fin 6) (Fin 47) (ZMod 2) :=
  Matrix.of fun l j ↦ p47Pts j l

theorem s47Matrix_def : s47Matrix = Matrix.of fun l j ↦ p47Pts j l := by rfl

@[simp]
theorem s47Matrix_apply (l : Fin 6) (j : Fin 47) : s47Matrix l j = p47Pts j l := by rfl

/-- The `3 × 47` logical generator matrix `K_{47}` of the explicit `[[47, 3, 3]]` CH witness. -/
def k47Matrix : Matrix (Fin 3) (Fin 47) (ZMod 2) :=
  Matrix.of fun i j ↦ bitZ (k47Bool i j)

theorem k47Matrix_def :
    k47Matrix = Matrix.of fun (i : Fin 3) (j : Fin 47) ↦
      let m : ℕ := match i with
        | 0 => 21059402708239
        | 1 => 76432110093834
        | 2 => 318566958782
      if ((m / 2 ^ j.val) % 2) != 0 then (1 : ZMod 2) else 0 := by rfl

theorem k47Matrix_apply (i : Fin 3) (j : Fin 47) :
    k47Matrix i j =
      let m : ℕ := match i with
        | 0 => 21059402708239
        | 1 => 76432110093834
        | 2 => 318566958782
      if ((m / 2 ^ j.val) % 2) != 0 then (1 : ZMod 2) else 0 := by rfl

/-- Explicit `[[47, 3, 3]]` CSS code on `P = {v ∈ 𝔽₂⁶ \ {0} | ¬(v₀ = 1 ∧ v₁ = 1)}`
(`\label{prop:exp-nonnative47}`). -/
def q47CSSCode : NestedCSSCode (ZMod 2) (Fin 47) :=
  NestedCSSCode.ofStacked k47Matrix s47Matrix

theorem q47CSSCode_def : q47CSSCode = NestedCSSCode.ofStacked k47Matrix s47Matrix := by rfl

private lemma sum_fin_eq_foldl {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ j : Fin n, f j) = Fin.foldl n (fun acc j ↦ acc + f j) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.foldl_succ_last, ih]

private lemma hammingNorm_fin47 {v : Fin 47 → ZMod 2} {p : Fin 47 → Bool}
    (hv : ∀ j : Fin 47, v j = bitZ (p j)) :
    hammingNorm v = Fin.foldl 47 (fun acc j ↦ acc + if p j then 1 else 0) 0 := by
  rw [hammingNorm, Finset.card_filter, sum_fin_eq_foldl]
  congr 1; ext acc j
  simp only [hv j, bitZ_ne_zero_iff]

/-- The 47 columns of `s47Matrix` enumerate `{v ∈ 𝔽₂⁶ \ {0} | ¬(v₀ = 1 ∧ v₁ = 1)}`. -/
theorem range_p47Pts_eq :
    Set.range p47Pts = {v : Fin 6 → ZMod 2 | v ≠ 0 ∧ ¬(v 0 = 1 ∧ v 1 = 1)} := by
  ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h0
      have hall : ∀ j : Fin 47, ∃ l : Fin 6, p47Bool j l = true := by decide
      obtain ⟨l, hl⟩ := hall j
      have hc : p47Pts j l = 0 := congrFun h0 l
      have hp : p47Pts j l = bitZ (p47Bool j l) := rfl
      rw [hp, hl, bitZ_true] at hc
      exact one_ne_zero hc
    · have hflat : ∀ j : Fin 47, ¬(p47Bool j 0 = true ∧ p47Bool j 1 = true) := by decide
      rintro ⟨h0, h1⟩
      have hp0 : p47Pts j 0 = bitZ (p47Bool j 0) := rfl
      have hp1 : p47Pts j 1 = bitZ (p47Bool j 1) := rfl
      rw [hp0] at h0; rw [hp1] at h1
      exact hflat j ⟨by cases h : p47Bool j 0 <;> simp_all [bitZ],
        by cases h : p47Bool j 1 <;> simp_all [bitZ]⟩
  · rintro ⟨hv0, hflat⟩
    let idx : Fin 64 := ⟨∑ l : Fin 6, (v l).val * 2 ^ l.val, by
      have hle : ∀ l : Fin 6, (v l).val * 2 ^ l.val ≤ 2 ^ l.val := fun l ↦
        calc (v l).val * 2 ^ l.val ≤ 1 * 2 ^ l.val :=
              Nat.mul_le_mul_right _ (by have := ZMod.val_lt (v l); omega)
          _ = 2 ^ l.val := one_mul _
      have hsum : (∑ l : Fin 6, 2 ^ l.val) = 63 := by decide
      calc ∑ l : Fin 6, (v l).val * 2 ^ l.val ≤ ∑ l : Fin 6, 2 ^ l.val :=
            Finset.sum_le_sum fun l _ ↦ hle l
        _ = 63 := hsum
        _ < 64 := by decide⟩
    have hbit : ∀ l : Fin 6, ((idx.val / 2 ^ l.val) % 2 != 0) = decide (v l = 1) := by
      have hall : ∀ a0 a1 a2 a3 a4 a5 : ZMod 2, ∀ l : Fin 6,
          (((a0.val * 1 + a1.val * 2 + a2.val * 4 + a3.val * 8 + a4.val * 16 +
            a5.val * 32) / 2 ^ l.val) % 2 != 0) =
            decide (![a0, a1, a2, a3, a4, a5] l = 1) := by decide
      have hv_vec : ![v 0, v 1, v 2, v 3, v 4, v 5] = v := by ext r; fin_cases r <;> rfl
      intro l
      have hres := hall (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) l
      rw [hv_vec] at hres
      simpa [idx, Fin.sum_univ_six] using hres
    have hnz_idx : idx.val ≠ 0 := by
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hv0
      have hv1 : v l = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (v l) hl
      have hb := hbit l
      rw [hv1] at hb
      intro h0; simp [h0] at hb
    have hn3_idx : ¬(idx.val % 4 = 3) := by
      have hmod4 : ∀ a0 a1 a2 a3 a4 a5 : ZMod 2,
          (a0.val * 1 + a1.val * 2 + a2.val * 4 + a3.val * 8 + a4.val * 16 +
            a5.val * 32) % 4 = 3 ↔ a0 = 1 ∧ a1 = 1 := by decide
      intro h3
      have h3' : ((v 0).val * 1 + (v 1).val * 2 + (v 2).val * 4 + (v 3).val * 8 +
          (v 4).val * 16 + (v 5).val * 32) % 4 = 3 := by
        simpa [idx, Fin.sum_univ_six] using h3
      exact hflat ((hmod4 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)).mp h3')
    let jval := idx.val - idx.val / 4 - 1
    have hjlt : jval < 47 := by have := idx.isLt; omega
    have hj_eq : jval + 1 + (jval + 1) / 3 = idx.val := by omega
    let j : Fin 47 := ⟨jval, hjlt⟩
    refine ⟨j, funext fun l ↦ ?_⟩
    have hp : p47Pts j l = bitZ (p47Bool j l) := rfl
    rw [hp, p47Bool, show j.val + 1 + (j.val + 1) / 3 = idx.val from hj_eq, hbit l]
    have hb : ∀ x : ZMod 2, bitZ (decide (x = 1)) = x := by decide
    exact hb (v l)

/-- `s47Matrix.generatedBy` is projective. -/
theorem isProjective_s47Matrix : s47Matrix.generatedBy.IsProjective := by
  rw [isProjective_generatedBy_iff]
  refine ⟨fun j h0 ↦ ?_, fun j j' hjj' ↦ ?_⟩
  · have hj_mem : p47Pts j ∈ Set.range p47Pts := ⟨j, rfl⟩
    rw [range_p47Pts_eq] at hj_mem
    apply hj_mem.1
    ext l; exact congrFun h0 l
  · have hbool : ∀ l : Fin 6, p47Bool j l = p47Bool j' l := by
      intro l
      have hl := congrFun hjj' l
      have hj : s47Matrix.col j l = bitZ (p47Bool j l) := rfl
      have hj' : s47Matrix.col j' l = bitZ (p47Bool j' l) := rfl
      rw [hj, hj'] at hl
      cases h1 : p47Bool j l <;> cases h2 : p47Bool j' l <;> simp_all [bitZ]
    have hdec : ∀ n : Fin 64,
        (∑ l : Fin 6, (if (((n.val / 2 ^ l.val) % 2) != 0) then 1 else 0) * 2 ^ l.val) =
          n.val := by
      decide
    let n1 : Fin 64 := ⟨j.val + 1 + (j.val + 1) / 3, by omega⟩
    let n2 : Fin 64 := ⟨j'.val + 1 + (j'.val + 1) / 3, by omega⟩
    have hsum_eq : n1.val = n2.val := by
      rw [← hdec n1, ← hdec n2]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hbl := hbool l
      change (((n1.val / 2 ^ l.val) % 2) != 0) = (((n2.val / 2 ^ l.val) % 2) != 0) at hbl
      rw [hbl]
    dsimp only [n1, n2] at hsum_eq
    exact Fin.ext (by omega)

/-- The explicit `[[47, 3, 3]]` witness satisfies all nine Campbell--Howard conditions
(`\label{prop:exp-nonnative47}`). -/
theorem satisfiesCH_q47 : SatisfiesCH k47Matrix s47Matrix := by
  have hk_row (i : Fin 3) (j : Fin 47) : k47Matrix.row i j = bitZ (k47Bool i j) := rfl
  have hs_row (l : Fin 6) (j : Fin 47) : s47Matrix.row l j = bitZ (p47Bool j l) := rfl
  rw [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i
    have hv := hk_row i
    rw [hammingNorm_fin47 hv, Nat.even_iff]
    clear hv; revert i; decide
  · intro i i' hne
    have hv : ∀ j : Fin 47, (k47Matrix.row i * k47Matrix.row i') j =
        bitZ (k47Bool i j && k47Bool i' j) := fun j ↦ by
      rw [Pi.mul_apply, hk_row i j, hk_row i' j, bitZ_mul]
    rw [hammingNorm_fin47 hv, Nat.even_iff]
    clear hv; revert i i' hne; decide
  · have hv : ∀ j : Fin 47, (k47Matrix.row 0 * k47Matrix.row 1 * k47Matrix.row 2) j =
        bitZ (k47Bool 0 j && k47Bool 1 j && k47Bool 2 j) := fun j ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, hk_row 0 j, hk_row 1 j, hk_row 2 j, bitZ_mul, bitZ_mul]
    rw [hammingNorm_fin47 hv, Nat.odd_iff]
    decide
  · intro i l
    have hv : ∀ j : Fin 47, (k47Matrix.row i * s47Matrix.row l) j =
        bitZ (k47Bool i j && p47Bool j l) := fun j ↦ by
      rw [Pi.mul_apply, hk_row i j, hs_row l j, bitZ_mul]
    rw [hammingNorm_fin47 hv, Nat.even_iff]
    clear hv; revert i l; decide
  · intro i i' l hne
    have hv : ∀ j : Fin 47, (k47Matrix.row i * k47Matrix.row i' * s47Matrix.row l) j =
        bitZ (k47Bool i j && k47Bool i' j && p47Bool j l) := fun j ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, hk_row i j, hk_row i' j, hs_row l j, bitZ_mul, bitZ_mul]
    rw [hammingNorm_fin47 hv, Nat.even_iff]
    clear hv; revert i i' l hne; decide
  · intro i l l' hne
    have hv : ∀ j : Fin 47, (k47Matrix.row i * s47Matrix.row l * s47Matrix.row l') j =
        bitZ (k47Bool i j && p47Bool j l && p47Bool j l') := fun j ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, hk_row i j, hs_row l j, hs_row l' j, bitZ_mul, bitZ_mul]
    rw [hammingNorm_fin47 hv, Nat.even_iff]
    clear hv; revert i l l' hne; decide
  · intro l
    have hv := hs_row l
    rw [hammingNorm_fin47 hv, Nat.even_iff]
    clear hv; revert l; decide
  · intro l l' hne
    have hv : ∀ j : Fin 47, (s47Matrix.row l * s47Matrix.row l') j =
        bitZ (p47Bool j l && p47Bool j l') := fun j ↦ by
      rw [Pi.mul_apply, hs_row l j, hs_row l' j, bitZ_mul]
    rw [hammingNorm_fin47 hv, Nat.even_iff]
    clear hv; revert l l' hne; decide
  · intro l l' l'' h12 h13 h23
    have hv : ∀ j : Fin 47, (s47Matrix.row l * s47Matrix.row l' * s47Matrix.row l'') j =
        bitZ (p47Bool j l && p47Bool j l' && p47Bool j l'') := fun j ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, hs_row l j, hs_row l' j, hs_row l'' j, bitZ_mul, bitZ_mul]
    rw [hammingNorm_fin47 hv, Nat.even_iff]
    clear hv; revert l l' l'' h12 h13 h23; decide

/-- `s47Matrix` has stabilizer rank `s = 6`. -/
theorem finrank_s47Matrix : Module.finrank (ZMod 2) s47Matrix.generatedBy = 6 := by
  have hli : LinearIndependent (ZMod 2) s47Matrix.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha l
    let basisIdx : Fin 6 → Fin 47 := ![0, 1, 2, 5, 11, 23]
    have heval := congrFun ha (basisIdx l)
    have hunit : ∀ l r : Fin 6, p47Pts (basisIdx l) r = if r = l then 1 else 0 := by
      intro l r
      have hp : p47Pts (basisIdx l) r = bitZ (p47Bool (basisIdx l) r) := rfl
      have hbool : ∀ l r : Fin 6, p47Bool (basisIdx l) r = decide (r = l) := by decide
      rw [hp, hbool l r]
      split_ifs with h <;> simp [h, bitZ]
    simpa [Fintype.linearCombination_apply, Matrix.row_apply, s47Matrix_apply, hunit] using heval
  simpa using (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    s47Matrix.isGeneratorMatrix_generatedBy hli).symm

/-- The `9 × 47` stacked generator matrix `[K_{47}; S_{47}]` has rank `9` over `𝔽₂`. -/
theorem rank_fromRows_q47 : (Matrix.fromRows k47Matrix s47Matrix).rank = 9 := by
  rw [← Matrix.finrank_generatedBy, ← NestedCSSCode.ofStacked_c₁, ← q47CSSCode_def,
    ← q47CSSCode.xStabRank_add_logicalDim]
  have hx : q47CSSCode.xStabRank = 6 := by
    rw [NestedCSSCode.xStabRank_def, q47CSSCode_def, NestedCSSCode.ofStacked_c₂,
      finrank_s47Matrix]
  have hk : q47CSSCode.logicalDim = 3 := q47CSSCode_def ▸ satisfiesCH_q47.logicalDim_eq_three
  omega

/-- Exact `X`-distance `d_X = 16` of `q47CSSCode`. -/
theorem xDist_q47 : q47CSSCode.xDist = 16 := by
  have hmf : IsMultiplicityFree k47Matrix s47Matrix :=
    isMultiplicityFree_of_isProjective k47Matrix isProjective_s47Matrix
  have hge : 16 ≤ q47CSSCode.xDist := by
    rw [q47CSSCode_def]; exact sixteen_le_xDist_of_satisfiesCH satisfiesCH_q47 hmf
  have hw_c1 : k47Matrix.row 2 ∈ q47CSSCode.c₁ := by
    rw [q47CSSCode_def, NestedCSSCode.mem_ofStacked_c₁_iff]
    exact ⟨Pi.single 2 1, 0, by ext j; simp [Matrix.row_apply]⟩
  have hw_not_c2 : k47Matrix.row 2 ∉ q47CSSCode.c₂ := by
    rw [q47CSSCode_def, NestedCSSCode.ofStacked_c₂]
    intro hmem
    have h0 := satisfiesCH_q47.eq_zero_of_vecMul_mem_generatedBy
      (show Pi.single (2 : Fin 3) (1 : ZMod 2) ᵥ* k47Matrix ∈ s47Matrix.generatedBy by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hmem)
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 2)
  have hwt16 : hammingNorm (k47Matrix.row 2) = 16 := by
    have hk2 : ∀ j : Fin 47, k47Matrix.row 2 j = bitZ (k47Bool 2 j) := fun _ ↦ rfl
    rw [hammingNorm_fin47 hk2]
    decide
  have hle : q47CSSCode.xDist ≤ 16 :=
    hwt16 ▸ q47CSSCode.xDist_le_hammingNorm (NestedCSSCode.mem_xLogicals_iff.mpr ⟨hw_c1, hw_not_c2⟩)
  exact le_antisymm hle hge

/-- Exact `Z`-distance `d_Z = 3` of `q47CSSCode`. -/
theorem zDist_q47 : q47CSSCode.zDist = 3 := by
  have hk3 : q47CSSCode.logicalDim = 3 := q47CSSCode_def ▸ satisfiesCH_q47.logicalDim_eq_three
  have hlt : q47CSSCode.c₂ < q47CSSCode.c₁ :=
    q47CSSCode.c₂_lt_c₁_iff_pos_logicalDim.mpr (by omega)
  have hge : 3 ≤ q47CSSCode.zDist :=
    (isMultiplicityFree_iff_three_le_zDist (q47CSSCode_def ▸ hlt)).mp
      (isMultiplicityFree_of_isProjective k47Matrix isProjective_s47Matrix)
  let v : Fin 47 → ZMod 2 := Pi.single 0 1 + Pi.single 2 1 + Pi.single 3 1
  have hv_s : s47Matrix *ᵥ v = 0 := by
    ext l
    simp only [v, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.single_apply, mul_add, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply, s47Matrix_apply]
    change p47Pts 0 l + p47Pts 2 l + p47Pts 3 l = 0
    have hp0 : p47Pts 0 l = bitZ (p47Bool 0 l) := rfl
    have hp2 : p47Pts 2 l = bitZ (p47Bool 2 l) := rfl
    have hp3 : p47Pts 3 l = bitZ (p47Bool 3 l) := rfl
    rw [hp0, hp2, hp3]
    fin_cases l <;> decide
  have hv_k : k47Matrix *ᵥ v ≠ 0 := by
    intro h0
    have hr0 := congrFun h0 0
    simp only [v, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.single_apply, mul_add, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply] at hr0
    have hk0 : k47Matrix 0 0 = bitZ (k47Bool 0 0) := rfl
    have hk2 : k47Matrix 0 2 = bitZ (k47Bool 0 2) := rfl
    have hk3v : k47Matrix 0 3 = bitZ (k47Bool 0 3) := rfl
    rw [hk0, hk2, hk3v] at hr0
    revert hr0; decide
  have hv_zlog : v ∈ q47CSSCode.zLogicals := by
    rw [q47CSSCode_def, NestedCSSCode.mem_zLogicals_ofStacked_iff]
    exact ⟨hv_s, hv_k⟩
  have hv_wt : hammingNorm v ≤ 3 := by
    have hsub : (Finset.univ.filter fun j : Fin 47 ↦ v j ≠ 0) ⊆ {0, 2, 3} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      apply hj
      simp [v, hnot.1, hnot.2.1, hnot.2.2]
    exact le_trans (Finset.card_le_card hsub) (by decide)
  exact le_antisymm (le_trans (q47CSSCode.zDist_le_hammingNorm hv_zlog) hv_wt) hge

/-- Complete `[[47, 3, 3]]` parameter bundle for `q47CSSCode` (`\label{prop:exp-nonnative47}`). -/
theorem parameters_q47CSSCode :
    Fintype.card (Fin 47) = 47 ∧
      q47CSSCode.xStabRank = 6 ∧
      q47CSSCode.logicalDim = 3 ∧
      q47CSSCode.xDist = 16 ∧
      q47CSSCode.zDist = 3 ∧
      q47CSSCode.minDist = 3 := by
  have hx : q47CSSCode.xStabRank = 6 := by
    rw [NestedCSSCode.xStabRank_def, q47CSSCode_def, NestedCSSCode.ofStacked_c₂,
      finrank_s47Matrix]
  have hk : q47CSSCode.logicalDim = 3 := q47CSSCode_def ▸ satisfiesCH_q47.logicalDim_eq_three
  refine ⟨Fintype.card_fin 47, hx, hk, xDist_q47, zDist_q47, ?_⟩
  rw [NestedCSSCode.minDist_def, xDist_q47, zDist_q47]
  decide

private def q47CertTerms : Fin 15 → ℕ × ZMod 4 :=
  ![(4, 2), (8, 3), (9, 2), (14, 2), (16, 2), (17, 3), (18, 2), (20, 3),
    (32, 1), (34, 3), (36, 3), (64, 1), (256, 2), (257, 3), (362, 1)]

private def maskBitBool (m : ℕ) (r : ℕ) : Bool :=
  (m / 2 ^ r) % 2 != 0

private def q47MaskX (m : ℕ) : Fin 3 → ZMod 2 :=
  ![bitZ (maskBitBool m 0), bitZ (maskBitBool m 1), bitZ (maskBitBool m 2)]

private def q47MaskY (m : ℕ) : Fin 6 → ZMod 2 :=
  ![bitZ (maskBitBool m 3), bitZ (maskBitBool m 4), bitZ (maskBitBool m 5),
    bitZ (maskBitBool m 6), bitZ (maskBitBool m 7), bitZ (maskBitBool m 8)]

private def q47CodewordBool (m : ℕ) (j : Fin 47) : Bool :=
  xor (maskBitBool m 0 && k47Bool 0 j)
    (xor (maskBitBool m 1 && k47Bool 1 j)
      (xor (maskBitBool m 2 && k47Bool 2 j)
        (xor (maskBitBool m 3 && p47Bool j 0)
          (xor (maskBitBool m 4 && p47Bool j 1)
            (xor (maskBitBool m 5 && p47Bool j 2)
              (xor (maskBitBool m 6 && p47Bool j 3)
                (xor (maskBitBool m 7 && p47Bool j 4)
                  (maskBitBool m 8 && p47Bool j 5))))))))

private lemma q47Mask_vecMul (m : ℕ) (j : Fin 47) :
    (q47MaskX m ᵥ* k47Matrix + q47MaskY m ᵥ* s47Matrix) j = bitZ (q47CodewordBool m j) := by
  have hk (i : Fin 3) : k47Matrix i j = bitZ (k47Bool i j) := rfl
  have hs (l : Fin 6) : s47Matrix l j = bitZ (p47Bool j l) := rfl
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, q47MaskX, q47MaskY,
    hk, hs, bitZ_mul, bitZ_add, q47CodewordBool, Bool.xor_assoc]

private def q47MaskRhs (m : ℕ) : ZMod 4 :=
  let wt := Fin.foldl 47 (fun acc j ↦ acc + if q47CodewordBool m j then 1 else 0) 0
  ((wt / 2 : ℕ) : ZMod 4) -
    2 * (if maskBitBool m 0 && maskBitBool m 1 && maskBitBool m 2 then 1 else 0)

/-- **15-term `ZMod 4` obstruction certificate** (`\label{prop:exp-nonnative47}`):
the modulo-4 linear system of Corollary 3.6 for `q47CSSCode` has no solution even in `ZMod 4`. -/
theorem not_exists_zmod4_solution_q47 :
    ¬ ∃ γ : Fin 47 → ZMod 4, ∀ (x : Fin 3 → ZMod 2) (y : Fin 6 → ZMod 2),
      let c := x ᵥ* k47Matrix + y ᵥ* s47Matrix
      ∑ j : Fin 47, (if c j = 0 then (0 : ZMod 4) else γ j) =
        (((hammingNorm c / 2 : ℕ) : ZMod 4) - 2 * (cczCubicBit x : ZMod 4)) := by
  rintro ⟨γ, hγ⟩
  have hterm : ∀ t : Fin 15,
      (q47CertTerms t).2 *
        (∑ j : Fin 47, if q47CodewordBool (q47CertTerms t).1 j then γ j else 0) =
      (q47CertTerms t).2 * q47MaskRhs (q47CertTerms t).1 := by
    intro t
    set m := (q47CertTerms t).1
    have ht := hγ (q47MaskX m) (q47MaskY m)
    dsimp only at ht
    have hlhs : (∑ j : Fin 47,
        if (q47MaskX m ᵥ* k47Matrix + q47MaskY m ᵥ* s47Matrix) j = 0 then (0 : ZMod 4) else γ j) =
        ∑ j : Fin 47, if q47CodewordBool m j then γ j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [q47Mask_vecMul]
      cases q47CodewordBool m j <;> simp [bitZ]
    have hwt : hammingNorm (q47MaskX m ᵥ* k47Matrix + q47MaskY m ᵥ* s47Matrix) =
        Fin.foldl 47 (fun acc j ↦ acc + if q47CodewordBool m j then 1 else 0) 0 :=
      hammingNorm_fin47 (q47Mask_vecMul m)
    have hcubic : (cczCubicBit (q47MaskX m) : ZMod 4) =
        if maskBitBool m 0 && maskBitBool m 1 && maskBitBool m 2 then 1 else 0 := by
      rw [cczCubicBit_apply]
      cases h0 : maskBitBool m 0 <;> cases h1 : maskBitBool m 1 <;>
        cases h2 : maskBitBool m 2 <;> simp [q47MaskX, bitZ, h0, h1, h2]
    rw [hlhs, hwt, hcubic] at ht
    exact congrArg ((q47CertTerms t).2 * ·) ht
  have hsum_eq : (∑ t : Fin 15, (q47CertTerms t).2 *
        (∑ j : Fin 47, if q47CodewordBool (q47CertTerms t).1 j then γ j else 0)) =
      ∑ t : Fin 15, (q47CertTerms t).2 * q47MaskRhs (q47CertTerms t).1 :=
    Finset.sum_congr rfl fun t _ ↦ hterm t
  have hcol_zero : ∀ j : Fin 47,
      Fin.foldl 15 (fun acc t ↦ acc +
        if q47CodewordBool (q47CertTerms t).1 j then (q47CertTerms t).2 else 0) 0 = 0 := by
    decide
  have hlhs_zero : (∑ t : Fin 15, (q47CertTerms t).2 *
      (∑ j : Fin 47, if q47CodewordBool (q47CertTerms t).1 j then γ j else 0)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpull : (∑ t : Fin 15, (q47CertTerms t).2 *
        if q47CodewordBool (q47CertTerms t).1 j then γ j else 0) =
        (∑ t : Fin 15, if q47CodewordBool (q47CertTerms t).1 j then (q47CertTerms t).2 else 0) *
          γ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    rw [hpull, sum_fin_eq_foldl, hcol_zero j, zero_mul]
  have hrhs_vec : ∀ t : Fin 15, q47MaskRhs (q47CertTerms t).1 =
      (![0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 2] : Fin 15 → ZMod 4) t := by
    intro t
    fin_cases t <;> decide
  have hrhs_two : Fin.foldl 15 (fun acc t ↦ acc +
      (q47CertTerms t).2 * q47MaskRhs (q47CertTerms t).1) 0 = 2 := by
    simp_rw [hrhs_vec]
    decide
  rw [hlhs_zero, sum_fin_eq_foldl, hrhs_two] at hsum_eq
  exact (by decide : (0 : ZMod 4) ≠ 2) hsum_eq

/-- **Example 3.7** (`\label{prop:exp-nonnative47}`): `q47CSSCode` admits no `T/T^\dagger`
implementation of logical CCZ. -/
theorem not_admitsTTdagCCZ_q47 : ¬ AdmitsTTdagCCZ k47Matrix s47Matrix := by
  rw [admitsTTdagCCZ_iff_zmod4_system satisfiesCH_q47]
  rintro ⟨γ, hγ⟩
  exact not_exists_zmod4_solution_q47 ⟨fun j ↦ (bitLift (γ j) : ZMod 4), hγ⟩

/-- **Example 3.7** (`\label{prop:exp-nonnative47}`): no single-qubit (`CZ`-free) diagonal Clifford
correction `C` makes `C ∘ transversalT` realize logical CCZ on `q47CSSCode`. -/
theorem not_exists_singleQubitDiagCliffordOp_q47 :
    ¬ ∃ C : QubitSpace (Fin 47) →ₗ[ℂ] QubitSpace (Fin 47),
      IsSingleQubitDiagCliffordOp C ∧
        RealizesLogicalCCZ k47Matrix s47Matrix (C ∘ₗ transversalT) := by
  rintro ⟨C, hC, hreal⟩
  exact not_exists_zmod4_solution_q47
    (exists_zmod4_solution_of_isSingleQubitDiagCliffordOp_realizesLogicalCCZ hC hreal).2

/-- **Example 3.7** (Theorem 3.3 sufficiency): because `q47CSSCode` satisfies the nine CH
conditions, there exists an entangling (`CZ`-assisted) diagonal Clifford product `C` such that
`C ∘ transversalT` realizes logical CCZ. -/
theorem exists_isDiagCliffordProduct_q47 :
    ∃ C : QubitSpace (Fin 47) →ₗ[ℂ] QubitSpace (Fin 47),
      IsDiagCliffordProduct C ∧ RealizesLogicalCCZ k47Matrix s47Matrix (C ∘ₗ transversalT) :=
  exists_isDiagCliffordProduct_realizesLogicalCCZ_of_satisfiesCH satisfiesCH_q47

end Papers.arxiv_2610_09341
