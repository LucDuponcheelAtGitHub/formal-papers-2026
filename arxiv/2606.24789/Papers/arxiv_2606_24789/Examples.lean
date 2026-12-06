module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juul Sanders, Sebastiaan Brand, Arend-Jan
   Quist, Tim Coopmans, "Faster algorithm for achieving minimal-size quantum decision diagrams",
   arXiv:2606.24789, https://arxiv.org/abs/2606.24789. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24789.MaxReduced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Paper Examples and Joint Non-Vacuity Witnesses (`arXiv:2606.24789`)

This module verifies concrete worked examples in *Faster algorithm for achieving minimal-size
quantum decision diagrams* (`arXiv:2606.24789`) — `revbin(YZ)` (`main.tex:334, 340, 497`), the
Definition 1 ordering example `2 Z < -(1/2) X` (`main.tex:504`), Examples 1, 2, and 4
(`main.tex:531–536, 590–625, 676–693`), and Examples 3 and 5 (`main.tex:642–648, 725–734`) —
together with joint non-vacuity witnesses for `IsMaxReduced` and `max_reduced_canonical` on
nontrivial 2-qubit entangled states.

## Main results

* `Papers.arxiv_2606_24789.example_revbin_YZ`: `revbin(YZ) = (0, 1, 1, 1)`.
* `Papers.arxiv_2606_24789.example_vectorization_order`: `2 Z < -(1/2) X`.
* `Papers.arxiv_2606_24789.example_high_det_and_zassenhaus`: Examples 1, 2, and 4
  (`zassenhausMinimize` recovers minimal word `YI`, `ucanTerm I (IY) (-YY) 1 true false = i YI`,
  and zero-left rows of `zassenhausElim` generate `(0, +XX, +XX)` and `(0, -YY, +YY)`).
* `Papers.arxiv_2606_24789.example_stabilizer_finding` and
  `Papers.arxiv_2606_24789.example_stabilizer_finding_ref`: Examples 3 & 5
  (`findStabGensSingleChildRef` returns `[(2, ZZ)]` and `some (-YX)`, and
  `findStabGensSingleChild` inserts `-YX` into REF returning `[(0, -YX), (2, ZZ)]` generating
  `Stab(|00⟩ - i|11⟩)`).
* `Papers.arxiv_2606_24789.maxReduced_nonvacuity_entangled`: joint non-vacuity of
  `IsMaxReduced` and `max_reduced_canonical` on entangled 2-qubit states with `|β| < 1` and
  `|β| = 1`.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding

namespace Papers.arxiv_2606_24789

private lemma zmod2_cases_ex (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma fin1_fun_eq (x : Fin 1 → ZMod 2) : x = fun _ ↦ x 0 :=
  funext fun i ↦ by fin_cases i; rfl

private lemma cons_xVec_one {n : ℕ} (x z : ZMod 2) (P : PauliWord (n + 1)) :
    (PauliWord.cons x z P).xVec 1 = P.xVec 0 :=
  PauliWord.cons_xVec_succ x z P 0

private lemma cons_zVec_one {n : ℕ} (x z : ZMod 2) (P : PauliWord (n + 1)) :
    (PauliWord.cons x z P).zVec 1 = P.zVec 0 :=
  PauliWord.cons_zVec_succ x z P 0

private lemma cons_xVec_mk1 (x z : ZMod 2) (P : PauliWord 1) :
    (PauliWord.cons x z P).xVec ⟨1, by omega⟩ = P.xVec 0 :=
  PauliWord.cons_xVec_succ x z P 0

private lemma cons_zVec_mk1 (x z : ZMod 2) (P : PauliWord 1) :
    (PauliWord.cons x z P).zVec ⟨1, by omega⟩ = P.zVec 0 :=
  PauliWord.cons_zVec_succ x z P 0

private lemma pZ_mem_stateStabilizer_ketZeroOne :
    PauliWord.pZ.toPauliOp ∈ stateStabilizer ketZeroOne := by
  rw [mem_stateStabilizer_iff]
  ext x
  rw [fin1_fun_eq x, PauliOp.toLin_def]
  change (Matrix.mulVec PauliWord.pZ.toPauliOp.toMatrix ketZeroOne.ofLp) (fun _ ↦ x 0) = _
  have hpZx : PauliWord.pZ.xVec = 0 := by ext i; fin_cases i; simp
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ : Fin 1 ↦ x 0)]
  · rcases zmod2_cases_ex (x 0) with h | h <;> rw [h]
    · simp [PauliOp.toMatrix_apply, hpZx]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [PauliOp.toMatrix_apply, hpZx, h10]
  · intro v _ hv
    have hne : (fun _ : Fin 1 ↦ x 0) ≠ v := hv.symm
    simp [PauliOp.toMatrix_apply, hpZx, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Paper example (`main.tex` lines 334, 340, 497)**: `revbin(YZ) = (0, 1, 1, 1)` (with qubit `0`
being the top qubit `Y` and qubit `1` being `Z`). -/
theorem example_revbin_YZ :
    let YZ : PauliWord 2 := PauliWord.cons 1 1 PauliWord.pZ
    YZ.revbin 0 = false ∧ YZ.revbin 1 = true ∧ YZ.revbin 2 = true ∧ YZ.revbin 3 = true := by
  dsimp only
  have h0 : (⟨2 - 1 - 0, by omega⟩ : Fin 2) = 1 := rfl
  have h2 : (⟨2 * 2 - 1 - 2, by omega⟩ : Fin 2) = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PauliWord.revbin_apply, PauliWord.revbinZMod_apply]
    simp [h0, cons_xVec_one]
  · rw [PauliWord.revbin_apply, PauliWord.revbinZMod_apply]
    simp
  · rw [PauliWord.revbin_apply, PauliWord.revbinZMod_apply]
    simp [h2, cons_zVec_one]
  · rw [PauliWord.revbin_apply, PauliWord.revbinZMod_apply]
    simp

/-- **Paper example (`main.tex` line 504)**: under Definition 1 (`def:vectorization`),
`2 Z < -(1/2) X` because `revbin(Z) = (0, 1) < (1, 0) = revbin(X)`. -/
theorem example_vectorization_order :
    (⟨(2 : ℂ), PauliWord.pZ⟩ : PauliLim 1) < (⟨(-(1 / 2 : ℂ)), PauliWord.pX⟩ : PauliLim 1) := by
  apply PauliLim.lt_of_revbin_lt
  refine ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, ?_⟩
  change PauliWord.pZ.revbin 0 < PauliWord.pX.revbin 0
  rw [PauliWord.revbin_apply, PauliWord.revbin_apply, PauliWord.revbinZMod_apply,
    PauliWord.revbinZMod_apply]
  simp only [Fin.val_zero, zero_lt_one, ↓reduceDIte, PauliWord.pZ_xVec, PauliWord.pX_xVec,
    zmod2ToBool_zero, zmod2ToBool_one]
  decide

/-- **Worked Examples 1, 2, and 4 (`main.tex` lines 531–536, 590–625, 676–693)**:
For the two 2-qubit Bell-state stabilizer generating lists $S_0 = [XX, ZZ]$ and
$S_1 = [XX, YY]$ and high edge word $B = IY$:
1. `zassenhausMinimize S₀ S₁ (IY)` produces `(g_min, h_min)` achieving minimal Pauli word
   `YI` (`revbin = 0101`),
2. `(g_min, h_min, s, x) = (-YY, II, true, false)` yields `ucanTerm I (IY) (-YY) 1 true false`
   `= i YI`, matching Example 1, and
3. the zero-left rows of `zassenhausElim (initZassenhaus S₀ S₁)` generate both `(0, +XX, +XX)`
   (`γ_{+XX} = +1`) and `(0, -YY, +YY)` (`γ_{-YY} = -1`), matching Example 4. -/
theorem example_high_det_and_zassenhaus :
    let wXX : PauliWord 2 := PauliWord.cons 1 0 PauliWord.pX
    let wZZ : PauliWord 2 := PauliWord.cons 0 1 PauliWord.pZ
    let wYY : PauliWord 2 := PauliWord.cons 1 1 PauliWord.pY
    let wIY : PauliWord 2 := PauliWord.cons 0 0 PauliWord.pY
    let wYI : PauliWord 2 := PauliWord.cons 1 1 PauliWord.pI
    let S₀ : List (PauliOp (Fin 2)) := [wXX.toPauliOp, wZZ.toPauliOp]
    let S₁ : List (PauliOp (Fin 2)) := [wXX.toPauliOp, wYY.toPauliOp]
    let res := zassenhausMinimize S₀ S₁ wIY
    let zeros := (zassenhausElim (initZassenhaus S₀ S₁)).2
    PauliWord.ofPauliOp (res.mid * wIY.toPauliOp * res.right) = wYI ∧
    ucanTerm Complex.I wIY (PauliOp.negOne * wYY.toPauliOp) 1 true false =
      ⟨Complex.I, wYI⟩ ∧
    InRowSpan zeros ⟨0, wXX.toPauliOp, wXX.toPauliOp⟩ ∧
    InRowSpan zeros ⟨0, PauliOp.negOne * wYY.toPauliOp, wYY.toPauliOp⟩ := by
  dsimp only
  set wXX : PauliWord 2 := PauliWord.cons 1 0 PauliWord.pX
  set wZZ : PauliWord 2 := PauliWord.cons 0 1 PauliWord.pZ
  set wYY : PauliWord 2 := PauliWord.cons 1 1 PauliWord.pY
  set wIY : PauliWord 2 := PauliWord.cons 0 0 PauliWord.pY
  set wYI : PauliWord 2 := PauliWord.cons 1 1 PauliWord.pI
  set S₀ : List (PauliOp (Fin 2)) := [wXX.toPauliOp, wZZ.toPauliOp]
  set S₁ : List (PauliOp (Fin 2)) := [wXX.toPauliOp, wYY.toPauliOp]
  have h1_and_4 : PauliWord.ofPauliOp
      ((zassenhausMinimize S₀ S₁ wIY).mid * wIY.toPauliOp *
        (zassenhausMinimize S₀ S₁ wIY).right) = wYI ∧
      InRowSpan (zassenhausElim (initZassenhaus S₀ S₁)).2 ⟨0, wXX.toPauliOp, wXX.toPauliOp⟩ ∧
      InRowSpan (zassenhausElim (initZassenhaus S₀ S₁)).2
        ⟨0, PauliOp.negOne * wYY.toPauliOp, wYY.toPauliOp⟩ := by
    let ψ₀ : QubitHilbert (Fin 2) :=
      shannonVec ketZeroOne (PauliWord.pX.toPauliOp.toLin ketZeroOne)
    let ψ₁ : QubitHilbert (Fin 2) := (consPauliOp 0 0 PauliWord.pX.toPauliOp).toLin ψ₀
    have hψ₀ : ψ₀ ≠ 0 := (shannonVec_ne_zero_iff _ _).mpr (Or.inl ketZeroOne_ne_zero)
    have hψ₁ : ψ₁ ≠ 0 := by
      have hL : (PauliLim.ofPauliOp (consPauliOp 0 0 PauliWord.pX.toPauliOp)).toLin ψ₀ ≠ 0 :=
        PauliLim.toLin_ne_zero_of_ne_zero (PauliLim.scalar_ofPauliOp_ne_zero _) hψ₀
      simpa [ψ₁] using hL
    have hXX0 : wXX.toPauliOp ∈ stateStabilizer ψ₀ := by
      rw [mem_stateStabilizer_iff]
      dsimp only [ψ₀, wXX]
      rw [← consPauliOp_word, consPauliOp_X_toLin_shannon]
      congr 1
      rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, PauliWord.toPauliOp_mul_self,
        PauliOp.toLin_one, LinearMap.id_apply]
    have hZZ0 : wZZ.toPauliOp ∈ stateStabilizer ψ₀ := by
      rw [mem_stateStabilizer_iff]
      dsimp only [ψ₀, wZZ]
      rw [← consPauliOp_word, consPauliOp_Z_toLin_shannon,
        mem_stateStabilizer_iff.mp pZ_mem_stateStabilizer_ketZeroOne]
      congr 1
      have hcs : commSign PauliWord.pZ.toPauliOp PauliWord.pX.toPauliOp = -1 := by
        rw [commSign_eq_ite]
        have hsym : PauliOp.symplecticInner PauliWord.pZ.toPauliOp.symplecticVec
            PauliWord.pX.toPauliOp.symplecticVec = 1 := by
          rw [PauliOp.symplecticInner_def]
          simp
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [hsym, h10]
      have hzx : PauliWord.pZ.toPauliOp.toLin (PauliWord.pX.toPauliOp.toLin ketZeroOne) =
          -(PauliWord.pX.toPauliOp.toLin ketZeroOne) := by
        rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, toLin_mul_commSign, hcs,
          LinearMap.smul_apply, neg_one_smul, PauliOp.toLin_mul, LinearMap.comp_apply,
          mem_stateStabilizer_iff.mp pZ_mem_stateStabilizer_ketZeroOne]
      rw [hzx, neg_neg]
    have hXX1 : wXX.toPauliOp ∈ stateStabilizer ψ₁ := by
      rw [mem_stateStabilizer_iff]
      dsimp only [ψ₁]
      rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul]
      have hcomm : wXX.toPauliOp * consPauliOp 0 0 PauliWord.pX.toPauliOp =
          consPauliOp 0 0 PauliWord.pX.toPauliOp * wXX.toPauliOp := by
        change Commute wXX.toPauliOp (consPauliOp 0 0 PauliWord.pX.toPauliOp)
        rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
        simp [wXX, Fin.sum_univ_two, cons_xVec_one, cons_zVec_one]
      rw [hcomm, PauliOp.toLin_mul, LinearMap.comp_apply, mem_stateStabilizer_iff.mp hXX0]
    have hYY1 : wYY.toPauliOp ∈ stateStabilizer ψ₁ := by
      rw [mem_stateStabilizer_iff]
      dsimp only [ψ₁]
      rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul]
      have hprod : wYY.toPauliOp * consPauliOp 0 0 PauliWord.pX.toPauliOp =
          consPauliOp 0 0 PauliWord.pX.toPauliOp * (wXX.toPauliOp * wZZ.toPauliOp) := by
        ext q
        · simp only [PauliOp.phase_mul, PauliWord.toPauliOp_phase, consPauliOp_phase,
            PauliOp.xVec_mul, PauliWord.toPauliOp_xVec, PauliWord.toPauliOp_zVec,
            consPauliOp_xVec, consPauliOp_zVec, Pi.add_apply, wYY, wXX, wZZ,
            Fin.sum_univ_two, Fin.sum_univ_one, Fin.cons_zero, Fin.cons_one,
            PauliWord.cons_xVec_zero, cons_xVec_one, PauliWord.cons_zVec_zero, cons_zVec_one,
            PauliWord.pX_xVec, PauliWord.pX_zVec, PauliWord.pY_xVec, PauliWord.pY_zVec,
            PauliWord.pZ_xVec, PauliWord.pZ_zVec]
          decide
        · fin_cases q
          · simp [wYY, wXX, wZZ]
          · simp [wYY, wXX, wZZ, cons_xVec_one]
        · fin_cases q
          · simp [wYY, wXX, wZZ]
          · simp [wYY, wXX, wZZ, cons_zVec_one]
      rw [hprod, PauliOp.toLin_mul, LinearMap.comp_apply, PauliOp.toLin_mul, LinearMap.comp_apply,
        mem_stateStabilizer_iff.mp hZZ0, mem_stateStabilizer_iff.mp hXX0]
    have hS0_le : Subgroup.closure {g | g ∈ S₀} ≤ (stateStabilizerCode ψ₀ hψ₀).stabilizer := by
      rw [stateStabilizerCode_stabilizer, Subgroup.closure_le]
      intro x hx
      simp only [S₀, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hXX0
      · exact hZZ0
    have hS1_le : Subgroup.closure {g | g ∈ S₁} ≤ (stateStabilizerCode ψ₁ hψ₁).stabilizer := by
      rw [stateStabilizerCode_stabilizer, Subgroup.closure_le]
      intro x hx
      simp only [S₁, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hXX1
      · exact hYY1
    let hG0 : StabilizerCode (Fin 2) :=
      { stabilizer := Subgroup.closure {g | g ∈ S₀}
        comm_stabilizer := fun g₁ g₂ ha hb ↦
          (stateStabilizerCode ψ₀ hψ₀).comm_stabilizer (hS0_le ha) (hS0_le hb)
        negOne_notMem := fun hneg ↦
          (stateStabilizerCode ψ₀ hψ₀).negOne_notMem (hS0_le hneg) }
    let hG1 : StabilizerCode (Fin 2) :=
      { stabilizer := Subgroup.closure {g | g ∈ S₁}
        comm_stabilizer := fun g₁ g₂ ha hb ↦
          (stateStabilizerCode ψ₁ hψ₁).comm_stabilizer (hS1_le ha) (hS1_le hb)
        negOne_notMem := fun hneg ↦
          (stateStabilizerCode ψ₁ hψ₁).negOne_notMem (hS1_le hneg) }
    obtain ⟨hm, hr, hmin⟩ :=
      zassenhausMinimize_correct (G₀ := hG0) (G₁ := hG1) (S₀ := S₀) (S₁ := S₁) wIY rfl rfl
    set res := zassenhausMinimize S₀ S₁ wIY
    have hle_YI : toLex (PauliWord.ofPauliOp (res.mid * wIY.toPauliOp * res.right)).revbin ≤
        toLex wYI.revbin := by
      have hg_mem : wXX.toPauliOp * wZZ.toPauliOp ∈ hG0.stabilizer :=
        hG0.stabilizer.mul_mem
          (Subgroup.subset_closure (by simp [S₀]))
          (Subgroup.subset_closure (by simp [S₀]))
      have hle := hmin (wXX.toPauliOp * wZZ.toPauliOp) hg_mem 1 hG1.stabilizer.one_mem
      have hw :
          PauliWord.ofPauliOp ((wXX.toPauliOp * wZZ.toPauliOp) * wIY.toPauliOp * 1) = wYI := by
        ext q <;> fin_cases q
        · simp [wXX, wZZ, wIY, wYI]
        · simp only [PauliWord.xVec_ofPauliOp, PauliOp.xVec_mul, PauliWord.toPauliOp_xVec,
            PauliOp.xVec_one, Pi.add_apply, Pi.zero_apply, wXX, wZZ, wIY, wYI,
            cons_xVec_mk1, PauliWord.pX_xVec, PauliWord.pZ_xVec, PauliWord.pY_xVec,
            PauliWord.pI_xVec]
          decide
        · simp [wXX, wZZ, wIY, wYI]
        · simp only [PauliWord.zVec_ofPauliOp, PauliOp.zVec_mul, PauliWord.toPauliOp_zVec,
            PauliOp.zVec_one, Pi.add_apply, Pi.zero_apply, wXX, wZZ, wIY, wYI,
            cons_zVec_mk1, PauliWord.pX_zVec, PauliWord.pZ_zVec, PauliWord.pY_zVec,
            PauliWord.pI_zVec]
          decide
      rwa [hw] at hle
    have hge_YI : toLex wYI.revbin ≤
        toLex (PauliWord.ofPauliOp (res.mid * wIY.toPauliOp * res.right)).revbin := by
      have hsym_G0 : ∀ g ∈ hG0.stabilizer, g.xVec 0 = g.xVec 1 ∧ g.zVec 0 = g.zVec 1 := by
        intro g hg
        refine Subgroup.closure_induction (p := fun x _ ↦ x.xVec 0 = x.xVec 1 ∧ x.zVec 0 = x.zVec 1)
          ?_ ?_ ?_ ?_ hg
        · intro x hx
          simp only [S₀, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · constructor <;> simp [wXX, cons_xVec_one, cons_zVec_one]
          · constructor <;> simp [wZZ, cons_xVec_one, cons_zVec_one]
        · simp
        · intro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
          exact ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
        · intro x _ ⟨hx1, hx2⟩; exact ⟨by simpa using hx1, by simpa using hx2⟩
      have hsym_G1 : ∀ h ∈ hG1.stabilizer, h.xVec 0 = h.xVec 1 ∧ h.zVec 0 = h.zVec 1 := by
        intro h hh
        refine Subgroup.closure_induction (p := fun x _ ↦ x.xVec 0 = x.xVec 1 ∧ x.zVec 0 = x.zVec 1)
          ?_ ?_ ?_ ?_ hh
        · intro x hx
          simp only [S₁, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · constructor <;> simp [wXX, cons_xVec_one, cons_zVec_one]
          · constructor <;> simp [wYY, cons_xVec_one, cons_zVec_one]
        · simp
        · intro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
          exact ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
        · intro x _ ⟨hx1, hx2⟩; exact ⟨by simpa using hx1, by simpa using hx2⟩
      obtain ⟨hmx, hmz⟩ := hsym_G0 res.mid hm
      obtain ⟨hrx, hrz⟩ := hsym_G1 res.right hr
      set W := PauliWord.ofPauliOp (res.mid * wIY.toPauliOp * res.right)
      have hWx : W.xVec 1 = W.xVec 0 + 1 := by
        simp only [W, PauliWord.xVec_ofPauliOp, PauliOp.xVec_mul, PauliWord.toPauliOp_xVec,
          Pi.add_apply, hmx, hrx, wIY, PauliWord.cons_xVec_zero, cons_xVec_one, PauliWord.pY_xVec]
        ring
      have hWz : W.zVec 1 = W.zVec 0 + 1 := by
        simp only [W, PauliWord.zVec_ofPauliOp, PauliOp.zVec_mul, PauliWord.toPauliOp_zVec,
          Pi.add_apply, hmz, hrz, wIY, PauliWord.cons_zVec_zero, cons_zVec_one, PauliWord.pY_zVec]
        ring
      have hi0 : (⟨2 - 1 - 0, by omega⟩ : Fin 2) = 1 := rfl
      have hi2 : (⟨2 * 2 - 1 - (2 : Fin 4).val, by omega⟩ : Fin 2) = 1 := rfl
      rcases zmod2_cases_ex (W.xVec 0) with hx0 | hx0 <;>
        rcases zmod2_cases_ex (W.zVec 0) with hz0 | hz0
      · apply le_of_lt
        refine ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, ?_⟩
        change wYI.revbin 0 < W.revbin 0
        rw [PauliWord.revbin_apply, PauliWord.revbin_apply, PauliWord.revbinZMod_apply,
          PauliWord.revbinZMod_apply]
        have h1' : W.xVec 1 = 1 := by rw [hWx, hx0, zero_add]
        simp only [Fin.val_zero, Nat.zero_lt_two, ↓reduceDIte, hi0, h1', wYI, cons_xVec_one,
          PauliWord.pI_xVec, zmod2ToBool_zero, zmod2ToBool_one]
        decide
      · apply le_of_lt
        refine ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, ?_⟩
        change wYI.revbin 0 < W.revbin 0
        rw [PauliWord.revbin_apply, PauliWord.revbin_apply, PauliWord.revbinZMod_apply,
          PauliWord.revbinZMod_apply]
        have h1' : W.xVec 1 = 1 := by rw [hWx, hx0, zero_add]
        simp only [Fin.val_zero, Nat.zero_lt_two, ↓reduceDIte, hi0, h1', wYI, cons_xVec_one,
          PauliWord.pI_xVec, zmod2ToBool_zero, zmod2ToBool_one]
        decide
      · apply le_of_lt
        refine ⟨2, fun j hj ↦ ?_, ?_⟩
        · change wYI.revbin j = W.revbin j
          rw [PauliWord.revbin_apply, PauliWord.revbin_apply, PauliWord.revbinZMod_apply,
            PauliWord.revbinZMod_apply]
          have h1' : W.xVec 1 = 0 := by rw [hWx, hx0]; decide
          fin_cases j
          · simp [hi0, h1', wYI, cons_xVec_one]
          · simp [hx0, wYI]
          · exact (lt_irrefl _ hj).elim
          · exfalso; exact absurd hj (by decide)
        · change wYI.revbin 2 < W.revbin 2
          rw [PauliWord.revbin_apply, PauliWord.revbin_apply, PauliWord.revbinZMod_apply,
            PauliWord.revbinZMod_apply]
          have h1' : W.zVec 1 = 1 := by rw [hWz, hz0, zero_add]
          simp only [show ¬ ((2 : Fin 4).val < 2) by decide, ↓reduceDIte, hi2, h1', wYI,
            cons_zVec_one, PauliWord.pI_zVec, zmod2ToBool_zero, zmod2ToBool_one]
          decide
      · have hWeq : W = wYI := by
          ext q <;> fin_cases q
          · simp [hx0, wYI]
          · have h1' : W.xVec 1 = 0 := by rw [hWx, hx0]; decide
            simp [h1', wYI, cons_xVec_one]
          · simp [hz0, wYI]
          · have h1' : W.zVec 1 = 0 := by rw [hWz, hz0]; decide
            simp [h1', wYI, cons_zVec_one]
        rw [hWeq]
    refine ⟨PauliWord.revbin_injective 2 (congrArg ofLex (le_antisymm hle_YI hge_YI)), ?_, ?_⟩
    · exact zassenhausElim_zeros_generate_inter (G₀ := hG0) (G₁ := hG1) rfl rfl
        (Subgroup.subset_closure (by simp [S₀]))
        (Subgroup.subset_closure (by simp [S₁])) rfl
    · have hnegYY : PauliOp.negOne * wYY.toPauliOp = wXX.toPauliOp * wZZ.toPauliOp := by
        ext q
        · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliWord.toPauliOp_phase,
            PauliOp.zVec_negOne, PauliWord.toPauliOp_xVec, PauliWord.toPauliOp_zVec,
            Pi.zero_apply, wYY, wXX, wZZ, Fin.sum_univ_two, PauliWord.cons_xVec_zero,
            cons_xVec_one, PauliWord.cons_zVec_zero, cons_zVec_one, PauliWord.pY_xVec,
            PauliWord.pY_zVec, PauliWord.pX_xVec, PauliWord.pX_zVec, PauliWord.pZ_xVec,
            PauliWord.pZ_zVec]
          decide
        · fin_cases q
          · simp [wYY, wXX, wZZ]
          · simp [wYY, wXX, wZZ, cons_xVec_one]
        · fin_cases q
          · simp [wYY, wXX, wZZ]
          · simp [wYY, wXX, wZZ, cons_zVec_one]
      have hnegYY_mem : PauliOp.negOne * wYY.toPauliOp ∈ hG0.stabilizer := by
        rw [hnegYY]
        exact hG0.stabilizer.mul_mem
          (Subgroup.subset_closure (by simp [S₀]))
          (Subgroup.subset_closure (by simp [S₀]))
      exact zassenhausElim_zeros_generate_inter (G₀ := hG0) (G₁ := hG1) rfl rfl
        hnegYY_mem (Subgroup.subset_closure (by simp [S₁])) (by simp)
  refine ⟨h1_and_4.1, ?_, h1_and_4.2.1, h1_and_4.2.2⟩
  have hprod : PauliOp.negOne * wYY.toPauliOp * wIY.toPauliOp * 1 =
      PauliOp.negOne * wYI.toPauliOp := by
    ext q
    · simp only [mul_one, PauliOp.phase_mul, PauliOp.phase_negOne, PauliWord.toPauliOp_phase,
        PauliOp.zVec_negOne, PauliWord.toPauliOp_xVec, PauliWord.toPauliOp_zVec,
        PauliOp.zVec_mul, Pi.zero_apply, Pi.add_apply,
        wYY, wIY, wYI, Fin.sum_univ_two, PauliWord.cons_xVec_zero, cons_xVec_one,
        PauliWord.cons_zVec_zero, cons_zVec_one, PauliWord.pY_xVec, PauliWord.pY_zVec,
        PauliWord.pI_xVec, PauliWord.pI_zVec]
      decide
    · fin_cases q
      · simp [wYY, wIY, wYI]
      · simp only [mul_one, PauliOp.xVec_mul, PauliOp.xVec_negOne, PauliWord.toPauliOp_xVec,
          Pi.zero_apply, Pi.add_apply, wYY, wIY, wYI, cons_xVec_mk1,
          PauliWord.pY_xVec, PauliWord.pI_xVec]
        decide
    · fin_cases q
      · simp [wYY, wIY, wYI]
      · simp only [mul_one, PauliOp.zVec_mul, PauliOp.zVec_negOne, PauliWord.toPauliOp_zVec,
          Pi.zero_apply, Pi.add_apply, wYY, wIY, wYI, cons_zVec_mk1,
          PauliWord.pY_zVec, PauliWord.pI_zVec]
        decide
  have hof : PauliLim.ofPauliOp (PauliOp.negOne * wYI.toPauliOp) =
      ⟨-1, wYI⟩ := by
    apply PauliLim.eq_of_toMatrix_eq (PauliLim.scalar_ofPauliOp_ne_zero _) (by norm_num)
    rw [PauliLim.toMatrix_ofPauliOp, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne, neg_one_mul,
      PauliLim.toMatrix_eq_smul, neg_one_smul]
  rw [ucanTerm_eq, hprod, hof]
  apply PauliLim.ext <;> simp

/-- **Worked Examples 3 & 5 (`main.tex` lines 642–648 & 725–734)**:
For the 2-qubit single-child node `v = node 1 v₀ (-i X) v₀` with `|v₀⟩ = |0⟩` and REF generating
list `S₀ = [(1, Z)]`, `findStabGensSingleChildRef` returns `zRefGens = [(2, ZZ)]` (leading column
`2` in `revbin(ZZ) = 0011`) and `optXGen = some (-YX)`, which generate the exact stabilizer group
of `|v⟩ = |00⟩ - i |11⟩`. -/
theorem example_stabilizer_finding :
    let S₀ : List (Fin 2 × PauliOp (Fin 1)) := [(⟨1, by omega⟩, PauliWord.pZ.toPauliOp)]
    let res := findStabGensSingleChildRef S₀ (-Complex.I) PauliWord.pX
    res.1 = [(⟨2, by omega⟩, consPauliOp 0 1 PauliWord.pZ.toPauliOp)] ∧
    res.2 = some (consPauliOp 1 1 (PauliOp.negOne * PauliWord.pX.toPauliOp)) ∧
    Subgroup.closure ({consPauliOp 0 1 PauliWord.pZ.toPauliOp,
        consPauliOp 1 1 (PauliOp.negOne * PauliWord.pX.toPauliOp)}) =
      stateStabilizer (shannonVec ketZeroOne ((⟨-Complex.I, PauliWord.pX⟩ : PauliLim 1).toLin
        ketZeroOne)) := by
  dsimp only
  set S₀ : List (Fin 2 × PauliOp (Fin 1)) := [(⟨1, by omega⟩, PauliWord.pZ.toPauliOp)]
  have hnegI_ne0 : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hcb_ZX : commBit PauliWord.pZ.toPauliOp PauliWord.pX.toPauliOp = true := by
    rw [commBit_eq_decide]
    have h1 : PauliOp.symplecticInner PauliWord.pZ.toPauliOp.symplecticVec
        PauliWord.pX.toPauliOp.symplecticVec = 1 := by
      rw [PauliOp.symplecticInner_def]
      simp
    rw [h1]; decide
  have hres1 : (findStabGensSingleChildRef S₀ (-Complex.I) PauliWord.pX).1 =
      [(⟨2, by omega⟩, consPauliOp 0 1 PauliWord.pZ.toPauliOp)] := by
    rw [findStabGensSingleChildRef_eq]
    simp only [hnegI_ne0, ↓reduceIte, S₀, List.map_cons, List.map_nil]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [shiftRevbinCol_eq]; apply Fin.ext; simp
    · rw [zCaseLift_eq, hcb_ZX]; simp
  have hres2 : (findStabGensSingleChildRef S₀ (-Complex.I) PauliWord.pX).2 =
      some (consPauliOp 1 1 (PauliOp.negOne * PauliWord.pX.toPauliOp)) := by
    rw [findStabGensSingleChildRef_eq]
    simp only [hnegI_ne0, ↓reduceIte]
    rw [xCaseGenOption_eq]
    have h1 : (-Complex.I : ℂ) ≠ 1 := fun hc ↦ by have := congrArg Complex.im hc; simp at this
    have h2 : (-Complex.I : ℂ) ≠ -1 := fun hc ↦ by have := congrArg Complex.im hc; simp at this
    have h3 : (-Complex.I : ℂ) ≠ Complex.I := fun hc ↦ by
      have := congrArg Complex.im hc; norm_num at this
    simp only [h1, h2, h3, ↓reduceIte]
  refine ⟨hres1, hres2, ?_⟩
  have hgen0 : Subgroup.closure {g | ∃ p ∈ S₀, p.2 = g} = stateStabilizer ketZeroOne := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g ⟨p, hp, rfl⟩
      simp only [S₀, List.mem_singleton] at hp; subst hp
      exact pZ_mem_stateStabilizer_ketZeroOne
    · intro P hP
      have hfix := mem_stateStabilizer_iff.mp hP
      have hx0 : P.xVec 0 = 0 := by
        by_contra hne
        have hx1 : P.xVec 0 = 1 := by
          rcases zmod2_cases_ex (P.xVec 0) with h | h
          · exact (hne h).elim
          · exact h
        have hval := congrArg (fun v : QubitHilbert (Fin 1) ↦ v 0) hfix
        rw [PauliOp.toLin_def] at hval
        change (Matrix.mulVec P.toMatrix ketZeroOne.ofLp) 0 = ketZeroOne 0 at hval
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ : Fin 1 ↦ 1)] at hval
        · have h10 : (1 : ZMod 2) ≠ 0 := by decide
          have hk1 : ketZeroOne.ofLp (fun _ ↦ 1) = 0 := by
            change ketZeroOne (fun _ ↦ 1) = 0; simp [h10]
          have hk0 : ketZeroOne 0 = 1 := by simp
          rw [hk1, mul_zero, hk0] at hval
          norm_num at hval
        · intro v _ hv
          have hv0 : v = 0 := by
            ext i; fin_cases i
            rcases zmod2_cases_ex (v 0) with h | h
            · exact h
            · exfalso; apply hv; ext j; fin_cases j; exact h
          have hne' : (0 : Fin 1 → ZMod 2) ≠ v + P.xVec := by
            intro heq; have h0 := congrFun heq 0; simp [hv0, hx1] at h0
          simp [PauliOp.toMatrix_apply, hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsigned := isSignedWord_of_toLin_eq_self ketZeroOne_ne_zero hfix
      rw [PauliWord.isSignedWord_iff] at hsigned
      have hlp : PauliWord.localPhase P = 0 := by
        rcases hsigned with h0 | h2
        · exact h0
        · exfalso
          have hval := congrArg (fun v : QubitHilbert (Fin 1) ↦ v 0) hfix
          rw [PauliWord.toLin_eq_phase_smul_word, LinearMap.smul_apply, h2, PiLp.smul_apply,
            smul_eq_mul] at hval
          have hv2 : (2 : ZMod 4).val = 2 := rfl
          rw [hv2, Complex.I_sq] at hval
          have hword_val : (PauliWord.ofPauliOp P).toPauliOp.toLin ketZeroOne 0 = 1 := by
            rw [PauliOp.toLin_def]
            change (Matrix.mulVec (PauliWord.ofPauliOp P).toPauliOp.toMatrix ketZeroOne.ofLp) 0 = 1
            have hxall : P.xVec = 0 := funext fun i ↦ by fin_cases i; exact hx0
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin 1 → ZMod 2)]
            · simp [PauliOp.toMatrix_apply, hxall]
            · intro v _ hv
              have hne' : (0 : Fin 1 → ZMod 2) ≠ v := hv.symm
              simp [PauliOp.toMatrix_apply, hxall, hne']
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hword_val, mul_one] at hval
          have hk0 : ketZeroOne 0 = 1 := by simp
          rw [hk0] at hval; norm_num at hval
      have hP_eq : P = (PauliWord.ofPauliOp P).toPauliOp := by
        conv_lhs => rw [PauliWord.eq_phase_mul_word P, hlp]
        have h1 : (PauliOp.mk (ι := Fin 1) 0 0 0) = 1 := by ext q <;> simp
        rw [h1, one_mul]
      rcases zmod2_cases_ex (P.zVec 0) with hz0 | hz1
      · have hP1 : P = 1 := by
          rw [hP_eq]
          have hw0 : PauliWord.ofPauliOp P = 0 := by
            ext q <;> fin_cases q <;> simp [hx0, hz0]
          rw [hw0, PauliWord.toPauliOp_zero]
        rw [hP1]; exact Subgroup.one_mem _
      · have hPZ : P = PauliWord.pZ.toPauliOp := by
          rw [hP_eq]; congr 1
          ext q <;> fin_cases q <;> simp [hx0, hz1]
        rw [hPZ]
        exact Subgroup.subset_closure ⟨(⟨1, by omega⟩, PauliWord.pZ.toPauliOp),
          List.mem_singleton_self _, rfl⟩
  have hlead0 : ∀ p ∈ S₀, IsLeadingCol (PauliWord.ofPauliOp p.2).revbinZMod p.1 := by
    intro p hp; simp only [S₀, List.mem_singleton] at hp; subst hp
    rw [isLeadingCol_iff]
    constructor
    · rw [PauliWord.revbinZMod_apply]
      simp [PauliWord.ofPauliOp_toPauliOp]
    · intro j hj
      have hj0 : j = 0 := Fin.ext (by change j.val = 0; change j.val < 1 at hj; omega)
      subst hj0
      rw [PauliWord.revbinZMod_apply]
      simp [PauliWord.ofPauliOp_toPauliOp]
  have hmain := (findStabGensSingleChildRef_correct ketZeroOne_ne_zero (-Complex.I) PauliWord.pX
    S₀ (List.pairwise_singleton _ _) hlead0 hgen0).2.2.2
  rw [hres1, hres2] at hmain
  convert hmain using 2
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
    List.mem_singleton, Option.some.injEq]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, rfl, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨p, rfl, rfl⟩ | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm

/-- **Wrapped REF verification of Examples 3 & 5 (`main.tex` lines 737–743)**:
`findStabGensSingleChild` wraps `findStabGensSingleChildRef` with `insertRefRow`, inserting `-YX`
(leading column `0`) ahead of `(2, ZZ)` in `0` row multiplications to produce the strict REF
generating list `[(0, -YX), (2, ZZ)]` for `Stab(|00⟩ - i |11⟩)`. -/
theorem example_stabilizer_finding_ref :
    let S₀ : List (Fin 2 × PauliOp (Fin 1)) := [(⟨1, by omega⟩, PauliWord.pZ.toPauliOp)]
    let out := findStabGensSingleChild S₀ (-Complex.I) PauliWord.pX
    out = [(⟨0, by omega⟩, consPauliOp 1 1 (PauliOp.negOne * PauliWord.pX.toPauliOp)),
      (⟨2, by omega⟩, consPauliOp 0 1 PauliWord.pZ.toPauliOp)] ∧
    findStabGensSingleChildInsertOps S₀ (-Complex.I) PauliWord.pX = 0 ∧
    Subgroup.closure {P | ∃ p ∈ out, p.2 = P} =
      stateStabilizer (shannonVec ketZeroOne ((⟨-Complex.I, PauliWord.pX⟩ : PauliLim 1).toLin
        ketZeroOne)) := by
  dsimp only
  obtain ⟨h1, h2, hgen⟩ := example_stabilizer_finding
  set q := consPauliOp 1 1 (PauliOp.negOne * PauliWord.pX.toPauliOp)
  set r := consPauliOp 0 1 PauliWord.pZ.toPauliOp
  have hlead_q : firstLeadingCol (PauliWord.ofPauliOp q).revbinZMod = some ⟨0, by omega⟩ := by
    rw [firstLeadingCol_some_iff, isLeadingCol_iff]
    refine ⟨?_, fun j hj ↦ absurd (Nat.not_lt_zero j.val) (not_not.mpr hj)⟩
    rw [PauliWord.revbinZMod_apply]
    simp [q, cons_xVec_one]
  have hout : findStabGensSingleChild [(⟨1, by omega⟩, PauliWord.pZ.toPauliOp)] (-Complex.I)
      PauliWord.pX = [(⟨0, by omega⟩, q), (⟨2, by omega⟩, r)] := by
    rw [findStabGensSingleChild_of_some _ _ _ h2, h1]
    exact insertRefRow_cons_of_lt _ _ _ _ hlead_q (by decide)
  have hops : findStabGensSingleChildInsertOps [(⟨1, by omega⟩, PauliWord.pZ.toPauliOp)]
      (-Complex.I) PauliWord.pX = 0 := by
    rw [findStabGensSingleChildInsertOps_of_some _ _ _ h2, h1]
    exact insertRefRowOps_cons_of_lt _ _ _ _ hlead_q (by decide)
  refine ⟨hout, hops, ?_⟩
  rw [hout, ← hgen]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, rfl | rfl, rfl⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inr rfl, rfl⟩
    · exact ⟨_, Or.inl rfl, rfl⟩

/-- **Joint non-vacuity witness for `IsMaxReduced` and `max_reduced_canonical`**:
On $n = 2$ qubits, for any total node order `ord`, the entangled state
$\lvert\phi_1\rangle = \lvert 00\rangle + \frac{1}{2} i \lvert 11\rangle$ (nontrivial, non-product,
$|\beta| = \frac{1}{2} < 1$) and the Bell state
$\lvert\Phi^+\rangle = \lvert 00\rangle + \lvert 11\rangle$ ($|\beta| = 1$) each admit unique
max-reduced Pauli-LIMDDs whose evaluations are nonzero and Pauli-equivalent to them. -/
theorem maxReduced_nonvacuity_entangled (ord : ∀ k, LinearOrder (PauliLIMDD k)) :
    let φ₁ : QubitHilbert (Fin 2) :=
      shannonVec ketZeroOne ((⟨(1 / 2 : ℂ) * Complex.I, PauliWord.pX⟩ : PauliLim 1).toLin
        ketZeroOne)
    let φ₂ : QubitHilbert (Fin 2) :=
      shannonVec ketZeroOne ((⟨1, PauliWord.pX⟩ : PauliLim 1).toLin ketZeroOne)
    (∃! v : PauliLIMDD 2, IsMaxReduced ord v ∧ PauliLim.PauliEquiv v.eval φ₁) ∧
    (∃! v : PauliLIMDD 2, IsMaxReduced ord v ∧ PauliLim.PauliEquiv v.eval φ₂) := by
  dsimp only
  exact ⟨max_reduced_canonical ord _ ((shannonVec_ne_zero_iff _ _).mpr (Or.inl ketZeroOne_ne_zero)),
    max_reduced_canonical ord _ ((shannonVec_ne_zero_iff _ _).mpr (Or.inl ketZeroOne_ne_zero))⟩

end Papers.arxiv_2606_24789
