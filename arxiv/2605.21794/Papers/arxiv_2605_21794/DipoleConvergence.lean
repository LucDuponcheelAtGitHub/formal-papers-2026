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

public import Papers.arxiv_2605_21794.GalerkinConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Dipole CG Solution and Arbitrary-Degree $L^2$ Convergence

This module establishes the dipole portion of Section 6 of `arXiv:2605.21794v1`
(`numerical-analysis.tex`) under standard Lean axioms:

- **Exact $P_1$ dipole CG solution and $L^2$ rate**: explicit piecewise-linear solution
  `exactP1DipoleSol`, verification that `cgDipoleApprox M 1 Q hQ hnode pStar = exactP1DipoleSol`,
  elementwise $L^\infty$ error bounds, and $O(h^{1/2}|p^{\ast}|)$ error (`p1_dipole_l2_error_le`).
- **Arbitrary-degree $k \ge 1$ dipole decomposition and $L^2$ rate**: $H^1$-orthogonal bubble
  decomposition $\varphi_h^{D,k} = \varphi_h^{D,1} + b$ with $b \in V_h^{(k)}$ vanishing at all
  mesh nodes, decoupling on $e \ne e_Q$, $H^1$ stability $\|b'\|_{L^2(e_Q)} \le
  B' h_Q^{-1/2}|p^{\ast}|$, and $O(h^{1/2}|p^{\ast}|)$ bound `dipole_l2_error_le` for every
  $k \ge 1$.

## Main declarations

- `Papers.arxiv_2605_21794.exactP1DipoleSol`,
  `Papers.arxiv_2605_21794.cgDipoleApprox_one_eq_exactP1DipoleSol`: exact $P_1$ dipole CG
  solution on any periodic mesh.
- `Papers.arxiv_2605_21794.p1_dipole_l2_error_le`,
  `Papers.arxiv_2605_21794.dipole_l2_error_le`: $O(h^{1/2}|p^{\ast}|)$ dipole $L^2$ error
  bounds for $k = 1$ and arbitrary $k \ge 1$.

## Source correspondence

- `numerical-analysis.tex`, Section 6:
  `\label{eq:proof-dipole}` and the dipole part of `\label{thm:strongL2}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_21794

open Filter MeasureTheory Set
open scoped ENNReal NNReal Polynomial Topology

/-! ### Exact $P_1$ dipole CG solution and $O(h^{1/2}|p^{\ast}|)$ convergence -/

/-- Exact piecewise-linear $P_1$ dipole CG solution $\varphi_h^{D,1} \in V_h^{(1)}$ for a
non-nodal particle $Q \in [0, L)$ in element $i_Q = M.\mathrm{elemOf}(Q)$: slope $p^{\ast}/L$ off
$e_{i_Q}$, slope $p^{\ast}/L - p^{\ast}/h_{i_Q}$ on $e_{i_Q}$, shifted by its mean average so
$\int_0^L \varphi_h^{D,1}\,dq = 0$. -/
noncomputable def exactP1DipoleUnshifted {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Q : ℝ)
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) : ℝ → ℝ := by
  classical
  let iQ := M.elemOf hQ hnode
  let hQ_len := M.elemLen iQ
  let q₀ := M.nodes iQ.castSucc
  let v₀ : Fin (N + 1) → ℝ := fun j ↦
    pStar * ((M.nodes j : ℝ) / L - if (j : ℕ) ≤ (iQ : ℕ) then 0 else 1)
  exact mkPeriodicLagrange M fun i ↦
    Polynomial.C (v₀ i.castSucc) +
      Polynomial.C ((v₀ i.succ - v₀ i.castSucc) / M.elemLen i) *
        (Polynomial.X - Polynomial.C (M.nodes i.castSucc))

private lemma exactP1DipoleUnshifted_match {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Q : ℝ)
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) :
    let iQ := M.elemOf hQ hnode
    let v₀ : Fin (N + 1) → ℝ := fun j ↦
      pStar * ((M.nodes j : ℝ) / L - if (j : ℕ) ≤ (iQ : ℕ) then 0 else 1)
    let P : Fin N → Polynomial ℝ := fun i ↦
      Polynomial.C (v₀ i.castSucc) +
        Polynomial.C ((v₀ i.succ - v₀ i.castSucc) / M.elemLen i) *
          (Polynomial.X - Polynomial.C (M.nodes i.castSucc))
    (∀ i j : Fin N, i.1 + 1 = j.1 →
      (P i).eval (M.nodes i.succ) = (P j).eval (M.nodes j.castSucc)) ∧
    (P ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩).eval L =
      (P ⟨0, M.one_le_N⟩).eval 0 := by
  let iQ := M.elemOf hQ hnode
  let v₀ : Fin (N + 1) → ℝ := fun j ↦
    pStar * ((M.nodes j : ℝ) / L - if (j : ℕ) ≤ (iQ : ℕ) then 0 else 1)
  let P : Fin N → Polynomial ℝ := fun i ↦
    Polynomial.C (v₀ i.castSucc) +
      Polynomial.C ((v₀ i.succ - v₀ i.castSucc) / M.elemLen i) *
        (Polynomial.X - Polynomial.C (M.nodes i.castSucc))
  constructor
  · intro i j hij
    have hsucc_eq : i.succ = j.castSucc := Fin.ext hij
    have hne0 : M.elemLen i ≠ 0 := (M.elemLen_pos i).ne'
    have hdiff : M.nodes i.succ - M.nodes i.castSucc = M.elemLen i := (M.elemLen_def i).symm
    dsimp only [P]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [hdiff, div_mul_cancel₀ _ hne0, add_sub_cancel, sub_self, mul_zero, add_zero, hsucc_eq]
  · set iL : Fin N := ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩
    have hsucc : iL.succ = Fin.last N := by ext; simp [iL, M.one_le_N]
    have hnodeL : M.nodes iL.succ = L := by rw [hsucc, M.nodes_last]
    have hcast0 : (⟨0, M.one_le_N⟩ : Fin N).castSucc = 0 := rfl
    have hnode0 : M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc = 0 := by
      rw [hcast0, M.nodes_zero]
    have hneL : M.elemLen iL ≠ 0 := (M.elemLen_pos iL).ne'
    have hdiff : L - M.nodes iL.castSucc = M.elemLen iL := by
      rw [M.elemLen_def, hnodeL]
    have hLval : (P iL).eval L = v₀ (Fin.last N) := by
      dsimp only [P]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X]
      rw [hdiff, div_mul_cancel₀ _ hneL, add_sub_cancel, hsucc]
    have h0val : (P ⟨0, M.one_le_N⟩).eval 0 = v₀ 0 := by
      dsimp only [P]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X]
      rw [hnode0, sub_self, mul_zero, add_zero, hcast0]
    have hvL : v₀ (Fin.last N) = 0 := by
      have hiQ_lt : (iQ : ℕ) < N := iQ.isLt
      have hnle : ¬ ((Fin.last N : ℕ) ≤ (iQ : ℕ)) := by simp
      dsimp only [v₀]
      rw [M.nodes_last, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnle h)),
        div_self M.pos_L.ne', sub_self, mul_zero]
    have hv0 : v₀ 0 = 0 := by
      have hle : ((0 : Fin (N + 1)) : ℕ) ≤ (iQ : ℕ) := Nat.zero_le _
      dsimp only [v₀]
      rw [M.nodes_zero, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
        zero_div, sub_zero, mul_zero]
    rw [hLval, h0val, hvL, hv0]

theorem exactP1DipoleUnshifted_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Q : ℝ)
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) :
    exactP1DipoleUnshifted M Q hQ hnode pStar ∈ periodicLagrangeSpace M 1 := by
  classical
  obtain ⟨hm1, hm2⟩ := exactP1DipoleUnshifted_match M Q hQ hnode pStar
  refine mkPeriodicLagrange_mem M 1 _ (fun i ↦ ?_) hm1 hm2
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_le.trans (by decide)) ?_)
  rw [Polynomial.C_mul']
  refine (Polynomial.degree_smul_le _ _).trans ?_
  exact (Polynomial.degree_sub_le _ _).trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

theorem exactP1DipoleUnshifted_eq_on_elemIcc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Q : ℝ)
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) (i : Fin N)
    {q : ℝ} (hq : q ∈ M.elemIcc i) :
    exactP1DipoleUnshifted M Q hQ hnode pStar q =
      let iQ := M.elemOf hQ hnode
      let v₀ : Fin (N + 1) → ℝ := fun j ↦
        pStar * ((M.nodes j : ℝ) / L - if (j : ℕ) ≤ (iQ : ℕ) then 0 else 1)
      v₀ i.castSucc + ((v₀ i.succ - v₀ i.castSucc) / M.elemLen i) * (q - M.nodes i.castSucc) := by
  classical
  obtain ⟨hm1, hm2⟩ := exactP1DipoleUnshifted_match M Q hQ hnode pStar
  have h := mkPeriodicLagrange_eq_on_elemIcc M _ hm1 hm2 i hq
  dsimp only [exactP1DipoleUnshifted]
  rw [h]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X]

theorem exactP1DipoleUnshifted_slope_eq {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Q : ℝ)
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) (i : Fin N) :
    (elemPoly M 1 (exactP1DipoleUnshifted M Q hQ hnode pStar)
      (exactP1DipoleUnshifted_mem M Q hQ hnode pStar) i).derivative =
      Polynomial.C (pStar / L - if i = M.elemOf hQ hnode then pStar / M.elemLen i else 0) := by
  let iQ := M.elemOf hQ hnode
  let v₀ : Fin (N + 1) → ℝ := fun j ↦
    pStar * ((M.nodes j : ℝ) / L - if (j : ℕ) ≤ (iQ : ℕ) then 0 else 1)
  have hp : elemPoly M 1 (exactP1DipoleUnshifted M Q hQ hnode pStar)
      (exactP1DipoleUnshifted_mem M Q hQ hnode pStar) i =
      Polynomial.C (v₀ i.castSucc) +
        Polynomial.C ((v₀ i.succ - v₀ i.castSucc) / M.elemLen i) *
          (Polynomial.X - Polynomial.C (M.nodes i.castSucc)) := by
    refine elemPoly_eq_of_eval_eq M 1 _ _ i fun q hq ↦ ?_
    have h := exactP1DipoleUnshifted_eq_on_elemIcc M Q hQ hnode pStar i hq
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X] at h ⊢
    exact h
  rw [hp, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, mul_one]
  congr 1
  have hcast : (i.castSucc : ℕ) = i.1 := rfl
  have hsucc : (i.succ : ℕ) = i.1 + 1 := rfl
  have hdiff : M.nodes i.succ - M.nodes i.castSucc = M.elemLen i := (M.elemLen_def i).symm
  have hneL : L ≠ 0 := M.pos_L.ne'
  have hnei : M.elemLen i ≠ 0 := (M.elemLen_pos i).ne'
  by_cases heq : i = iQ
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq))]
    have h1 : (i.castSucc : ℕ) ≤ (iQ : ℕ) := by rw [heq]; exact le_rfl
    have h2 : ¬ ((i.succ : ℕ) ≤ (iQ : ℕ)) := by
      rw [heq]
      change ¬ (iQ.1 + 1 ≤ iQ.1)
      omega
    dsimp only [v₀]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]
    have hnum : pStar * (M.nodes i.succ / L - 1) - pStar * (M.nodes i.castSucc / L - 0) =
        pStar * (M.elemLen i / L - 1) := by
      rw [← hdiff]; ring
    rw [hnum]
    field_simp [hneL, hnei]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (heq h))]
    have hiff : (i.castSucc : ℕ) ≤ (iQ : ℕ) ↔ (i.succ : ℕ) ≤ (iQ : ℕ) := by
      have hne_val : i.1 ≠ iQ.1 := fun h ↦ heq (Fin.ext h)
      omega
    by_cases hle : (i.castSucc : ℕ) ≤ (iQ : ℕ)
    · have hle2 : (i.succ : ℕ) ≤ (iQ : ℕ) := hiff.mp hle
      dsimp only [v₀]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle2))]
      have hnum : pStar * (M.nodes i.succ / L - 0) - pStar * (M.nodes i.castSucc / L - 0) =
          pStar * (M.elemLen i / L) := by
        rw [← hdiff]; ring
      rw [hnum]
      field_simp [hneL, hnei]
      ring
    · have hle2 : ¬ ((i.succ : ℕ) ≤ (iQ : ℕ)) := fun h ↦ hle (hiff.mpr h)
      dsimp only [v₀]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hle2 h))]
      have hnum : pStar * (M.nodes i.succ / L - 1) - pStar * (M.nodes i.castSucc / L - 1) =
          pStar * (M.elemLen i / L) := by
        rw [← hdiff]; ring
      rw [hnum]
      field_simp [hneL, hnei]
      ring

/-- Exact $P_1$ dipole CG solution $\varphi_h^{D,1} =
\mathrm{subMean}\ L\ \mathrm{exactP1DipoleUnshifted} \in V_h^{(1)}$. -/
noncomputable def exactP1DipoleSol {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Q : ℝ)
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) : ℝ → ℝ :=
  subMean L (exactP1DipoleUnshifted M Q hQ hnode pStar)

theorem exactP1DipoleSol_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Q : ℝ)
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) :
    exactP1DipoleSol M Q hQ hnode pStar ∈ periodicCGSpace M 1 :=
  subMean_mem_periodicCGSpace M 1 (exactP1DipoleUnshifted_mem M Q hQ hnode pStar)

theorem cgDipoleApprox_one_eq_exactP1DipoleSol {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Q : ℝ)
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) :
    cgDipoleApprox M 1 Q hQ hnode pStar = exactP1DipoleSol M Q hQ hnode pStar := by
  symm
  refine eq_cgDipoleApprox_of_variational M 1 Q hQ hnode pStar
    (exactP1DipoleSol_mem M Q hQ hnode pStar) fun v_h hv_h ↦ ?_
  have hlag := (mem_periodicCGSpace_iff.mp hv_h).1
  have hmean := (mem_periodicCGSpace_iff.mp hv_h).2
  have hmem_un := exactP1DipoleUnshifted_mem M Q hQ hnode pStar
  have hd_eq : deriv (exactP1DipoleSol M Q hQ hnode pStar) =
      deriv (exactP1DipoleUnshifted M Q hQ hnode pStar) := by
    ext q
    rw [show exactP1DipoleSol M Q hQ hnode pStar =
      fun x ↦ exactP1DipoleUnshifted M Q hQ hnode pStar x -
        (1 / L) * ∫ s in (0 : ℝ)..L, exactP1DipoleUnshifted M Q hQ hnode pStar s from
      funext (subMean_def L _)]
    exact deriv_sub_const _
  rw [hd_eq, integral_deriv_mul_deriv_eq_sum_elem M 1 hmem_un hlag]
  let iQ := M.elemOf hQ hnode
  have hderiv_elem : ∀ i : Fin N,
      (∫ q in M.nodes i.castSucc..M.nodes i.succ,
        (elemPoly M 1 (exactP1DipoleUnshifted M Q hQ hnode pStar) hmem_un i).derivative.eval q *
          (elemPoly M 1 v_h hlag i).derivative.eval q) =
        (pStar / L - if i = iQ then pStar / M.elemLen i else 0) *
          (v_h (M.nodes i.succ) - v_h (M.nodes i.castSucc)) := by
    intro i
    rw [exactP1DipoleUnshifted_slope_eq M Q hQ hnode pStar i]
    simp only [Polynomial.eval_C, intervalIntegral.integral_const_mul]
    congr 1
    let pv := elemPoly M 1 v_h hlag i
    have hftc : (∫ q in M.nodes i.castSucc..M.nodes i.succ, pv.derivative.eval q) =
        pv.eval (M.nodes i.succ) - pv.eval (M.nodes i.castSucc) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ pv.hasDerivAt x)
        (pv.derivative.continuous.intervalIntegrable _ _)
    have hmem_l : M.nodes i.castSucc ∈ M.elemIcc i := by
      rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ i).le⟩
    have hmem_r : M.nodes i.succ ∈ M.elemIcc i := by
      rw [M.elemIcc_def]; exact ⟨(M.nodes_castSucc_lt_succ i).le, le_rfl⟩
    rw [hftc, eval_elemPoly_eq_on_elemIcc M 1 v_h hlag i hmem_r,
      eval_elemPoly_eq_on_elemIcc M 1 v_h hlag i hmem_l]
  simp_rw [hderiv_elem]
  have hsplit_sum : (∑ i : Fin N, (pStar / L - if i = iQ then pStar / M.elemLen i else 0) *
        (v_h (M.nodes i.succ) - v_h (M.nodes i.castSucc))) =
      (pStar / L) * (∑ i : Fin N, (v_h (M.nodes i.succ) - v_h (M.nodes i.castSucc))) -
        (pStar / M.elemLen iQ) * (v_h (M.nodes iQ.succ) - v_h (M.nodes iQ.castSucc)) := by
    have hexp : ∀ i : Fin N,
        (pStar / L - if i = iQ then pStar / M.elemLen i else 0) *
          (v_h (M.nodes i.succ) - v_h (M.nodes i.castSucc)) =
        (pStar / L) * (v_h (M.nodes i.succ) - v_h (M.nodes i.castSucc)) -
          (if i = iQ then
            (pStar / M.elemLen i) * (v_h (M.nodes i.succ) - v_h (M.nodes i.castSucc))
            else 0) := fun i ↦ by split_ifs <;> ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ iQ)))]
  have htele : (∑ i : Fin N, (v_h (M.nodes i.succ) - v_h (M.nodes i.castSucc))) = 0 := by
    have haux : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
        (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          have hih := ih (fun j ↦ f j.castSucc)
          have h1 : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
          simp only [h1]
          have hl : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
          rw [hl]
          rw [h0] at hih
          linarith [hih]
    have hv_L : v_h L = v_h 0 := by
      simpa using (mem_periodicLagrangeSpace_iff.mp hlag).2.1 0
    rw [haux N (fun j ↦ v_h (M.nodes j)), M.nodes_last, M.nodes_zero, hv_L, sub_self]
  have hQ_oo : Q ∈ M.elemIoo iQ := M.mem_elemIoo_elemOf hQ hnode
  have hd_Q : deriv v_h Q =
      (v_h (M.nodes iQ.succ) - v_h (M.nodes iQ.castSucc)) / M.elemLen iQ := by
    rw [deriv_eq_of_mem_elemIoo M 1 hlag iQ hQ_oo]
    let p_lin : Polynomial ℝ :=
      Polynomial.C (v_h (M.nodes iQ.castSucc)) +
        Polynomial.C ((v_h (M.nodes iQ.succ) - v_h (M.nodes iQ.castSucc)) / M.elemLen iQ) *
          (Polynomial.X - Polynomial.C (M.nodes iQ.castSucc))
    have hp : elemPoly M 1 v_h hlag iQ = p_lin := by
      have hp1 : elemPoly M 1 v_h hlag iQ ∈ Polynomial.degreeLE ℝ 1 :=
        elemPoly_mem_degreeLE M 1 v_h hlag iQ
      have hlin : p_lin ∈ Polynomial.degreeLE ℝ 1 := by
        rw [Polynomial.mem_degreeLE]
        refine (Polynomial.degree_add_le _ _).trans
          (max_le (Polynomial.degree_C_le.trans (by decide)) ?_)
        rw [Polynomial.C_mul']
        refine (Polynomial.degree_smul_le _ _).trans ?_
        exact (Polynomial.degree_sub_le _ _).trans
          (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))
      have hdiff_deg : (elemPoly M 1 v_h hlag iQ - p_lin).natDegree ≤ 1 := by
        have hd := Submodule.sub_mem _ hp1 hlin
        rw [Polynomial.mem_degreeLE] at hd
        by_cases h0 : elemPoly M 1 v_h hlag iQ - p_lin = 0
        · simp [h0]
        · exact Polynomial.natDegree_le_of_degree_le hd
      have hmem_l : M.nodes iQ.castSucc ∈ M.elemIcc iQ := by
        rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ iQ).le⟩
      have hmem_r : M.nodes iQ.succ ∈ M.elemIcc iQ := by
        rw [M.elemIcc_def]; exact ⟨(M.nodes_castSucc_lt_succ iQ).le, le_rfl⟩
      have hroot1 : (elemPoly M 1 v_h hlag iQ - p_lin).eval (M.nodes iQ.castSucc) = 0 := by
        rw [Polynomial.eval_sub, eval_elemPoly_eq_on_elemIcc M 1 v_h hlag iQ hmem_l]
        simp [p_lin]
      have hroot2 : (elemPoly M 1 v_h hlag iQ - p_lin).eval (M.nodes iQ.succ) = 0 := by
        rw [Polynomial.eval_sub, eval_elemPoly_eq_on_elemIcc M 1 v_h hlag iQ hmem_r]
        have hne : M.elemLen iQ ≠ 0 := (M.elemLen_pos iQ).ne'
        have hdiff : M.nodes iQ.succ - M.nodes iQ.castSucc = M.elemLen iQ :=
          (M.elemLen_def iQ).symm
        simp [p_lin, hdiff, div_mul_cancel₀ _ hne]
      by_contra hne_p
      have hdiff0 : elemPoly M 1 v_h hlag iQ - p_lin ≠ 0 := sub_ne_zero.mpr hne_p
      have hm1 : M.nodes iQ.castSucc ∈ (elemPoly M 1 v_h hlag iQ - p_lin).roots :=
        (Polynomial.mem_roots hdiff0).mpr hroot1
      have hm2 : M.nodes iQ.succ ∈ (elemPoly M 1 v_h hlag iQ - p_lin).roots :=
        (Polynomial.mem_roots hdiff0).mpr hroot2
      have hsub : ({M.nodes iQ.castSucc, M.nodes iQ.succ} : Finset ℝ) ⊆
          (elemPoly M 1 v_h hlag iQ - p_lin).roots.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Multiset.mem_toFinset]
        rcases hx with rfl | rfl <;> assumption
      have hcard2 : ({M.nodes iQ.castSucc, M.nodes iQ.succ} : Finset ℝ).card = 2 :=
        Finset.card_pair (M.nodes_castSucc_lt_succ iQ).ne
      have hle1 := (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
      omega
    rw [hp]
    dsimp [p_lin]
    rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_C]
  rw [hsplit_sum, htele, mul_zero, zero_sub, hd_Q]
  ring

/-- Explicit representation of `exactP1DipoleUnshifted` on `[0, L]` vs `dipolePotential` via a
piecewise-linear function agreeing with `dipolePotential` on `[0, L] \ (q_{i_Q}, q_{i_Q+1})`
(up to the constant shift `pStar * (Q / L - 1 / 2)`): specifically, for any `q ∈ M.elemIcc i` with
`i ≠ i_Q`,
`dipolePotential L Q pStar q - exactP1DipoleUnshifted M Q hQ hnode pStar q` equals the constant
`pStar * (1 / 2 - Q / L)`! -/
private lemma dipolePotential_sub_exactP1DipoleUnshifted_eq_const_of_ne {L : ℝ} {N : ℕ}
    (M : PeriodicMesh L N) {Q : ℝ} (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q)
    (pStar : ℝ) {i : Fin N} (hi : i ≠ M.elemOf hQ hnode) {q : ℝ} (hq : q ∈ M.elemIcc i) :
    dipolePotential L Q pStar q - exactP1DipoleUnshifted M Q hQ hnode pStar q =
      pStar * (1 / 2 - Q / L) := by
  let iQ := M.elemOf hQ hnode
  have hQ_oo : Q ∈ M.elemIoo iQ := M.mem_elemIoo_elemOf hQ hnode
  rw [M.elemIoo_def] at hQ_oo
  rw [M.elemIcc_def] at hq
  rw [exactP1DipoleUnshifted_eq_on_elemIcc M Q hQ hnode pStar i hq]
  have hQ_pos : 0 < Q := by
    refine lt_of_le_of_ne hQ.1 (fun h0 ↦ hnode ?_)
    rw [M.isMeshNode_def]
    exact ⟨0, by rw [M.nodes_zero, h0]⟩
  have hiff : (i.castSucc : ℕ) ≤ (iQ : ℕ) ↔ (i.succ : ℕ) ≤ (iQ : ℕ) := by
    have hne : i.1 ≠ iQ.1 := fun h ↦ hi (Fin.ext h)
    have h1 : (i.castSucc : ℕ) = i.1 := Fin.val_castSucc i
    have h2 : (i.succ : ℕ) = i.1 + 1 := Fin.val_succ i
    omega
  have hneL : L ≠ 0 := M.pos_L.ne'
  have hnei : M.elemLen i ≠ 0 := (M.elemLen_pos i).ne'
  have hdiff : M.nodes i.succ - M.nodes i.castSucc = M.elemLen i := (M.elemLen_def i).symm
  by_cases hle : (i.castSucc : ℕ) ≤ (iQ : ℕ)
  · have hle2 : (i.succ : ℕ) ≤ (iQ : ℕ) := hiff.mp hle
    have hi_lt : i.1 < iQ.1 := lt_of_le_of_ne hle (fun h ↦ hi (Fin.ext h))
    have hq_lt_Q : q < Q := by
      have hsucc_le : i.succ.1 ≤ iQ.castSucc.1 := hi_lt
      have hn_le : M.nodes i.succ ≤ M.nodes iQ.castSucc :=
        M.strictMono_nodes.monotone (Fin.mk_le_mk.mpr hsucc_le)
      linarith [hq.2, hQ_oo.1]
    have hq_pos : 0 ≤ q := le_trans (M.nodes_nonneg i.castSucc) hq.1
    have hqQ_oo : q + L ∈ Ioo Q (Q + L) := ⟨by linarith [hQ.2], by linarith⟩
    have hdp : dipolePotential L Q pStar q = pStar * ((q + L - Q) / L - 1 / 2) := by
      have hper := (periodic_dipolePotential L Q pStar q).symm
      rw [hper, dipolePotential_eq_on_Ioo M.pos_L hqQ_oo]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle2)), hdp]
    field_simp [hneL, hnei]
    rw [← hdiff]
    ring
  · have hle2 : ¬ ((i.succ : ℕ) ≤ (iQ : ℕ)) := fun h ↦ hle (hiff.mpr h)
    have hQ_lt : iQ.1 < i.1 := by
      change ¬ (i.1 ≤ iQ.1) at hle
      omega
    have hQ_lt_q : Q < q := by
      have hsucc_le : iQ.succ.1 ≤ i.castSucc.1 := hQ_lt
      have hn_le : M.nodes iQ.succ ≤ M.nodes i.castSucc :=
        M.strictMono_nodes.monotone (Fin.mk_le_mk.mpr hsucc_le)
      linarith [hq.1, hQ_oo.2]
    have hq_le_L : q ≤ L := le_trans hq.2 (M.nodes_le_L i.succ)
    have hqQ_oo : q ∈ Ioo Q (Q + L) := ⟨hQ_lt_q, by linarith⟩
    have hdp : dipolePotential L Q pStar q = pStar * ((q - Q) / L - 1 / 2) :=
      dipolePotential_eq_on_Ioo M.pos_L hqQ_oo
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hle2 h)), hdp]
    field_simp [hneL, hnei]
    rw [← hdiff]
    ring

private lemma dipolePotential_sub_exactP1DipoleUnshifted_bound_on_self {L : ℝ} {N : ℕ}
    (M : PeriodicMesh L N) {Q : ℝ} (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q)
    (pStar : ℝ) {q : ℝ} (hq : q ∈ M.elemIcc (M.elemOf hQ hnode)) :
    |(dipolePotential L Q pStar q - exactP1DipoleUnshifted M Q hQ hnode pStar q) -
        pStar * (1 / 2 - Q / L)| ≤ |pStar| := by
  have hQ_pos : 0 < Q := by
    refine lt_of_le_of_ne hQ.1 (fun h0 ↦ hnode ?_)
    rw [M.isMeshNode_def]
    exact ⟨0, by rw [M.nodes_zero, h0]⟩
  let iQ := M.elemOf hQ hnode
  have hQ_oo : Q ∈ M.elemIoo iQ := M.mem_elemIoo_elemOf hQ hnode
  rw [M.elemIoo_def] at hQ_oo
  rw [M.elemIcc_def] at hq
  rw [exactP1DipoleUnshifted_eq_on_elemIcc M Q hQ hnode pStar iQ hq]
  have h1 : (iQ.castSucc : ℕ) ≤ (iQ : ℕ) := le_rfl
  have h2 : ¬ ((iQ.succ : ℕ) ≤ (iQ : ℕ)) := by
    change ¬ (iQ.1 + 1 ≤ iQ.1)
    omega
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]
  have hdiff : M.nodes iQ.succ - M.nodes iQ.castSucc = M.elemLen iQ := (M.elemLen_def iQ).symm
  have hneL : L ≠ 0 := M.pos_L.ne'
  have hnei : M.elemLen iQ ≠ 0 := (M.elemLen_pos iQ).ne'
  have hun_eq : pStar * (M.nodes iQ.castSucc / L - 0) +
      (pStar * (M.nodes iQ.succ / L - 1) - pStar * (M.nodes iQ.castSucc / L - 0)) /
        M.elemLen iQ * (q - M.nodes iQ.castSucc) =
      pStar * (q / L - (q - M.nodes iQ.castSucc) / M.elemLen iQ) := by
    field_simp [hneL, hnei]
    rw [← hdiff]
    ring
  rw [hun_eq]
  have ht_nonneg : 0 ≤ (q - M.nodes iQ.castSucc) / M.elemLen iQ :=
    div_nonneg (sub_nonneg.mpr hq.1) (M.elemLen_pos iQ).le
  have ht_le_one : (q - M.nodes iQ.castSucc) / M.elemLen iQ ≤ 1 := by
    rw [div_le_one (M.elemLen_pos iQ)]
    linarith [hq.2, hdiff]
  rcases lt_trichotomy q Q with hlt | heq | hgt
  · have hq0 : 0 ≤ q := le_trans (M.nodes_nonneg iQ.castSucc) hq.1
    have hqL : q + L ∈ Ioo Q (Q + L) := ⟨by linarith [hQ.2], by linarith⟩
    have hdp : dipolePotential L Q pStar q = pStar * ((q + L - Q) / L - 1 / 2) := by
      have hper := (periodic_dipolePotential L Q pStar q).symm
      rw [hper, dipolePotential_eq_on_Ioo M.pos_L hqL]
    rw [hdp]
    have hsimp : (pStar * ((q + L - Q) / L - 1 / 2) -
        pStar * (q / L - (q - M.nodes iQ.castSucc) / M.elemLen iQ)) -
        pStar * (1 / 2 - Q / L) =
        pStar * ((q - M.nodes iQ.castSucc) / M.elemLen iQ) := by
      field_simp [hneL]; ring
    rw [hsimp, abs_mul, abs_of_nonneg ht_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) ht_le_one
  · rw [heq, dipolePotential_self]
    have ht_nonneg_Q : 0 ≤ (Q - M.nodes iQ.castSucc) / M.elemLen iQ := by rwa [← heq]
    have ht_le_one_Q : (Q - M.nodes iQ.castSucc) / M.elemLen iQ ≤ 1 := by rwa [← heq]
    have hsimp : (0 - pStar * (Q / L - (Q - M.nodes iQ.castSucc) / M.elemLen iQ)) -
        pStar * (1 / 2 - Q / L) =
        pStar * ((Q - M.nodes iQ.castSucc) / M.elemLen iQ - 1 / 2) := by
      field_simp [hneL]; ring
    rw [hsimp, abs_mul]
    have habs : |(Q - M.nodes iQ.castSucc) / M.elemLen iQ - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_mul_of_nonneg_left habs (abs_nonneg _)).trans (by linarith [abs_nonneg pStar])
  · have hq_le_L : q ≤ L := le_trans hq.2 (M.nodes_le_L iQ.succ)
    have hqQ : q ∈ Ioo Q (Q + L) := ⟨hgt, by linarith⟩
    have hdp : dipolePotential L Q pStar q = pStar * ((q - Q) / L - 1 / 2) :=
      dipolePotential_eq_on_Ioo M.pos_L hqQ
    rw [hdp]
    have hsimp : (pStar * ((q - Q) / L - 1 / 2) -
        pStar * (q / L - (q - M.nodes iQ.castSucc) / M.elemLen iQ)) -
        pStar * (1 / 2 - Q / L) =
        pStar * ((q - M.nodes iQ.castSucc) / M.elemLen iQ - 1) := by
      field_simp [hneL]; ring
    rw [hsimp, abs_mul]
    have habs : |(q - M.nodes iQ.castSucc) / M.elemLen iQ - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht_nonneg, ht_le_one]
    exact mul_le_of_le_one_right (abs_nonneg _) habs

/-- Exact $P_1$ dipole $L^2$ error bound: for every periodic mesh $M$ and non-nodal $Q \in [0, L)$,
$\|\varphi_D - \varphi_h^{D,1}\|_{L^2(0, L)} \le 2\,h^{1/2}\,|p^{\ast}|$. -/
theorem p1_dipole_l2_error_le {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {Q : ℝ}
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) :
    l2NormOnZeroL L (fun q ↦
      dipolePotential L Q pStar q - exactP1DipoleSol M Q hQ hnode pStar q) ≤
      2 * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
  let φD := dipolePotential L Q pStar
  let u₀ := exactP1DipoleUnshifted M Q hQ hnode pStar
  let u := exactP1DipoleSol M Q hQ hnode pStar
  let cShift : ℝ := pStar * (1 / 2 - Q / L)
  let δ : ℝ → ℝ := fun q ↦ (φD q - u₀ q) - cShift
  let iQ := M.elemOf hQ hnode
  have hu₀_mem := exactP1DipoleUnshifted_mem M Q hQ hnode pStar
  have hu₀_cont := (mem_periodicLagrangeSpace_iff.mp hu₀_mem).1
  have hδ_int : IntervalIntegrable δ volume 0 L :=
    ((intervalIntegrable_dipolePotential M.pos_L Q pStar 0 L).sub
      (hu₀_cont.intervalIntegrable 0 L)).sub intervalIntegrable_const
  have hδ_sq_int : IntervalIntegrable (fun q ↦ (δ q) ^ 2) volume 0 L := by
    have hφ_m2 : MemLp φD 2 (volume.restrict (Ioc 0 L)) :=
      memLp_two_dipolePotential M.pos_L Q pStar
    have hu_m2 : MemLp (fun q ↦ u₀ q + cShift) 2 (volume.restrict (Ioc 0 L)) := by
      obtain ⟨qmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, M.pos_L.le⟩
        (continuous_norm.comp (hu₀_cont.add continuous_const)).continuousOn
      refine MemLp.of_bound
        ((hu₀_cont.add continuous_const).measurable.aestronglyMeasurable)
        ‖u₀ qmax + cShift‖ ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun q hq ↦ isMaxOn_iff.mp hmax q (Ioc_subset_Icc_self hq)
    have hδ_m2 : MemLp δ 2 (volume.restrict (Ioc 0 L)) := by
      have hsub : δ = fun q ↦ φD q - (u₀ q + cShift) := by ext q; dsimp [δ]; ring
      rw [hsub]
      exact hφ_m2.sub hu_m2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.pos_L.le]
    exact hδ_m2.integrable_sq
  have hδ_mean_bound : |∫ q in (0 : ℝ)..L, δ q| ≤ M.elemLen iQ * |pStar| := by
    rw [M.integral_zero_to_L_eq_sum_elem hδ_int]
    have hzero_off : ∀ i : Fin N, i ≠ iQ →
        ∫ q in M.nodes i.castSucc..M.nodes i.succ, δ q = 0 := by
      intro i hi
      have hcongr : (∫ q in M.nodes i.castSucc..M.nodes i.succ, δ q) =
          ∫ _q in M.nodes i.castSucc..M.nodes i.succ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun q hq ↦ ?_
        rw [uIcc_of_le (M.nodes_castSucc_lt_succ i).le] at hq
        have hq_e : q ∈ M.elemIcc i := by rwa [M.elemIcc_def]
        dsimp only [δ, φD, u₀, cShift]
        rw [dipolePotential_sub_exactP1DipoleUnshifted_eq_const_of_ne M hQ hnode pStar hi hq_e,
          sub_self]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [Finset.sum_eq_single iQ (fun i _ hi ↦ hzero_off i hi)
      (fun hi ↦ False.elim (hi (Finset.mem_univ iQ)))]
    calc |∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, δ q|
        ≤ ∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, |δ q| :=
          intervalIntegral.abs_integral_le_integral_abs (M.nodes_castSucc_lt_succ iQ).le
      _ ≤ ∫ _q in M.nodes iQ.castSucc..M.nodes iQ.succ, |pStar| := by
          refine intervalIntegral.integral_mono_on (M.nodes_castSucc_lt_succ iQ).le ?_
            intervalIntegrable_const fun q hq ↦ ?_
          · exact (hδ_int.mono_set (by
              rw [uIcc_of_le (M.nodes_castSucc_lt_succ iQ).le, uIcc_of_le M.pos_L.le]
              exact M.elemIcc_def iQ ▸ M.elemIcc_subset_Icc iQ)).abs
          · exact dipolePotential_sub_exactP1DipoleUnshifted_bound_on_self M hQ hnode pStar
              (by rwa [M.elemIcc_def])
      _ = M.elemLen iQ * |pStar| := by
          rw [intervalIntegral.integral_const, smul_eq_mul, ← M.elemLen_def iQ]
  have hδ_l2_bound : (∫ q in (0 : ℝ)..L, (δ q) ^ 2) ≤ M.elemLen iQ * pStar ^ 2 := by
    rw [M.integral_zero_to_L_eq_sum_elem hδ_sq_int]
    have hzero_off : ∀ i : Fin N, i ≠ iQ →
        ∫ q in M.nodes i.castSucc..M.nodes i.succ, (δ q) ^ 2 = 0 := by
      intro i hi
      have hcongr : (∫ q in M.nodes i.castSucc..M.nodes i.succ, (δ q) ^ 2) =
          ∫ _q in M.nodes i.castSucc..M.nodes i.succ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun q hq ↦ ?_
        rw [uIcc_of_le (M.nodes_castSucc_lt_succ i).le] at hq
        have hq_e : q ∈ M.elemIcc i := by rwa [M.elemIcc_def]
        dsimp only [δ, φD, u₀, cShift]
        rw [dipolePotential_sub_exactP1DipoleUnshifted_eq_const_of_ne M hQ hnode pStar hi hq_e,
          sub_self, zero_pow two_ne_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [Finset.sum_eq_single iQ (fun i _ hi ↦ hzero_off i hi)
      (fun hi ↦ False.elim (hi (Finset.mem_univ iQ)))]
    have hmono : (∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, (δ q) ^ 2) ≤
        ∫ _q in M.nodes iQ.castSucc..M.nodes iQ.succ, pStar ^ 2 := by
      refine intervalIntegral.integral_mono_on (M.nodes_castSucc_lt_succ iQ).le ?_
        intervalIntegrable_const fun q hq ↦ ?_
      · exact hδ_sq_int.mono_set (by
          rw [uIcc_of_le (M.nodes_castSucc_lt_succ iQ).le, uIcc_of_le M.pos_L.le]
          exact M.elemIcc_def iQ ▸ M.elemIcc_subset_Icc iQ)
      · have hle := dipolePotential_sub_exactP1DipoleUnshifted_bound_on_self M hQ hnode pStar
          (by rwa [M.elemIcc_def])
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
        dsimp only [δ, φD, u₀, cShift]
        simpa [sq_abs] using hsq
    simpa [intervalIntegral.integral_const, smul_eq_mul, ← M.elemLen_def iQ] using hmono
  let m₀ : ℝ := (1 / L) * ∫ q in (0 : ℝ)..L, δ q
  have herr_eq : (fun q ↦ φD q - u q) = fun q ↦ δ q - m₀ := by
    ext q
    have hu_def : u q = u₀ q - (1 / L) * ∫ s in (0 : ℝ)..L, u₀ s := subMean_def L u₀ q
    have hmean_δ : (∫ s in (0 : ℝ)..L, δ s) = -(∫ s in (0 : ℝ)..L, u₀ s) - L * cShift := by
      have h1 : (∫ s in (0 : ℝ)..L, φD s - u₀ s) = -(∫ s in (0 : ℝ)..L, u₀ s) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_dipolePotential M.pos_L Q pStar 0 L)
          (hu₀_cont.intervalIntegrable 0 L), integral_dipolePotential_eq_zero M.pos_L Q pStar,
          zero_sub]
      dsimp only [δ]
      rw [intervalIntegral.integral_sub
        ((intervalIntegrable_dipolePotential M.pos_L Q pStar 0 L).sub
          (hu₀_cont.intervalIntegrable 0 L))
        intervalIntegrable_const, h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [m₀, δ]
    rw [hu_def, hmean_δ]
    field_simp [M.pos_L.ne']
    ring
  have hm₀_bound : |m₀| ≤ (M.elemLen iQ / L) * |pStar| := by
    dsimp only [m₀]
    rw [abs_mul, abs_div, abs_one, abs_of_pos M.pos_L]
    have hL_nn : (0 : ℝ) ≤ 1 / L := div_nonneg zero_le_one M.pos_L.le
    calc (1 / L) * |∫ q in (0 : ℝ)..L, δ q|
        ≤ (1 / L) * (M.elemLen iQ * |pStar|) :=
          mul_le_mul_of_nonneg_left hδ_mean_bound hL_nn
      _ = (M.elemLen iQ / L) * |pStar| := by ring
  have hδ_norm : l2NormOnZeroL L δ ≤ M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
    rw [l2NormOnZeroL_def]
    have hle1 : (∫ q in (0 : ℝ)..L, (δ q) ^ 2) ≤ M.meshSize * pStar ^ 2 :=
      hδ_l2_bound.trans (mul_le_mul_of_nonneg_right (M.elemLen_le_meshSize iQ) (sq_nonneg _))
    have hsqrt := Real.sqrt_le_sqrt hle1
    have hM : 0 ≤ M.meshSize := M.meshSize_pos.le
    have h_eq : Real.sqrt (M.meshSize * pStar ^ 2) = M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
      rw [Real.sqrt_mul hM, Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow]
    exact hsqrt.trans_eq h_eq
  have hm₀_norm : l2NormOnZeroL L (fun _ ↦ m₀) ≤ M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
    rw [l2NormOnZeroL_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.sqrt_mul M.pos_L.le, Real.sqrt_sq_eq_abs]
    have hdiv_le : M.elemLen iQ / L ≤ 1 :=
      (div_le_one M.pos_L).mpr (M.elemLen_le_meshSize iQ |>.trans M.meshSize_le_L)
    have hsqrt_le : Real.sqrt L * (M.elemLen iQ / L) ≤ M.meshSize ^ (1 / 2 : ℝ) := by
      have hdiv_nn : 0 ≤ M.elemLen iQ / L := div_nonneg (M.elemLen_pos iQ).le M.pos_L.le
      have h2 : Real.sqrt (M.elemLen iQ / L) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiv_le
      calc Real.sqrt L * (M.elemLen iQ / L)
          = Real.sqrt L * (Real.sqrt (M.elemLen iQ / L) * Real.sqrt (M.elemLen iQ / L)) := by
            rw [Real.mul_self_sqrt hdiv_nn]
        _ = Real.sqrt L * Real.sqrt (M.elemLen iQ / L) * Real.sqrt (M.elemLen iQ / L) := by
            ring
        _ ≤ Real.sqrt L * Real.sqrt (M.elemLen iQ / L) * 1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.sqrt (L * (M.elemLen iQ / L)) := by
            rw [mul_one, ← Real.sqrt_mul M.pos_L.le]
        _ = Real.sqrt (M.elemLen iQ) := by
            congr 1; exact mul_div_cancel₀ _ M.pos_L.ne'
        _ ≤ Real.sqrt M.meshSize := Real.sqrt_le_sqrt (M.elemLen_le_meshSize iQ)
        _ = M.meshSize ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow M.meshSize
    calc Real.sqrt L * |m₀|
        ≤ Real.sqrt L * ((M.elemLen iQ / L) * |pStar|) :=
          mul_le_mul_of_nonneg_left hm₀_bound (Real.sqrt_nonneg _)
      _ = (Real.sqrt L * (M.elemLen iQ / L)) * |pStar| := by ring
      _ ≤ M.meshSize ^ (1 / 2 : ℝ) * |pStar| :=
          mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
  have htri : l2NormOnZeroL L (fun q ↦ δ q - m₀) ≤
      l2NormOnZeroL L δ + l2NormOnZeroL L (fun _ ↦ m₀) := by
    refine l2NormOnZeroL_sub_le M.pos_L hδ_sq_int intervalIntegrable_const ?_
    have hprod : (fun q ↦ δ q * m₀) = fun q ↦ m₀ * δ q := by ext q; ring
    rw [hprod]
    exact hδ_int.const_mul m₀
  have hgoal : l2NormOnZeroL L (fun q ↦ φD q - u q) ≤ 2 * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
    rw [show (fun q ↦ φD q - u q) = fun q ↦ δ q - m₀ from herr_eq]
    linarith [htri, hδ_norm, hm₀_norm]
  exact hgoal

/-- Higher-degree ($k \ge 1$) $H^1$-orthogonal bubble decomposition of `cgDipoleApprox`:
$\varphi_h^{D,k} = \varphi_h^{D,1} + b + c_0$, where $b \in V_h^{(k)}$ vanishes at all mesh nodes,
is supported on $e_{i_Q}$, and satisfies
$\|b'\|_{L^2(0, L)} \le B(k) h_{i_Q}^{-1/2} |p^{\ast}|$ and
$\|b\|_{L^2(0, L)} \le B(k) h_{i_Q}^{1/2} |p^{\ast}|$. -/
private lemma dipole_bubble_l2_bound (k : ℕ) :
    ∃ B_bub > 0, ∀ {L : ℝ} {N : ℕ} (M : PeriodicMesh L N), 1 ≤ k →
      ∀ {Q : ℝ} (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ),
      l2NormOnZeroL L (fun q ↦
        cgDipoleApprox M k Q hQ hnode pStar q - exactP1DipoleSol M Q hQ hnode pStar q) ≤
        B_bub * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
  obtain ⟨B, hB_pos, hB⟩ := exists_poly_sup_le_l2_on_Icc k
  refine ⟨2 * B, by positivity, fun {L} {N} M hk {Q} hQ hnode pStar ↦ ?_⟩
  let iQ := M.elemOf hQ hnode
  let u₁ := exactP1DipoleSol M Q hQ hnode pStar
  let uk := cgDipoleApprox M k Q hQ hnode pStar
  have hu₁_mem1 : u₁ ∈ periodicCGSpace M 1 := exactP1DipoleSol_mem M Q hQ hnode pStar
  have hu₁_memk : u₁ ∈ periodicCGSpace M k := periodicCGSpace_mono M hk hu₁_mem1
  have huk_memk : uk ∈ periodicCGSpace M k := cgDipoleApprox_mem M k Q hQ hnode pStar
  have hu₁_lag1 : u₁ ∈ periodicLagrangeSpace M 1 := (mem_periodicCGSpace_iff.mp hu₁_mem1).1
  have hu₁_lagk : u₁ ∈ periodicLagrangeSpace M k := (mem_periodicCGSpace_iff.mp hu₁_memk).1
  have huk_lagk : uk ∈ periodicLagrangeSpace M k := (mem_periodicCGSpace_iff.mp huk_memk).1
  let d : ℝ → ℝ := fun q ↦ uk q - u₁ q
  have hd_mem : d ∈ periodicCGSpace M k := Submodule.sub_mem _ huk_memk hu₁_memk
  have hd_lag : d ∈ periodicLagrangeSpace M k := (mem_periodicCGSpace_iff.mp hd_mem).1
  have hd_per0L : d L = d 0 := by
    simpa using (mem_periodicLagrangeSpace_iff.mp hd_lag).2.1 0
  let p₁ : ℝ → ℝ := nodalInterpP1 M d
  have hp₁_mem1 : p₁ ∈ periodicLagrangeSpace M 1 :=
    nodalInterpP1_mem_periodicLagrangeSpace M hd_per0L
  have hp₁_memk : p₁ ∈ periodicLagrangeSpace M k := periodicLagrangeSpace_mono M hk hp₁_mem1
  let b : ℝ → ℝ := fun q ↦ d q - p₁ q
  have hb_lag : b ∈ periodicLagrangeSpace M k := Submodule.sub_mem _ hd_lag hp₁_memk
  have hb_nodes : ∀ j : Fin (N + 1), b (M.nodes j) = 0 := fun j ↦ by
    dsimp [b, p₁]
    rw [nodalInterpP1_nodes M hd_per0L j, sub_self]
  have hd_var : ∀ v_h ∈ periodicCGSpace M k,
      (∫ q in (0 : ℝ)..L, deriv d q * deriv v_h q) =
        -pStar * deriv v_h Q -
          (∫ q in (0 : ℝ)..L, deriv u₁ q * deriv v_h q) := by
    intro v_h hv_h
    have hv_lag := (mem_periodicCGSpace_iff.mp hv_h).1
    have h1 := cgDipoleApprox_variational M k Q hQ hnode pStar hv_h
    have hsub_ae : ∀ᵐ q ∂volume.restrict (Ioc 0 L),
        deriv d q * deriv v_h q = deriv uk q * deriv v_h q - deriv u₁ q * deriv v_h q := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne_nodes : ∀ᵐ q ∂volume, ∀ j : Fin (N + 1), q ≠ M.nodes j :=
        ae_all_iff.mpr fun j ↦ by simp [ae_iff]
      filter_upwards [hne_nodes] with q hq_nodes hq_ioc
      have hq_icc : q ∈ Icc 0 L := Ioc_subset_Icc_self hq_ioc
      obtain ⟨i, hi⟩ := M.exists_mem_elemIcc_of_mem_Icc hq_icc
      rw [M.elemIcc_def] at hi
      have hq_oo : q ∈ M.elemIoo i := by
        rw [M.elemIoo_def]
        exact ⟨lt_of_le_of_ne hi.1 (Ne.symm (hq_nodes i.castSucc)),
          lt_of_le_of_ne hi.2 (hq_nodes i.succ)⟩
      have hd_uk := differentiableAt_of_mem_elemIoo M k huk_lagk i hq_oo
      have hd_u1 := differentiableAt_of_mem_elemIoo M k hu₁_lagk i hq_oo
      have hd_sub : deriv d q = deriv uk q - deriv u₁ q := deriv_sub hd_uk hd_u1
      rw [hd_sub]; ring
    have hint1 : IntervalIntegrable (fun q ↦ deriv uk q * deriv v_h q) volume 0 L :=
      intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k huk_lagk hv_lag 0 L
    have hint2 : IntervalIntegrable (fun q ↦ deriv u₁ q * deriv v_h q) volume 0 L :=
      intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k hu₁_lagk hv_lag 0 L
    have hcongr : (∫ q in (0 : ℝ)..L, deriv d q * deriv v_h q) =
        ∫ q in (0 : ℝ)..L, (deriv uk q * deriv v_h q - deriv u₁ q * deriv v_h q) := by
      rw [intervalIntegral.integral_of_le M.pos_L.le, intervalIntegral.integral_of_le M.pos_L.le]
      exact integral_congr_ae hsub_ae
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2, h1]
  have hp₁_sub_ortho : (∫ q in (0 : ℝ)..L, deriv d q * deriv (subMean L p₁) q) = 0 := by
    have hsub_mem1 : subMean L p₁ ∈ periodicCGSpace M 1 := subMean_mem_periodicCGSpace M 1 hp₁_mem1
    have hsub_memk : subMean L p₁ ∈ periodicCGSpace M k := periodicCGSpace_mono M hk hsub_mem1
    rw [hd_var _ hsub_memk]
    have hu₁_eq : u₁ = cgDipoleApprox M 1 Q hQ hnode pStar :=
      (cgDipoleApprox_one_eq_exactP1DipoleSol M Q hQ hnode pStar).symm
    rw [hu₁_eq, cgDipoleApprox_variational M 1 Q hQ hnode pStar hsub_mem1, sub_self]
  have hp₁_const : ∀ q : ℝ, p₁ q = d 0 := by
    have hdp₁_sq : (∫ q in (0 : ℝ)..L, (deriv p₁ q) ^ 2) = 0 := by
      have hdw : deriv (subMean L p₁) = deriv p₁ := by
        ext q
        rw [show subMean L p₁ = fun x ↦ p₁ x - (1 / L) * ∫ s in (0 : ℝ)..L, p₁ s from
          funext (subMean_def L p₁)]
        exact deriv_sub_const _
      rw [hdw] at hp₁_sub_ortho
      have hsub_ae : ∀ᵐ q ∂volume.restrict (Ioc 0 L),
          deriv d q * deriv p₁ q = (deriv p₁ q) ^ 2 + deriv b q * deriv p₁ q := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hne_nodes : ∀ᵐ q ∂volume, ∀ j : Fin (N + 1), q ≠ M.nodes j :=
          ae_all_iff.mpr fun j ↦ by simp [ae_iff]
        filter_upwards [hne_nodes] with q hq_nodes hq_ioc
        obtain ⟨i, hi⟩ := M.exists_mem_elemIcc_of_mem_Icc (Ioc_subset_Icc_self hq_ioc)
        rw [M.elemIcc_def] at hi
        have hq_oo : q ∈ M.elemIoo i := by
          rw [M.elemIoo_def]
          exact ⟨lt_of_le_of_ne hi.1 (Ne.symm (hq_nodes i.castSucc)),
            lt_of_le_of_ne hi.2 (hq_nodes i.succ)⟩
        have hd_p1 := differentiableAt_of_mem_elemIoo M k hp₁_memk i hq_oo
        have hd_b := differentiableAt_of_mem_elemIoo M k hb_lag i hq_oo
        have hd_add : d = fun x ↦ p₁ x + b x := by ext x; dsimp [b]; ring
        have hdd : deriv d q = deriv p₁ q + deriv b q := by
          rw [hd_add]; exact deriv_add hd_p1 hd_b
        rw [hdd]; ring
      have hint_p1 : IntervalIntegrable (fun q ↦ (deriv p₁ q) ^ 2) volume 0 L := by
        have h := intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace
          M 1 hp₁_mem1 hp₁_mem1 0 L
        simpa [sq] using h
      have hint_bp1 : IntervalIntegrable (fun q ↦ deriv b q * deriv p₁ q) volume 0 L :=
        intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k hb_lag hp₁_memk 0 L
      have hcongr : (∫ q in (0 : ℝ)..L, deriv d q * deriv p₁ q) =
          ∫ q in (0 : ℝ)..L, ((deriv p₁ q) ^ 2 + deriv b q * deriv p₁ q) := by
        rw [intervalIntegral.integral_of_le M.pos_L.le, intervalIntegral.integral_of_le M.pos_L.le]
        exact integral_congr_ae hsub_ae
      have hortho : (∫ q in (0 : ℝ)..L, deriv b q * deriv p₁ q) = 0 := by
        have hcomm : (fun q ↦ deriv b q * deriv p₁ q) = fun q ↦ deriv p₁ q * deriv b q := by
          ext q; ring
        rw [hcomm]
        exact integral_deriv_mul_deriv_eq_zero_of_nodes_zero M k hp₁_mem1 hb_lag hb_nodes
      rw [hcongr, intervalIntegral.integral_add hint_p1 hint_bp1, hortho, add_zero]
        at hp₁_sub_ortho
      exact hp₁_sub_ortho
    have hsm_mem : subMean L p₁ ∈ periodicCGSpace M 1 := subMean_mem_periodicCGSpace M 1 hp₁_mem1
    have hdw : deriv (subMean L p₁) = deriv p₁ := by
      ext q
      rw [show subMean L p₁ = fun x ↦ p₁ x - (1 / L) * ∫ s in (0 : ℝ)..L, p₁ s from
        funext (subMean_def L p₁)]
      exact deriv_sub_const _
    have hdir0 : dirichletForm L (subMean L p₁) (subMean L p₁) = 0 := by
      rw [dirichletForm_def, hdw]
      simpa [sq] using hdp₁_sq
    have hzero : subMean L p₁ = 0 :=
      (dirichletForm_eq_zero_iff_of_mem_periodicCGSpace M 1 hsm_mem).mp hdir0
    have hp₁_eq_c : ∀ q : ℝ, p₁ q = p₁ 0 := fun q ↦ by
      have hq0 := congr_fun hzero q
      have h00 := congr_fun hzero 0
      simp only [Pi.zero_apply] at hq0 h00
      rw [subMean_def] at hq0 h00
      linarith
    intro q
    rw [hp₁_eq_c q, ← M.nodes_zero]
    exact (nodalInterpP1_nodes M hd_per0L 0).trans (by rw [M.nodes_zero])
  have hb_eq_sub : b = fun q ↦ d q - d 0 := by
    ext q; dsimp [b]; rw [hp₁_const q]
  have hdb_eq : deriv b = deriv d := by
    ext q; rw [hb_eq_sub]; exact deriv_sub_const _
  have hb_zero_on_ne : ∀ j : Fin N, j ≠ iQ → ∀ q ∈ M.elemIcc j, b q = 0 := by
    intro j hj
    let β := elemBubble M k b hb_lag j
    have hβ_lag : β ∈ periodicLagrangeSpace M k :=
      elemBubble_mem_periodicLagrangeSpace M k hb_lag j (hb_nodes j.castSucc) (hb_nodes j.succ)
    let ψ := subMean L β
    have hψ_mem : ψ ∈ periodicCGSpace M k := subMean_mem_periodicCGSpace M k hβ_lag
    have hdψ : deriv ψ = deriv β := by
      ext q
      rw [show ψ = fun x ↦ β x - (1 / L) * ∫ s in (0 : ℝ)..L, β s from
        funext (subMean_def L β)]
      exact deriv_sub_const _
    have hQ_oo : Q ∈ M.elemIoo iQ := M.mem_elemIoo_elemOf hQ hnode
    have hdψ_Q : deriv ψ Q = 0 := by
      rw [hdψ, deriv_eq_of_mem_elemIoo M k hβ_lag iQ hQ_oo]
      have hp0 : elemPoly M k β hβ_lag iQ = 0 := by
        refine elemPoly_eq_of_eval_eq M k β hβ_lag iQ fun q hq ↦ ?_
        rw [Polynomial.eval_zero]
        exact elemBubble_eq_zero_on_other M k hb_lag j iQ hj.symm
          (hb_nodes j.castSucc) (hb_nodes j.succ) hq
      rw [hp0, Polynomial.derivative_zero, Polynomial.eval_zero]
    have hu₁_ψ : (∫ q in (0 : ℝ)..L, deriv u₁ q * deriv ψ q) = 0 := by
      have hcomm : (fun q ↦ deriv u₁ q * deriv ψ q) = fun q ↦ deriv u₁ q * deriv β q := by
        ext q; rw [hdψ]
      rw [hcomm]
      exact integral_deriv_mul_deriv_eq_zero_of_nodes_zero M k hu₁_lag1 hβ_lag fun r ↦ by
        obtain ⟨i₀, hi₀⟩ := M.exists_mem_elemIcc_of_mem_Icc
          ⟨M.nodes_nonneg r, M.nodes_le_L r⟩
        dsimp only [β]
        by_cases hEq : i₀ = j
        · rw [hEq] at hi₀
          rw [elemBubble_eq_on_self M k hb_lag j (hb_nodes j.castSucc) (hb_nodes j.succ) hi₀,
            hb_nodes r]
        · exact elemBubble_eq_zero_on_other M k hb_lag j i₀ hEq
            (hb_nodes j.castSucc) (hb_nodes j.succ) hi₀
    have hd_ψ : (∫ q in (0 : ℝ)..L, deriv d q * deriv ψ q) = 0 := by
      rw [hd_var ψ hψ_mem, hdψ_Q, mul_zero, hu₁_ψ, sub_zero]
    rw [← hdb_eq, hdψ, integral_deriv_mul_deriv_eq_sum_elem M k hb_lag hβ_lag] at hd_ψ
    have hpoly_eq : ∀ i : Fin N,
        (∫ q in M.nodes i.castSucc..M.nodes i.succ,
          (elemPoly M k b hb_lag i).derivative.eval q *
            (elemPoly M k β hβ_lag i).derivative.eval q) =
        if i = j then
          ∫ q in M.nodes j.castSucc..M.nodes j.succ,
            ((elemPoly M k b hb_lag j).derivative.eval q) ^ 2
        else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
        have hp_eq : elemPoly M k β hβ_lag i = elemPoly M k b hb_lag i :=
          elemPoly_eq_of_eval_eq M k β hβ_lag i fun q hq ↦ by
            dsimp only [β]
            rw [elemBubble_eq_on_self M k hb_lag i (hb_nodes i.castSucc)
              (hb_nodes i.succ) hq, eval_elemPoly_eq_on_elemIcc M k b hb_lag i hq]
        rw [hp_eq]
        congr 1; ext q; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
        have hp_eq : elemPoly M k β hβ_lag i = 0 :=
          elemPoly_eq_of_eval_eq M k β hβ_lag i fun q hq ↦ by
            rw [Polynomial.eval_zero]
            exact elemBubble_eq_zero_on_other M k hb_lag j i hij
              (hb_nodes j.castSucc) (hb_nodes j.succ) hq
        rw [hp_eq, Polynomial.derivative_zero]
        simp
    simp_rw [hpoly_eq] at hd_ψ
    rw [Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ j)))] at hd_ψ
    have hpb_deriv0 : (elemPoly M k b hb_lag j).derivative = 0 := by
      have hdeg : (elemPoly M k b hb_lag j).derivative ∈ Polynomial.degreeLE ℝ k := by
        rw [Polynomial.mem_degreeLE]
        exact Polynomial.degree_derivative_le.trans
          (Polynomial.mem_degreeLE.mp (elemPoly_mem_degreeLE M k b hb_lag j))
      refine poly_eq_zero_of_eval_eq_zero_on_Icc (M.nodes_castSucc_lt_succ j) fun q hq ↦ ?_
      have hle := hB (M.nodes_castSucc_lt_succ j) hdeg q hq
      rw [hd_ψ, Real.sqrt_zero, mul_zero] at hle
      exact abs_nonpos_iff.mp hle
    have hdeg0 : (elemPoly M k b hb_lag j).natDegree = 0 :=
      Polynomial.derivative_eq_zero.mp hpb_deriv0
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    have hmem_l : M.nodes j.castSucc ∈ M.elemIcc j := by
      rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ j).le⟩
    have hc0 : c = 0 := by
      have h1 := eval_elemPoly_eq_on_elemIcc M k b hb_lag j hmem_l
      rw [hb_nodes j.castSucc, ← hc, Polynomial.eval_C] at h1
      exact h1
    intro q hq
    rw [← eval_elemPoly_eq_on_elemIcc M k b hb_lag j hq, ← hc, hc0, Polynomial.eval_C]
  have hb_h1_bound :
      (∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ,
        ((elemPoly M k b hb_lag iQ).derivative.eval q) ^ 2) ≤
      (B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * |pStar|) ^ 2 := by
    let ψ := subMean L b
    have hψ_mem : ψ ∈ periodicCGSpace M k := subMean_mem_periodicCGSpace M k hb_lag
    have hdψ : deriv ψ = deriv b := by
      ext q
      rw [show ψ = fun x ↦ b x - (1 / L) * ∫ s in (0 : ℝ)..L, b s from
        funext (subMean_def L b)]
      exact deriv_sub_const _
    have hu₁_b : (∫ q in (0 : ℝ)..L, deriv u₁ q * deriv ψ q) = 0 := by
      have hcomm : (fun q ↦ deriv u₁ q * deriv ψ q) = fun q ↦ deriv u₁ q * deriv b q := by
        ext q; rw [hdψ]
      rw [hcomm]
      exact integral_deriv_mul_deriv_eq_zero_of_nodes_zero M k hu₁_lag1 hb_lag hb_nodes
    have hLHS_eq : (∫ q in (0 : ℝ)..L, deriv d q * deriv ψ q) =
        ∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ,
          ((elemPoly M k b hb_lag iQ).derivative.eval q) ^ 2 := by
      rw [← hdb_eq, hdψ, integral_deriv_mul_deriv_eq_sum_elem M k hb_lag hb_lag]
      have hzero_off : ∀ i : Fin N, i ≠ iQ →
          (∫ q in M.nodes i.castSucc..M.nodes i.succ,
            (elemPoly M k b hb_lag i).derivative.eval q *
              (elemPoly M k b hb_lag i).derivative.eval q) = 0 := by
        intro i hi
        have hp0 : elemPoly M k b hb_lag i = 0 :=
          elemPoly_eq_of_eval_eq M k b hb_lag i fun q hq ↦ by
            rw [Polynomial.eval_zero]; exact hb_zero_on_ne i hi q hq
        rw [hp0, Polynomial.derivative_zero]
        simp
      rw [Finset.sum_eq_single iQ (fun i _ hi ↦ hzero_off i hi)
        (fun hi ↦ False.elim (hi (Finset.mem_univ iQ)))]
      congr 1; ext q; ring
    have hRHS_eq : (∫ q in (0 : ℝ)..L, deriv d q * deriv ψ q) = -pStar * deriv b Q := by
      rw [hd_var ψ hψ_mem, hu₁_b, sub_zero, hdψ]
    have hQ_oo : Q ∈ M.elemIoo iQ := M.mem_elemIoo_elemOf hQ hnode
    have hQ_cc : Q ∈ Icc (M.nodes iQ.castSucc) (M.nodes iQ.succ) := by
      rw [M.elemIoo_def] at hQ_oo
      exact ⟨hQ_oo.1.le, hQ_oo.2.le⟩
    have hdeg_pb : (elemPoly M k b hb_lag iQ).derivative ∈ Polynomial.degreeLE ℝ k := by
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_derivative_le.trans
        (Polynomial.mem_degreeLE.mp (elemPoly_mem_degreeLE M k b hb_lag iQ))
    have hinv := hB (M.nodes_castSucc_lt_succ iQ) hdeg_pb Q hQ_cc
    rw [← M.elemLen_def iQ] at hinv
    have hdb_Q : deriv b Q = (elemPoly M k b hb_lag iQ).derivative.eval Q :=
      deriv_eq_of_mem_elemIoo M k hb_lag iQ hQ_oo
    set I₂ : ℝ := ∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ,
      ((elemPoly M k b hb_lag iQ).derivative.eval q) ^ 2
    have hI₂_nn : 0 ≤ I₂ :=
      intervalIntegral.integral_nonneg (M.nodes_castSucc_lt_succ iQ).le fun _ _ ↦ sq_nonneg _
    have hI₂_eq : I₂ = -pStar * (elemPoly M k b hb_lag iQ).derivative.eval Q := by
      rw [← hLHS_eq, hRHS_eq, hdb_Q]
    have hI₂_le : I₂ ≤ |pStar| * (B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * Real.sqrt I₂) := by
      calc I₂ = |-pStar * (elemPoly M k b hb_lag iQ).derivative.eval Q| := by
            rw [← hI₂_eq, abs_of_nonneg hI₂_nn]
        _ = |pStar| * |(elemPoly M k b hb_lag iQ).derivative.eval Q| := by
            rw [abs_mul, abs_neg]
        _ ≤ |pStar| * (B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * Real.sqrt I₂) :=
            mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    by_cases hI₂0 : I₂ = 0
    · rw [hI₂0]; exact sq_nonneg _
    have hI₂_pos : 0 < Real.sqrt I₂ := Real.sqrt_pos.mpr (lt_of_le_of_ne hI₂_nn (Ne.symm hI₂0))
    have hmul : Real.sqrt I₂ * Real.sqrt I₂ ≤
        (B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * |pStar|) * Real.sqrt I₂ := by
      rw [Real.mul_self_sqrt hI₂_nn]
      linarith [hI₂_le]
    have hsqrt_le : Real.sqrt I₂ ≤ B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * |pStar| :=
      le_of_mul_le_mul_right hmul hI₂_pos
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hI₂_nn] at hsq
  have hb_pt_bound : ∀ q ∈ M.elemIcc iQ,
      |b q| ≤ Real.sqrt (M.elemLen iQ) * (B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * |pStar|) := by
    intro q hq
    rw [M.elemIcc_def] at hq
    let pb := elemPoly M k b hb_lag iQ
    have hftc : pb.eval q - pb.eval (M.nodes iQ.castSucc) =
        ∫ t in M.nodes iQ.castSucc..q, pb.derivative.eval t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ pb.hasDerivAt x)
        (pb.derivative.continuous.intervalIntegrable _ _)).symm
    have hmem_l : M.nodes iQ.castSucc ∈ M.elemIcc iQ := by
      rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ iQ).le⟩
    rw [eval_elemPoly_eq_on_elemIcc M k b hb_lag iQ (by rwa [M.elemIcc_def]),
      eval_elemPoly_eq_on_elemIcc M k b hb_lag iQ hmem_l, hb_nodes iQ.castSucc, sub_zero] at hftc
    have hcs := abs_integral_mul_le_l2 (M.nodes_castSucc_lt_succ iQ).le
      (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ |pb.derivative.eval t|)
      intervalIntegrable_const ((pb.derivative.continuous.abs.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul pb.derivative.continuous.abs).intervalIntegrable _ _)
    have hlen_sub : M.nodes iQ.succ - M.nodes iQ.castSucc = M.elemLen iQ :=
      (M.elemLen_def iQ).symm
    have hcs2 : (∫ t in M.nodes iQ.castSucc..M.nodes iQ.succ, |pb.derivative.eval t|) ≤
        Real.sqrt (M.elemLen iQ) *
          Real.sqrt (∫ t in M.nodes iQ.castSucc..M.nodes iQ.succ,
            (pb.derivative.eval t) ^ 2) := by
      have hpos_int : 0 ≤ ∫ t in M.nodes iQ.castSucc..M.nodes iQ.succ, |pb.derivative.eval t| :=
        intervalIntegral.integral_nonneg (M.nodes_castSucc_lt_succ iQ).le fun _ _ ↦ abs_nonneg _
      rw [← hlen_sub]
      simpa [one_mul, sq_abs, abs_of_nonneg hpos_int] using hcs
    have hmono_int : |b q| ≤
        ∫ t in M.nodes iQ.castSucc..M.nodes iQ.succ, |pb.derivative.eval t| := by
      rw [hftc]
      calc |∫ t in M.nodes iQ.castSucc..q, pb.derivative.eval t|
          ≤ ∫ t in M.nodes iQ.castSucc..q, |pb.derivative.eval t| :=
            intervalIntegral.abs_integral_le_integral_abs hq.1
        _ ≤ ∫ t in M.nodes iQ.castSucc..M.nodes iQ.succ, |pb.derivative.eval t| :=
            intervalIntegral.integral_mono_interval le_rfl hq.1 hq.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (pb.derivative.continuous.abs.intervalIntegrable _ _)
    have hsqrt_I2 : Real.sqrt (∫ t in M.nodes iQ.castSucc..M.nodes iQ.succ,
        (pb.derivative.eval t) ^ 2) ≤ B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * |pStar| := by
      have hnn : 0 ≤ B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * |pStar| :=
        mul_nonneg (mul_nonneg hB_pos.le (Real.rpow_nonneg (M.elemLen_pos iQ).le _))
          (abs_nonneg _)
      exact Real.sqrt_le_iff.mpr ⟨hnn, hb_h1_bound⟩
    exact hmono_int.trans (hcs2.trans (mul_le_mul_of_nonneg_left hsqrt_I2 (Real.sqrt_nonneg _)))
  have hb_simp : Real.sqrt (M.elemLen iQ) * (B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * |pStar|) =
      B * |pStar| := by
    have hpos := M.elemLen_pos iQ
    have h1 : Real.sqrt (M.elemLen iQ) * M.elemLen iQ ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
      norm_num
    calc Real.sqrt (M.elemLen iQ) * (B * M.elemLen iQ ^ (-(1 / 2 : ℝ)) * |pStar|)
        = B * (Real.sqrt (M.elemLen iQ) * M.elemLen iQ ^ (-(1 / 2 : ℝ))) * |pStar| := by ring
      _ = B * 1 * |pStar| := by rw [h1]
      _ = B * |pStar| := by ring
  have hb_cont : Continuous b := (mem_periodicLagrangeSpace_iff.mp hb_lag).1
  have hb_l2 : l2NormOnZeroL L b ≤ B * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
    rw [l2NormOnZeroL_def,
      M.integral_zero_to_L_eq_sum_elem (g := fun q ↦ (b q) ^ 2)
        ((hb_cont.pow 2).intervalIntegrable 0 L)]
    have hzero_off : ∀ i : Fin N, i ≠ iQ →
        ∫ q in M.nodes i.castSucc..M.nodes i.succ, (b q) ^ 2 = 0 := by
      intro i hi
      have hcongr : (∫ q in M.nodes i.castSucc..M.nodes i.succ, (b q) ^ 2) =
          ∫ _q in M.nodes i.castSucc..M.nodes i.succ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun q hq ↦ ?_
        rw [uIcc_of_le (M.nodes_castSucc_lt_succ i).le] at hq
        rw [hb_zero_on_ne i hi q (by rwa [M.elemIcc_def]), zero_pow two_ne_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [Finset.sum_eq_single iQ (fun i _ hi ↦ hzero_off i hi)
      (fun hi ↦ False.elim (hi (Finset.mem_univ iQ)))]
    have hmono : (∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, (b q) ^ 2) ≤
        M.elemLen iQ * (B * |pStar|) ^ 2 := by
      have h2 := intervalIntegral.integral_mono_on (M.nodes_castSucc_lt_succ iQ).le
        ((hb_cont.pow 2).intervalIntegrable _ _) (intervalIntegrable_const (μ := volume))
        fun q hq ↦ by
          have hle := (hb_pt_bound q (by rwa [M.elemIcc_def])).trans_eq hb_simp
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
          simpa [sq_abs] using hsq
      simpa [intervalIntegral.integral_const, smul_eq_mul, ← M.elemLen_def iQ] using h2
    have hle_mesh : (∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, (b q) ^ 2) ≤
        M.meshSize * (B * |pStar|) ^ 2 :=
      hmono.trans (mul_le_mul_of_nonneg_right (M.elemLen_le_meshSize iQ) (sq_nonneg _))
    have hsqrt := Real.sqrt_le_sqrt hle_mesh
    have hM : 0 ≤ M.meshSize := M.meshSize_pos.le
    have h_eq : Real.sqrt (M.meshSize * (B * |pStar|) ^ 2) =
        B * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
      rw [Real.sqrt_mul hM, Real.sqrt_sq (mul_nonneg hB_pos.le (abs_nonneg _)),
        Real.sqrt_eq_rpow]
      ring
    exact hsqrt.trans_eq h_eq
  have hd_eq_subMean : d = fun q ↦ b q - (1 / L) * ∫ s in (0 : ℝ)..L, b s := by
    have hd_mean : ∫ s in (0 : ℝ)..L, d s = 0 := (mem_periodicCGSpace_iff.mp hd_mem).2
    have hb_mean : ∫ s in (0 : ℝ)..L, b s = -(L * d 0) := by
      have hsub_b : (fun s ↦ b s) = fun s ↦ d s - d 0 := hb_eq_sub
      rw [hsub_b, intervalIntegral.integral_sub
        ((mem_periodicLagrangeSpace_iff.mp hd_lag).1.intervalIntegrable 0 L)
        intervalIntegrable_const, hd_mean, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        zero_sub]
    ext q
    have h1 := congr_fun hb_eq_sub q
    rw [hb_mean]
    field_simp [M.pos_L.ne']
    linarith [h1]
  have hd0_bound : |(1 / L) * ∫ s in (0 : ℝ)..L, b s| ≤
      (M.elemLen iQ / L) * (B * |pStar|) := by
    rw [abs_mul, abs_div, abs_one, abs_of_pos M.pos_L, M.integral_zero_to_L_eq_sum_elem
      (hb_cont.intervalIntegrable 0 L)]
    have hzero_off : ∀ i : Fin N, i ≠ iQ → ∫ q in M.nodes i.castSucc..M.nodes i.succ, b q = 0 := by
      intro i hi
      have hcongr : (∫ q in M.nodes i.castSucc..M.nodes i.succ, b q) =
          ∫ _q in M.nodes i.castSucc..M.nodes i.succ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun q hq ↦ ?_
        rw [uIcc_of_le (M.nodes_castSucc_lt_succ i).le] at hq
        exact hb_zero_on_ne i hi q (by rwa [M.elemIcc_def])
      rw [hcongr, intervalIntegral.integral_zero]
    rw [Finset.sum_eq_single iQ (fun i _ hi ↦ hzero_off i hi)
      (fun hi ↦ False.elim (hi (Finset.mem_univ iQ)))]
    have hmono : |∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, b q| ≤
        M.elemLen iQ * (B * |pStar|) := by
      calc |∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, b q|
          ≤ ∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, |b q| :=
            intervalIntegral.abs_integral_le_integral_abs (M.nodes_castSucc_lt_succ iQ).le
        _ ≤ ∫ _q in M.nodes iQ.castSucc..M.nodes iQ.succ, (B * |pStar|) :=
            intervalIntegral.integral_mono_on (M.nodes_castSucc_lt_succ iQ).le
              (hb_cont.abs.intervalIntegrable _ _) intervalIntegrable_const fun q hq ↦
              (hb_pt_bound q (by rwa [M.elemIcc_def])).trans_eq hb_simp
        _ = M.elemLen iQ * (B * |pStar|) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, ← M.elemLen_def iQ]
    have hL_nn : (0 : ℝ) ≤ 1 / L := div_nonneg zero_le_one M.pos_L.le
    calc (1 / L) * |∫ q in M.nodes iQ.castSucc..M.nodes iQ.succ, b q|
        ≤ (1 / L) * (M.elemLen iQ * (B * |pStar|)) :=
          mul_le_mul_of_nonneg_left hmono hL_nn
      _ = (M.elemLen iQ / L) * (B * |pStar|) := by ring
  set c₀ : ℝ := (1 / L) * ∫ s in (0 : ℝ)..L, b s
  have hc₀_l2 : l2NormOnZeroL L (fun _ ↦ c₀) ≤ B * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
    rw [l2NormOnZeroL_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.sqrt_mul M.pos_L.le, Real.sqrt_sq_eq_abs]
    have hdiv_le : M.elemLen iQ / L ≤ 1 :=
      (div_le_one M.pos_L).mpr (M.elemLen_le_meshSize iQ |>.trans M.meshSize_le_L)
    have hsqrt_le : Real.sqrt L * (M.elemLen iQ / L) ≤ M.meshSize ^ (1 / 2 : ℝ) := by
      have hdiv_nn : 0 ≤ M.elemLen iQ / L := div_nonneg (M.elemLen_pos iQ).le M.pos_L.le
      have h2 : Real.sqrt (M.elemLen iQ / L) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiv_le
      calc Real.sqrt L * (M.elemLen iQ / L)
          = Real.sqrt L * (Real.sqrt (M.elemLen iQ / L) * Real.sqrt (M.elemLen iQ / L)) := by
            rw [Real.mul_self_sqrt hdiv_nn]
        _ = Real.sqrt L * Real.sqrt (M.elemLen iQ / L) * Real.sqrt (M.elemLen iQ / L) := by
            ring
        _ ≤ Real.sqrt L * Real.sqrt (M.elemLen iQ / L) * 1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.sqrt (L * (M.elemLen iQ / L)) := by
            rw [mul_one, ← Real.sqrt_mul M.pos_L.le]
        _ = Real.sqrt (M.elemLen iQ) := by
            congr 1; exact mul_div_cancel₀ _ M.pos_L.ne'
        _ ≤ Real.sqrt M.meshSize := Real.sqrt_le_sqrt (M.elemLen_le_meshSize iQ)
        _ = M.meshSize ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow M.meshSize
    calc Real.sqrt L * |c₀|
        ≤ Real.sqrt L * ((M.elemLen iQ / L) * (B * |pStar|)) :=
          mul_le_mul_of_nonneg_left hd0_bound (Real.sqrt_nonneg _)
      _ = B * (Real.sqrt L * (M.elemLen iQ / L)) * |pStar| := by ring
      _ ≤ B * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hB_pos.le)
            (abs_nonneg _)
  have htri : l2NormOnZeroL L d ≤ l2NormOnZeroL L b + l2NormOnZeroL L (fun _ ↦ c₀) := by
    rw [hd_eq_subMean]
    exact l2NormOnZeroL_sub_le M.pos_L ((hb_cont.pow 2).intervalIntegrable 0 L)
      intervalIntegrable_const ((hb_cont.mul continuous_const).intervalIntegrable 0 L)
  calc l2NormOnZeroL L d
      ≤ l2NormOnZeroL L b + l2NormOnZeroL L (fun _ ↦ c₀) := htri
    _ ≤ B * M.meshSize ^ (1 / 2 : ℝ) * |pStar| + B * M.meshSize ^ (1 / 2 : ℝ) * |pStar| :=
        add_le_add hb_l2 hc₀_l2
    _ = 2 * B * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by ring

/-- **Dipole $L^2$ convergence bound** for arbitrary polynomial degree $k \ge 1$:
for every periodic mesh $M$ and non-nodal particle $Q \in [0, L)$,
$\|\varphi_D - \varphi_h^{D,k}\|_{L^2(0, L)} \le C_D(k)\,h^{1/2}\,|p^{\ast}|$. -/
theorem dipole_l2_error_le (k : ℕ) :
    ∃ C_D > 0, ∀ {L : ℝ} {N : ℕ} (M : PeriodicMesh L N), 1 ≤ k →
      ∀ {Q : ℝ} (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ),
      l2NormOnZeroL L (fun q ↦
        dipolePotential L Q pStar q - cgDipoleApprox M k Q hQ hnode pStar q) ≤
        C_D * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
  obtain ⟨B_bub, hB_pos, hB⟩ := dipole_bubble_l2_bound k
  refine ⟨2 + B_bub, by linarith, fun {L} {N} M hk {Q} hQ hnode pStar ↦ ?_⟩
  let φD := dipolePotential L Q pStar
  let u₁ := exactP1DipoleSol M Q hQ hnode pStar
  let uk := cgDipoleApprox M k Q hQ hnode pStar
  have hu₁_lag : u₁ ∈ periodicLagrangeSpace M 1 :=
    (mem_periodicCGSpace_iff.mp (exactP1DipoleSol_mem M Q hQ hnode pStar)).1
  have huk_lag : uk ∈ periodicLagrangeSpace M k :=
    (mem_periodicCGSpace_iff.mp (cgDipoleApprox_mem M k Q hQ hnode pStar)).1
  have hu₁_cont : Continuous u₁ := (mem_periodicLagrangeSpace_iff.mp hu₁_lag).1
  have huk_cont : Continuous uk := (mem_periodicLagrangeSpace_iff.mp huk_lag).1
  have hφ_m2 : MemLp φD 2 (volume.restrict (Ioc 0 L)) :=
    memLp_two_dipolePotential M.pos_L Q pStar
  have hu₁_m2 : MemLp u₁ 2 (volume.restrict (Ioc 0 L)) :=
    memLp_of_mem_periodicLagrangeSpace M 1 hu₁_lag 2
  have huk_m2 : MemLp uk 2 (volume.restrict (Ioc 0 L)) :=
    memLp_of_mem_periodicLagrangeSpace M k huk_lag 2
  have h1_sq : IntervalIntegrable (fun q ↦ (φD q - u₁ q) ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.pos_L.le]
    exact (hφ_m2.sub hu₁_m2).integrable_sq
  have h2_sq : IntervalIntegrable (fun q ↦ (uk q - u₁ q) ^ 2) volume 0 L :=
    (((huk_cont.sub hu₁_cont).pow 2).intervalIntegrable 0 L)
  have h12 : IntervalIntegrable (fun q ↦ (φD q - u₁ q) * (uk q - u₁ q)) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.pos_L.le]
    exact (hφ_m2.sub hu₁_m2).integrable_mul (huk_m2.sub hu₁_m2)
  have hsub_eq : (fun q ↦ φD q - uk q) = fun q ↦ (φD q - u₁ q) - (uk q - u₁ q) := by
    ext q; ring
  rw [hsub_eq]
  have htri := l2NormOnZeroL_sub_le M.pos_L h1_sq h2_sq h12
  change l2NormOnZeroL L (fun q ↦ (φD q - u₁ q) - (uk q - u₁ q)) ≤
      l2NormOnZeroL L (fun q ↦ φD q - u₁ q) + l2NormOnZeroL L (fun q ↦ uk q - u₁ q) at htri
  have hb1 := p1_dipole_l2_error_le M hQ hnode pStar
  have hbk := hB M hk hQ hnode pStar
  calc l2NormOnZeroL L (fun q ↦ (φD q - u₁ q) - (uk q - u₁ q))
      ≤ l2NormOnZeroL L (fun q ↦ φD q - u₁ q) + l2NormOnZeroL L (fun q ↦ uk q - u₁ q) := htri
    _ ≤ 2 * M.meshSize ^ (1 / 2 : ℝ) * |pStar| +
        B_bub * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := add_le_add hb1 hbk
    _ = (2 + B_bub) * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by ring

end Papers.arxiv_2605_21794
