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

public import Papers.arxiv_2605_21794.PeriodicMeshPoly
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Continuous Galerkin Spaces and Discrete Solvability

This module formalizes under standard Lean axioms the continuous periodic Lagrange space of
arbitrary polynomial degree $k \ge 1$ and its zero-mean gauge subspace $V_h^{(k)}$, elementwise
polynomial extraction, nodal $P_1$ interpolants, element bubbles, piecewise-$C^1$ calculus,
Poincaré–Wirtinger coercivity, and discrete Galerkin existence, uniqueness, and multi-particle
superposition from `arXiv:2605.21794v1`.

## Main declarations

- `Papers.arxiv_2605_21794.periodicLagrangeSpace`, `Papers.arxiv_2605_21794.periodicCGSpace`:
  periodic $C^0$ Lagrange space and zero-mean subspace $V_h^{(k)}$.
- `Papers.arxiv_2605_21794.elemPoly`, `Papers.arxiv_2605_21794.nodalInterpP1`,
  `Papers.arxiv_2605_21794.elemBubble`: unique element polynomials, nodal $P_1$ interpolant,
  element bubbles, finite-dimensionality, off-node differentiability, and piecewise-$C^1$
  fundamental theorem of calculus.
- `Papers.arxiv_2605_21794.dirichletForm`, `Papers.arxiv_2605_21794.cgMonopoleApprox`,
  `Papers.arxiv_2605_21794.cgDipoleApprox`, `Papers.arxiv_2605_21794.cgSingleSourceApprox`,
  `Papers.arxiv_2605_21794.cgMultiParticleApprox`: Dirichlet bilinear form, positive-definiteness
  and Poincaré–Wirtinger inequality on $V_h^{(k)}$, and unique discrete Galerkin solutions with
  monopole-dipole and multi-particle linearity.

## Source correspondence

- `main.tex`, Section 5:
  `\label{eq:galerkin}`, `\label{eq:rhs-assembly}` — formalized via
  `periodicCGSpace`, `dirichletForm`, `IsCGMultiParticleSol`, `cgMultiParticleApprox`, and
  `existsUnique_cgMultiParticleSol`.
- `numerical-analysis.tex`, Section 6:
  single-source specialization of `\label{eq:galerkin}` and monopole-dipole decomposition —
  formalized via `IsCGSingleSourceSol`, `cgSingleSourceApprox`, `cgMonopoleApprox`,
  `cgDipoleApprox`, and `cgSingleSourceApprox_eq_add`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_21794

open Filter MeasureTheory Set
open scoped ENNReal NNReal Polynomial Topology

/-! ### Periodic Lagrange space and zero-mean continuous Galerkin space $V_h^{(k)}$ -/

/-- Unconstrained $L$-periodic $C^0$ Lagrange finite element space of degree $k$ on a periodic
mesh $M$. -/
noncomputable def periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    Submodule ℝ (ℝ → ℝ) where
  carrier := {v : ℝ → ℝ |
    Continuous v ∧ Function.Periodic v L ∧
      ∀ i : Fin N, ∃ p ∈ Polynomial.degreeLE ℝ k, ∀ q ∈ M.elemIcc i, v q = p.eval q}
  zero_mem' := ⟨continuous_const, fun _ ↦ rfl, fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ by simp⟩⟩
  add_mem' := by
    rintro v₁ v₂ ⟨hc₁, hp₁, he₁⟩ ⟨hc₂, hp₂, he₂⟩
    refine ⟨hc₁.add hc₂, hp₁.add hp₂, fun i ↦ ?_⟩
    obtain ⟨p₁, hd₁, h₁⟩ := he₁ i
    obtain ⟨p₂, hd₂, h₂⟩ := he₂ i
    exact ⟨p₁ + p₂, Submodule.add_mem _ hd₁ hd₂, fun q hq ↦ by
      simp [h₁ q hq, h₂ q hq]⟩
  smul_mem' := by
    rintro c v ⟨hc, hp, he⟩
    refine ⟨continuous_const.mul hc, fun q ↦ by simp [hp q], fun i ↦ ?_⟩
    obtain ⟨p, hd, h⟩ := he i
    exact ⟨c • p, Submodule.smul_mem _ c hd, fun q hq ↦ by simp [h q hq]⟩

@[simp, grind =]
theorem mem_periodicLagrangeSpace_iff {L : ℝ} {N : ℕ} {M : PeriodicMesh L N} {k : ℕ}
    {v : ℝ → ℝ} :
    v ∈ periodicLagrangeSpace M k ↔
      Continuous v ∧ Function.Periodic v L ∧
        ∀ i : Fin N, ∃ p ∈ Polynomial.degreeLE ℝ k, ∀ q ∈ M.elemIcc i, v q = p.eval q := Iff.rfl

theorem periodicLagrangeSpace_mono {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : periodicLagrangeSpace M k₁ ≤ periodicLagrangeSpace M k₂ := by
  intro v ⟨hc, hp, he⟩
  refine ⟨hc, hp, fun i ↦ ?_⟩
  obtain ⟨p, hdeg, hval⟩ := he i
  exact ⟨p, Polynomial.degreeLE_mono (WithBot.coe_le_coe.mpr hk) hdeg, hval⟩

theorem const_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (c : ℝ) :
    (fun _ ↦ c) ∈ periodicLagrangeSpace M k := by
  refine ⟨continuous_const, fun _ ↦ rfl, fun _ ↦ ⟨Polynomial.C c, ?_, fun _ _ ↦ by simp⟩⟩
  rw [Polynomial.mem_degreeLE]
  exact Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le k))

/-- Unique polynomial representing $v \in \mathrm{periodicLagrangeSpace}\ M\ k$ on element $e_i$. -/
noncomputable def elemPoly {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (v : ℝ → ℝ)
    (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) : Polynomial ℝ :=
  (hv.2.2 i).choose

theorem elemPoly_mem_degreeLE {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (v : ℝ → ℝ)
    (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) :
    elemPoly M k v hv i ∈ Polynomial.degreeLE ℝ k :=
  (hv.2.2 i).choose_spec.1

theorem eval_elemPoly_eq_on_elemIcc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (v : ℝ → ℝ)
    (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) {q : ℝ} (hq : q ∈ M.elemIcc i) :
    (elemPoly M k v hv i).eval q = v q :=
  ((hv.2.2 i).choose_spec.2 q hq).symm

theorem elemPoly_eq_of_eval_eq {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (v : ℝ → ℝ)
    (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) {p : Polynomial ℝ}
    (hp : ∀ q ∈ M.elemIcc i, v q = p.eval q) :
    elemPoly M k v hv i = p :=
  poly_eq_of_eval_eq_on_Icc (M.nodes_castSucc_lt_succ i) fun q hq ↦ by
    have hmem : q ∈ M.elemIcc i := by rwa [M.elemIcc_def]
    rw [eval_elemPoly_eq_on_elemIcc M k v hv i hmem, hp q hmem]

@[simp]
theorem elemPoly_zero {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (i : Fin N) :
    elemPoly M k 0 (Submodule.zero_mem _) i = 0 :=
  elemPoly_eq_of_eval_eq M k 0 _ i fun _ _ ↦ by simp

theorem elemPoly_add {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {u v : ℝ → ℝ}
    (hu : u ∈ periodicLagrangeSpace M k) (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) :
    elemPoly M k (u + v) (Submodule.add_mem _ hu hv) i =
      elemPoly M k u hu i + elemPoly M k v hv i :=
  elemPoly_eq_of_eval_eq M k (u + v) _ i fun q hq ↦ by
    simp [eval_elemPoly_eq_on_elemIcc M k u hu i hq, eval_elemPoly_eq_on_elemIcc M k v hv i hq]

theorem elemPoly_smul {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (c : ℝ) {v : ℝ → ℝ}
    (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) :
    elemPoly M k (c • v) (Submodule.smul_mem _ c hv) i = c • elemPoly M k v hv i :=
  elemPoly_eq_of_eval_eq M k (c • v) _ i fun q hq ↦ by
    simp [eval_elemPoly_eq_on_elemIcc M k v hv i hq]

theorem elemPoly_sub {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {u v : ℝ → ℝ}
    (hu : u ∈ periodicLagrangeSpace M k) (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) :
    elemPoly M k (u - v) (Submodule.sub_mem _ hu hv) i =
      elemPoly M k u hu i - elemPoly M k v hv i :=
  elemPoly_eq_of_eval_eq M k (u - v) _ i fun q hq ↦ by
    simp [eval_elemPoly_eq_on_elemIcc M k u hu i hq, eval_elemPoly_eq_on_elemIcc M k v hv i hq]

theorem elemPoly_const {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (c : ℝ) (i : Fin N) :
    elemPoly M k (fun _ ↦ c) (const_mem_periodicLagrangeSpace M k c) i = Polynomial.C c :=
  elemPoly_eq_of_eval_eq M k (fun _ ↦ c) _ i fun _ _ ↦ by simp

/-- Bundled elementwise polynomial extraction map into $\prod_{i=0}^{N-1} \mathbb{P}_k$. -/
noncomputable def elemPolyLM {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    periodicLagrangeSpace M k →ₗ[ℝ] (Fin N → Polynomial.degreeLE ℝ k) where
  toFun v i := ⟨elemPoly M k v.1 v.2 i, elemPoly_mem_degreeLE M k v.1 v.2 i⟩
  map_add' u v := by ext i; simp [elemPoly_add]
  map_smul' c v := by ext i; simp [elemPoly_smul]

theorem elemPolyLM_injective {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    Function.Injective (elemPolyLM M k) := by
  intro u v huv
  ext x
  have h0L : ∀ q ∈ Icc 0 L, u.1 q = v.1 q := by
    intro q hq
    obtain ⟨i, hi⟩ := M.exists_mem_elemIcc_of_mem_Icc hq
    have hpi : elemPoly M k u.1 u.2 i = elemPoly M k v.1 v.2 i :=
      congrArg Subtype.val (congrFun huv i)
    rw [← eval_elemPoly_eq_on_elemIcc M k u.1 u.2 i hi,
      ← eval_elemPoly_eq_on_elemIcc M k v.1 v.2 i hi, hpi]
  let m : ℤ := ⌊x / L⌋
  have hx_mem : x - m * L ∈ Icc 0 L := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x / L)) M.pos_L.le
    have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / L)) M.pos_L
    rw [div_mul_cancel₀ _ M.pos_L.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  rw [← u.2.2.1.sub_int_mul_eq m, ← v.2.2.1.sub_int_mul_eq m]
  exact h0L _ hx_mem

/-- General piecewise-polynomial periodic constructor: any family of element polynomials
`P : Fin N → Polynomial ℝ` of degree $\le k$ matching at interior nodes and across the periodic
endpoints $0, L$ defines a function in `periodicLagrangeSpace M k`. -/
noncomputable def mkPeriodicLagrange {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (P : Fin N → Polynomial ℝ) (q : ℝ) : ℝ :=
  let y : ℝ := q - ⌊q / L⌋ * L
  if hy : y ∈ Ico 0 L then
    (P (M.existsUnique_mem_Ico hy).choose).eval y
  else
    0

theorem mkPeriodicLagrange_periodic {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (P : Fin N → Polynomial ℝ) :
    Function.Periodic (mkPeriodicLagrange M P) L := by
  intro q
  dsimp only [mkPeriodicLagrange]
  have harg : (q + L) / L = q / L + 1 := by field_simp [M.pos_L.ne']
  have hshift : (q + L) - ⌊(q + L) / L⌋ * L = q - ⌊q / L⌋ * L := by
    rw [harg, Int.floor_add_one]
    push_cast; ring
  simp only [hshift]

theorem mkPeriodicLagrange_eq_on_elemIcc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (P : Fin N → Polynomial ℝ)
    (hint_match : ∀ i j : Fin N, i.1 + 1 = j.1 →
      (P i).eval (M.nodes i.succ) = (P j).eval (M.nodes j.castSucc))
    (hper_match : (P ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩).eval L =
      (P ⟨0, M.one_le_N⟩).eval 0)
    (i : Fin N) {q : ℝ} (hq : q ∈ M.elemIcc i) :
    mkPeriodicLagrange M P q = (P i).eval q := by
  have hq0L : q ∈ Icc 0 L := M.elemIcc_subset_Icc i hq
  rw [M.elemIcc_def] at hq
  rcases eq_or_lt_of_le hq.2 with rfl | hlt
  · by_cases hlast : i.1 + 1 = N
    · have hi_eq : i = ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩ := by
        ext; change i.1 = N - 1; omega
      have hsucc : i.succ = Fin.last N := by ext; simp [hlast]
      rw [hsucc, M.nodes_last, hi_eq, hper_match]
      have hper0 := mkPeriodicLagrange_periodic M P 0
      rw [zero_add] at hper0
      rw [hper0]
      dsimp only [mkPeriodicLagrange]
      have hfl0 : (⌊(0 : ℝ) / L⌋ : ℤ) = 0 := by simp
      simp only [hfl0, Int.cast_zero, zero_mul, sub_zero]
      have h0_Ico : (0 : ℝ) ∈ Ico 0 L := ⟨le_rfl, M.pos_L⟩
      split_ifs
      have hchoose : (M.existsUnique_mem_Ico h0_Ico).choose = ⟨0, M.one_le_N⟩ := by
        symm
        refine (M.existsUnique_mem_Ico h0_Ico).choose_spec.2 ⟨0, M.one_le_N⟩ ?_
        have hcast0 : (⟨0, M.one_le_N⟩ : Fin N).castSucc = 0 := rfl
        change (0 : ℝ) ∈ Ico (M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc)
          (M.nodes (⟨0, M.one_le_N⟩ : Fin N).succ)
        rw [hcast0, M.nodes_zero]
        exact ⟨le_rfl, M.nodes_zero ▸ M.nodes_castSucc_lt_succ ⟨0, M.one_le_N⟩⟩
      rw [hchoose]
    · have hij_lt : i.1 + 1 < N := Nat.lt_of_le_of_ne i.2 hlast
      let j : Fin N := ⟨i.1 + 1, hij_lt⟩
      have hnodes_eq : M.nodes i.succ = M.nodes j.castSucc := by congr 1
      have hj_Ico : M.nodes j.castSucc ∈ Ico 0 L :=
        ⟨M.nodes_nonneg _, (M.nodes_castSucc_lt_succ j).trans_le (M.nodes_le_L _)⟩
      have hfl : (⌊M.nodes j.castSucc / L⌋ : ℤ) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨div_nonneg hj_Ico.1 M.pos_L.le,
          (div_lt_one M.pos_L).mpr hj_Ico.2⟩
      rw [hint_match i j rfl, hnodes_eq]
      dsimp only [mkPeriodicLagrange]
      simp only [hfl, Int.cast_zero, zero_mul, sub_zero]
      split_ifs
      have hchoose : (M.existsUnique_mem_Ico hj_Ico).choose = j :=
        ((M.existsUnique_mem_Ico hj_Ico).choose_spec.2 j
          ⟨le_rfl, M.nodes_castSucc_lt_succ j⟩).symm
      rw [hchoose]
  · have hq_Ico : q ∈ Ico 0 L := ⟨hq0L.1, hlt.trans_le (M.nodes_le_L i.succ)⟩
    have hfl : (⌊q / L⌋ : ℤ) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg hq_Ico.1 M.pos_L.le, (div_lt_one M.pos_L).mpr hq_Ico.2⟩
    dsimp only [mkPeriodicLagrange]
    simp only [hfl, Int.cast_zero, zero_mul, sub_zero]
    split_ifs
    have hchoose : (M.existsUnique_mem_Ico hq_Ico).choose = i :=
      ((M.existsUnique_mem_Ico hq_Ico).choose_spec.2 i ⟨hq.1, hlt⟩).symm
    rw [hchoose]

theorem mkPeriodicLagrange_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (P : Fin N → Polynomial ℝ) (hdeg : ∀ i : Fin N, P i ∈ Polynomial.degreeLE ℝ k)
    (hint_match : ∀ i j : Fin N, i.1 + 1 = j.1 →
      (P i).eval (M.nodes i.succ) = (P j).eval (M.nodes j.castSucc))
    (hper_match : (P ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩).eval L =
      (P ⟨0, M.one_le_N⟩).eval 0) :
    mkPeriodicLagrange M P ∈ periodicLagrangeSpace M k := by
  set v := mkPeriodicLagrange M P
  have hv_per : Function.Periodic v L := mkPeriodicLagrange_periodic M P
  have hv_elem : ∀ i : Fin N, ∀ q ∈ M.elemIcc i, v q = (P i).eval q :=
    mkPeriodicLagrange_eq_on_elemIcc M P hint_match hper_match
  have hv_cont_Icc : ContinuousOn v (Icc 0 L) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
    intro F hF
    have hEq : (Icc 0 L).domRestrict v ⁻¹' F =
        ⋃ i : Fin N, {x : Icc 0 L | x.1 ∈ M.elemIcc i ∧ (P i).eval x.1 ∈ F} := by
      ext x
      simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hxF
        obtain ⟨i, hi⟩ := M.exists_mem_elemIcc_of_mem_Icc x.2
        exact ⟨i, hi, by rwa [← hv_elem i x.1 hi]⟩
      · rintro ⟨i, hi, hPi⟩
        rwa [hv_elem i x.1 hi]
    rw [hEq]
    refine isClosed_iUnion_of_finite fun i ↦ ?_
    have hcl_elem : IsClosed (M.elemIcc i) := by rw [M.elemIcc_def]; exact isClosed_Icc
    exact (hcl_elem.preimage continuous_subtype_val).inter
      (hF.preimage ((P i).continuous.comp continuous_subtype_val))
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro x
    let m : ℤ := ⌊x / L⌋
    have hx_lo : (m : ℝ) * L ≤ x := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x / L)) M.pos_L.le
      rwa [div_mul_cancel₀ _ M.pos_L.ne'] at h1
    have hx_hi : x < ((m + 1 : ℤ) : ℝ) * L := by
      have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / L)) M.pos_L
      rw [div_mul_cancel₀ _ M.pos_L.ne'] at h1
      exact_mod_cast h1
    let A : Set ℝ := Icc (((m - 1 : ℤ) : ℝ) * L) ((m : ℝ) * L)
    let B : Set ℝ := Icc ((m : ℝ) * L) (((m + 1 : ℤ) : ℝ) * L)
    have hcontA : ContinuousOn v A := by
      have heqA : EqOn v (fun y ↦ v (y - ((m - 1 : ℤ) : ℝ) * L)) A :=
        fun y _ ↦ (hv_per.sub_int_mul_eq (m - 1)).symm
      refine ContinuousOn.congr ?_ heqA
      refine hv_cont_Icc.comp (continuousOn_id.sub continuousOn_const) fun y hy ↦ ?_
      exact ⟨by linarith [hy.1], by push_cast; linarith [hy.2]⟩
    have hcontB : ContinuousOn v B := by
      have heqB : EqOn v (fun y ↦ v (y - (m : ℝ) * L)) B :=
        fun y _ ↦ (hv_per.sub_int_mul_eq m).symm
      refine ContinuousOn.congr ?_ heqB
      refine hv_cont_Icc.comp (continuousOn_id.sub continuousOn_const) fun y hy ↦ ?_
      have h2 : y ≤ ((m : ℝ) + 1) * L := by exact_mod_cast hy.2
      exact ⟨by linarith [hy.1], by linarith⟩
    have hAB_eq : A ∪ B = Icc (((m - 1 : ℤ) : ℝ) * L) (((m + 1 : ℤ) : ℝ) * L) :=
      Icc_union_Icc_eq_Icc (by push_cast; linarith [M.pos_L]) (by push_cast; linarith [M.pos_L])
    have hcont_union : ContinuousOn v (Icc (((m - 1 : ℤ) : ℝ) * L) (((m + 1 : ℤ) : ℝ) * L)) := by
      rw [← hAB_eq, continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
      intro F hF
      have hdecomp : (A ∪ B).domRestrict v ⁻¹' F =
          {y : ↑(A ∪ B) | y.1 ∈ A ∧ v y.1 ∈ F} ∪ {y : ↑(A ∪ B) | y.1 ∈ B ∧ v y.1 ∈ F} := by
        ext y
        simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_union, Set.mem_ofPred_eq]
        rcases y.2 with hyA | hyB
        · exact ⟨fun h ↦ Or.inl ⟨hyA, h⟩, fun h ↦ h.elim (fun hA ↦ hA.2) (fun hB ↦ hB.2)⟩
        · exact ⟨fun h ↦ Or.inr ⟨hyB, h⟩, fun h ↦ h.elim (fun hA ↦ hA.2) (fun hB ↦ hB.2)⟩
      rw [hdecomp]
      have hclA : IsClosed {y : ↑(A ∪ B) | y.1 ∈ A ∧ v y.1 ∈ F} := by
        obtain ⟨CA, hCA_cl, hCA_eq⟩ := continuousOn_iff_isClosed.mp hcontA F hF
        have hset : {y : ↑(A ∪ B) | y.1 ∈ A ∧ v y.1 ∈ F} = Subtype.val ⁻¹' (CA ∩ A) := by
          ext y
          have heq := Set.ext_iff.mp hCA_eq y.1
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff] at heq ⊢
          tauto
        rw [hset]
        exact (hCA_cl.inter isClosed_Icc).preimage continuous_subtype_val
      have hclB : IsClosed {y : ↑(A ∪ B) | y.1 ∈ B ∧ v y.1 ∈ F} := by
        obtain ⟨CB, hCB_cl, hCB_eq⟩ := continuousOn_iff_isClosed.mp hcontB F hF
        have hset : {y : ↑(A ∪ B) | y.1 ∈ B ∧ v y.1 ∈ F} = Subtype.val ⁻¹' (CB ∩ B) := by
          ext y
          have heq := Set.ext_iff.mp hCB_eq y.1
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff] at heq ⊢
          tauto
        rw [hset]
        exact (hCB_cl.inter isClosed_Icc).preimage continuous_subtype_val
      exact hclA.union hclB
    exact hcont_union.continuousAt (Icc_mem_nhds
      (by push_cast; linarith [hx_lo, M.pos_L]) (by exact_mod_cast hx_hi))
  exact ⟨hv_cont, hv_per, fun i ↦ ⟨P i, hdeg i, hv_elem i⟩⟩

/-- Nodal $P_1$ piecewise-linear periodic interpolant of any function $g : \mathbb{R} \to
\mathbb{R}$ satisfying $g(L) = g(0)$. -/
noncomputable def nodalInterpP1 {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (g : ℝ → ℝ) : ℝ → ℝ :=
  mkPeriodicLagrange M fun i ↦
    Polynomial.C (g (M.nodes i.castSucc)) +
      Polynomial.C ((g (M.nodes i.succ) - g (M.nodes i.castSucc)) / M.elemLen i) *
        (Polynomial.X - Polynomial.C (M.nodes i.castSucc))

private lemma nodalInterpP1_match {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {g : ℝ → ℝ}
    (hg : g L = g 0) :
    (∀ i j : Fin N, i.1 + 1 = j.1 →
      (Polynomial.C (g (M.nodes i.castSucc)) +
        Polynomial.C ((g (M.nodes i.succ) - g (M.nodes i.castSucc)) / M.elemLen i) *
          (Polynomial.X - Polynomial.C (M.nodes i.castSucc))).eval (M.nodes i.succ) =
      (Polynomial.C (g (M.nodes j.castSucc)) +
        Polynomial.C ((g (M.nodes j.succ) - g (M.nodes j.castSucc)) / M.elemLen j) *
          (Polynomial.X - Polynomial.C (M.nodes j.castSucc))).eval (M.nodes j.castSucc)) ∧
    (Polynomial.C (g (M.nodes (⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩ : Fin N).castSucc)) +
      Polynomial.C ((g (M.nodes (⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩ : Fin N).succ) -
        g (M.nodes (⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩ : Fin N).castSucc)) /
          M.elemLen ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩) *
        (Polynomial.X - Polynomial.C
          (M.nodes (⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩ : Fin N).castSucc))).eval L =
    (Polynomial.C (g (M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc)) +
      Polynomial.C ((g (M.nodes (⟨0, M.one_le_N⟩ : Fin N).succ) -
        g (M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc)) / M.elemLen ⟨0, M.one_le_N⟩) *
        (Polynomial.X - Polynomial.C
          (M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc))).eval 0 := by
  constructor
  · intro i' j' hij
    have hnodes : M.nodes i'.succ = M.nodes j'.castSucc := by congr 1; ext; exact hij
    have hlen : M.elemLen i' ≠ 0 := (M.elemLen_pos i').ne'
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, mul_zero, add_zero]
    rw [← PeriodicMesh.elemLen_def, div_mul_cancel₀ _ hlen, add_sub_cancel, hnodes]
  · set iL : Fin N := ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩
    have hsucc : iL.succ = Fin.last N := by ext; simp [iL, M.one_le_N]
    have hcast0 : (⟨0, M.one_le_N⟩ : Fin N).castSucc = 0 := rfl
    have hlen : M.elemLen iL ≠ 0 := (M.elemLen_pos iL).ne'
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X]
    have hnodeL : M.nodes iL.succ = L := by rw [hsucc, M.nodes_last]
    have hnode0 : M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc = 0 := by rw [hcast0, M.nodes_zero]
    have hLval : g (M.nodes iL.castSucc) +
        (g (M.nodes iL.succ) - g (M.nodes iL.castSucc)) / M.elemLen iL *
          (L - M.nodes iL.castSucc) = g L := by
      have hdiff : L - M.nodes iL.castSucc = M.elemLen iL := by
        rw [M.elemLen_def, hnodeL]
      rw [hdiff, div_mul_cancel₀ _ hlen, hnodeL, add_sub_cancel]
    have h0val : g (M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc) +
        (g (M.nodes (⟨0, M.one_le_N⟩ : Fin N).succ) -
          g (M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc)) / M.elemLen ⟨0, M.one_le_N⟩ *
          (0 - M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc) = g 0 := by
      rw [hnode0, sub_self, mul_zero, add_zero]
    rw [hLval, h0val, hg]

theorem nodalInterpP1_eq_on_elemIcc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {g : ℝ → ℝ}
    (hg : g L = g 0) (i : Fin N) {q : ℝ} (hq : q ∈ M.elemIcc i) :
    nodalInterpP1 M g q =
      g (M.nodes i.castSucc) +
        ((g (M.nodes i.succ) - g (M.nodes i.castSucc)) / M.elemLen i) *
          (q - M.nodes i.castSucc) := by
  obtain ⟨hm1, hm2⟩ := nodalInterpP1_match M hg
  have h := mkPeriodicLagrange_eq_on_elemIcc M _ hm1 hm2 i hq
  simpa [nodalInterpP1] using h

theorem nodalInterpP1_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {g : ℝ → ℝ}
    (hg : g L = g 0) :
    nodalInterpP1 M g ∈ periodicLagrangeSpace M 1 := by
  obtain ⟨hm1, hm2⟩ := nodalInterpP1_match M hg
  refine mkPeriodicLagrange_mem M 1 _ (fun i ↦ ?_) hm1 hm2
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_le.trans (by decide)) ?_)
  rw [Polynomial.C_mul']
  refine (Polynomial.degree_smul_le _ _).trans ?_
  exact (Polynomial.degree_sub_le _ _).trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

theorem nodalInterpP1_nodes {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {g : ℝ → ℝ}
    (hg : g L = g 0) (j : Fin (N + 1)) :
    nodalInterpP1 M g (M.nodes j) = g (M.nodes j) := by
  by_cases hj : j = Fin.last N
  · subst hj
    rw [M.nodes_last]
    have hper0 := mkPeriodicLagrange_periodic M (fun i ↦
      Polynomial.C (g (M.nodes i.castSucc)) +
        Polynomial.C ((g (M.nodes i.succ) - g (M.nodes i.castSucc)) / M.elemLen i) *
          (Polynomial.X - Polynomial.C (M.nodes i.castSucc))) 0
    rw [zero_add] at hper0
    have hnod : nodalInterpP1 M g L = nodalInterpP1 M g 0 := hper0
    rw [hnod, hg, ← M.nodes_zero]
    have hmem0 : M.nodes 0 ∈ M.elemIcc ⟨0, M.one_le_N⟩ := by
      rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ ⟨0, M.one_le_N⟩).le⟩
    have h0 := nodalInterpP1_eq_on_elemIcc M hg ⟨0, M.one_le_N⟩ hmem0
    have hcast0 : (⟨0, M.one_le_N⟩ : Fin N).castSucc = 0 := rfl
    rw [hcast0] at h0
    simpa using h0
  · have hj_lt : j.1 < N := Nat.lt_of_le_of_ne (Fin.le_last j) (fun h ↦ hj (Fin.ext h))
    let i : Fin N := ⟨j.1, hj_lt⟩
    have hcast : i.castSucc = j := Fin.ext rfl
    have hmem : M.nodes i.castSucc ∈ M.elemIcc i := by
      rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ i).le⟩
    have h := nodalInterpP1_eq_on_elemIcc M hg i hmem
    rw [hcast] at h
    simpa using h

/-- Single-element periodic bubble extracted from a function $b \in \mathrm{periodicLagrangeSpace}$
vanishing at both endpoints of element $e_{i_0}$: agrees with $b$ on $e_{i_0}$ and vanishes on all
other elements $e_j$ ($j \ne i_0$). -/
noncomputable def elemBubble {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (b : ℝ → ℝ)
    (hb : b ∈ periodicLagrangeSpace M k) (i₀ : Fin N) : ℝ → ℝ := by
  classical
  exact mkPeriodicLagrange M fun i ↦ if i = i₀ then elemPoly M k b hb i₀ else 0

private lemma elemBubble_match {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {b : ℝ → ℝ}
    (hb : b ∈ periodicLagrangeSpace M k) (i₀ : Fin N)
    (hleft : b (M.nodes i₀.castSucc) = 0) (hright : b (M.nodes i₀.succ) = 0) :
    let P : Fin N → Polynomial ℝ := by
      classical
      exact fun i ↦ if i = i₀ then elemPoly M k b hb i₀ else 0
    (∀ i j : Fin N, i.1 + 1 = j.1 →
      (P i).eval (M.nodes i.succ) = (P j).eval (M.nodes j.castSucc)) ∧
    (P ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩).eval L =
      (P ⟨0, M.one_le_N⟩).eval 0 := by
  classical
  have hmem_l : M.nodes i₀.castSucc ∈ M.elemIcc i₀ := by
    rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ i₀).le⟩
  have hmem_r : M.nodes i₀.succ ∈ M.elemIcc i₀ := by
    rw [M.elemIcc_def]; exact ⟨(M.nodes_castSucc_lt_succ i₀).le, le_rfl⟩
  have hleft_p : (elemPoly M k b hb i₀).eval (M.nodes i₀.castSucc) = 0 := by
    rw [eval_elemPoly_eq_on_elemIcc M k b hb i₀ hmem_l, hleft]
  have hright_p : (elemPoly M k b hb i₀).eval (M.nodes i₀.succ) = 0 := by
    rw [eval_elemPoly_eq_on_elemIcc M k b hb i₀ hmem_r, hright]
  constructor
  · intro i j hij
    dsimp only
    have hne_ij : i ≠ j := fun hEq ↦ by subst hEq; omega
    split_ifs with hi hj hj
    · subst hi; exact False.elim (hne_ij hj.symm)
    · subst hi; simp [hright_p]
    · subst hj; simp [hleft_p]
    · simp
  · set iL : Fin N := ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩
    have hsucc : M.nodes iL.succ = L := by
      have hs : iL.succ = Fin.last N := by ext; simp [iL, M.one_le_N]
      rw [hs, M.nodes_last]
    have hcast0 : M.nodes (⟨0, M.one_le_N⟩ : Fin N).castSucc = 0 := M.nodes_zero
    dsimp only
    have hR_val : iL = i₀ → (elemPoly M k b hb i₀).eval L = 0 := by
      rintro rfl
      simpa only [hsucc] using hright_p
    have hL_val : (⟨0, M.one_le_N⟩ : Fin N) = i₀ → (elemPoly M k b hb i₀).eval 0 = 0 := by
      rintro rfl
      have hcast0' : (⟨0, M.one_le_N⟩ : Fin N).castSucc = 0 := rfl
      simpa only [hcast0', M.nodes_zero] using hleft_p
    split_ifs with h1 h2 h2
    · rw [hR_val h1, hL_val h2]
    · rw [hR_val h1, Polynomial.eval_zero]
    · rw [Polynomial.eval_zero, hL_val h2]
    · simp

theorem elemBubble_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {b : ℝ → ℝ} (hb : b ∈ periodicLagrangeSpace M k) (i₀ : Fin N)
    (hleft : b (M.nodes i₀.castSucc) = 0) (hright : b (M.nodes i₀.succ) = 0) :
    elemBubble M k b hb i₀ ∈ periodicLagrangeSpace M k := by
  classical
  obtain ⟨hm1, hm2⟩ := elemBubble_match M k hb i₀ hleft hright
  refine mkPeriodicLagrange_mem M k _ (fun i ↦ ?_) hm1 hm2
  split_ifs
  · exact elemPoly_mem_degreeLE M k b hb i₀
  · exact Submodule.zero_mem _

theorem elemBubble_eq_on_self {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {b : ℝ → ℝ}
    (hb : b ∈ periodicLagrangeSpace M k) (i₀ : Fin N)
    (hleft : b (M.nodes i₀.castSucc) = 0) (hright : b (M.nodes i₀.succ) = 0)
    {q : ℝ} (hq : q ∈ M.elemIcc i₀) :
    elemBubble M k b hb i₀ q = b q := by
  classical
  obtain ⟨hm1, hm2⟩ := elemBubble_match M k hb i₀ hleft hright
  have h := mkPeriodicLagrange_eq_on_elemIcc M
    (fun i ↦ if i = i₀ then elemPoly M k b hb i₀ else 0) hm1 hm2 i₀ hq
  change mkPeriodicLagrange M (fun i ↦ if i = i₀ then elemPoly M k b hb i₀ else 0) q = b q
  rw [h]
  split_ifs with heq
  · exact eval_elemPoly_eq_on_elemIcc M k b hb i₀ hq
  · exact False.elim (heq rfl)

theorem elemBubble_eq_zero_on_other {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {b : ℝ → ℝ}
    (hb : b ∈ periodicLagrangeSpace M k) (i₀ j : Fin N) (hj : j ≠ i₀)
    (hleft : b (M.nodes i₀.castSucc) = 0) (hright : b (M.nodes i₀.succ) = 0)
    {q : ℝ} (hq : q ∈ M.elemIcc j) :
    elemBubble M k b hb i₀ q = 0 := by
  classical
  obtain ⟨hm1, hm2⟩ := elemBubble_match M k hb i₀ hleft hright
  have h := mkPeriodicLagrange_eq_on_elemIcc M
    (fun i ↦ if i = i₀ then elemPoly M k b hb i₀ else 0) hm1 hm2 j hq
  change mkPeriodicLagrange M (fun i ↦ if i = i₀ then elemPoly M k b hb i₀ else 0) q = 0
  rw [h]
  split_ifs with heq
  · exact False.elim (hj heq)
  · simp

/-- Zero-mean periodic continuous Galerkin space $V_h^{(k)} \subset H^1(\mathbb{T})$. -/
noncomputable def periodicCGSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    Submodule ℝ (ℝ → ℝ) where
  carrier := {v : ℝ → ℝ | v ∈ periodicLagrangeSpace M k ∧ ∫ q in (0 : ℝ)..L, v q = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro v₁ v₂ ⟨hv₁, hm₁⟩ ⟨hv₂, hm₂⟩
    refine ⟨Submodule.add_mem _ hv₁ hv₂, ?_⟩
    change ∫ q in (0 : ℝ)..L, v₁ q + v₂ q = 0
    rw [intervalIntegral.integral_add (hv₁.1.intervalIntegrable 0 L)
      (hv₂.1.intervalIntegrable 0 L), hm₁, hm₂, add_zero]
  smul_mem' := by
    rintro c v ⟨hv, hm⟩
    refine ⟨Submodule.smul_mem _ c hv, ?_⟩
    change ∫ q in (0 : ℝ)..L, c * v q = 0
    rw [intervalIntegral.integral_const_mul, hm, mul_zero]

@[simp, grind =]
theorem mem_periodicCGSpace_iff {L : ℝ} {N : ℕ} {M : PeriodicMesh L N} {k : ℕ} {v : ℝ → ℝ} :
    v ∈ periodicCGSpace M k ↔ v ∈ periodicLagrangeSpace M k ∧ ∫ q in (0 : ℝ)..L, v q = 0 :=
  Iff.rfl

theorem periodicCGSpace_le_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    periodicCGSpace M k ≤ periodicLagrangeSpace M k :=
  fun _ hv ↦ hv.1

theorem periodicCGSpace_mono {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : periodicCGSpace M k₁ ≤ periodicCGSpace M k₂ :=
  fun _ hv ↦ ⟨periodicLagrangeSpace_mono M hk hv.1, hv.2⟩

/-- Zero-mean gauge projection subtracting the period average $(1/L)\int_0^L v$. -/
noncomputable def subMean (L : ℝ) (v : ℝ → ℝ) (q : ℝ) : ℝ :=
  v q - (1 / L) * ∫ s in (0 : ℝ)..L, v s

theorem subMean_def (L : ℝ) (v : ℝ → ℝ) (q : ℝ) :
    subMean L v q = v q - (1 / L) * ∫ s in (0 : ℝ)..L, v s := by
  simp [subMean]

theorem subMean_mem_periodicCGSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {v : ℝ → ℝ}
    (hv : v ∈ periodicLagrangeSpace M k) :
    subMean L v ∈ periodicCGSpace M k := by
  have hsub : subMean L v = v - fun _ ↦ (1 / L) * ∫ s in (0 : ℝ)..L, v s := rfl
  refine ⟨hsub ▸ Submodule.sub_mem _ hv (const_mem_periodicLagrangeSpace M k _), ?_⟩
  dsimp [subMean]
  rw [intervalIntegral.integral_sub (hv.1.intervalIntegrable 0 L) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [M.pos_L.ne']; ring

local instance instFiniteDimensionalDegreeLE (k : ℕ) :
    FiniteDimensional ℝ (Polynomial.degreeLE ℝ k) := by
  have e : Polynomial.degreeLE ℝ k ≃ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE.symm).trans
      (Polynomial.degreeLTEquiv ℝ (k + 1))
  exact e.symm.finiteDimensional

instance instFiniteDimensionalPeriodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) : FiniteDimensional ℝ (periodicLagrangeSpace M k) :=
  FiniteDimensional.of_injective (elemPolyLM M k) (elemPolyLM_injective M k)

instance instFiniteDimensionalPeriodicCGSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    FiniteDimensional ℝ (periodicCGSpace M k) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (periodicCGSpace_le_periodicLagrangeSpace M k))
    (Submodule.inclusion_injective _)

/-! ### Classical differentiability off mesh nodes and piecewise-$C^1$ calculus -/

theorem hasDerivAt_of_mem_elemIoo {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {v : ℝ → ℝ}
    (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) {q : ℝ} (hq : q ∈ M.elemIoo i) :
    HasDerivAt v ((elemPoly M k v hv i).derivative.eval q) q := by
  rw [M.elemIoo_def] at hq
  have hev : (fun x ↦ (elemPoly M k v hv i).eval x) =ᶠ[nhds q] v := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx
    have hx_oo : x ∈ M.elemIoo i := by rwa [M.elemIoo_def]
    exact eval_elemPoly_eq_on_elemIcc M k v hv i (M.elemIoo_subset_elemIcc i hx_oo)
  exact ((elemPoly M k v hv i).hasDerivAt q).congr_of_eventuallyEq hev.symm

theorem differentiableAt_of_mem_elemIoo {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) {q : ℝ} (hq : q ∈ M.elemIoo i) :
    DifferentiableAt ℝ v q :=
  (hasDerivAt_of_mem_elemIoo M k hv i hq).differentiableAt

theorem deriv_eq_of_mem_elemIoo {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {v : ℝ → ℝ}
    (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) {q : ℝ} (hq : q ∈ M.elemIoo i) :
    deriv v q = (elemPoly M k v hv i).derivative.eval q :=
  (hasDerivAt_of_mem_elemIoo M k hv i hq).deriv

/-- Classical differentiability of every $v \in \mathrm{periodicLagrangeSpace}\ M\ k$ at any
non-nodal particle position $Q \in [0, L)$. -/
theorem hasDerivAt_of_not_isMeshNode {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {v : ℝ → ℝ}
    (hv : v ∈ periodicLagrangeSpace M k) {Q : ℝ} (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) :
    HasDerivAt v ((elemPoly M k v hv (M.elemOf hQ hnode)).derivative.eval Q) Q :=
  hasDerivAt_of_mem_elemIoo M k hv (M.elemOf hQ hnode) (M.mem_elemIoo_elemOf hQ hnode)

theorem differentiableAt_of_not_isMeshNode {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) {Q : ℝ} (hQ : Q ∈ Ico 0 L)
    (hnode : ¬ M.IsMeshNode Q) : DifferentiableAt ℝ v Q :=
  (hasDerivAt_of_not_isMeshNode M k hv hQ hnode).differentiableAt

theorem deriv_eq_of_not_isMeshNode {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {v : ℝ → ℝ}
    (hv : v ∈ periodicLagrangeSpace M k) {Q : ℝ} (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) :
    deriv v Q = (elemPoly M k v hv (M.elemOf hQ hnode)).derivative.eval Q :=
  (hasDerivAt_of_not_isMeshNode M k hv hQ hnode).deriv

/-- Right-hand derivative of $v \in \mathrm{periodicLagrangeSpace}\ M\ k$ at every point of
$\mathbb{R}$. -/
private lemma exists_hasDerivWithinAt_Ioi_of_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ}
    (M : PeriodicMesh L N) (k : ℕ) {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) (x : ℝ) :
    ∃ d : ℝ, HasDerivWithinAt v d (Ioi x) x := by
  let m : ℤ := ⌊x / L⌋
  have hx_Ico : x - m * L ∈ Ico 0 L := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x / L)) M.pos_L.le
    have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / L)) M.pos_L
    rw [div_mul_cancel₀ _ M.pos_L.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨i, hi, _⟩ := M.existsUnique_mem_Ico hx_Ico
  let p := elemPoly M k v hv i
  refine ⟨p.derivative.eval (x - m * L), ?_⟩
  have hlt : x < M.nodes i.succ + m * L := by linarith [hi.2]
  have hev : (fun y ↦ p.eval (y - m * L)) =ᶠ[nhdsWithin x (Ioi x)] v := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
    have hy_mem : y - m * L ∈ M.elemIcc i := by
      rw [M.elemIcc_def]; exact ⟨by linarith [hi.1, hy.1], by linarith [hy.2]⟩
    rw [eval_elemPoly_eq_on_elemIcc M k v hv i hy_mem, hv.2.1.sub_int_mul_eq m]
  have hval : p.eval (x - m * L) = v x := by
    have hx_mem : x - m * L ∈ M.elemIcc i := by
      rw [M.elemIcc_def]; exact ⟨hi.1, hi.2.le⟩
    rw [eval_elemPoly_eq_on_elemIcc M k v hv i hx_mem, hv.2.1.sub_int_mul_eq m]
  have hd : HasDerivAt (fun y ↦ p.eval (y - m * L)) (p.derivative.eval (x - m * L)) x := by
    change HasDerivAt (p.eval ∘ fun y ↦ y - (m : ℝ) * L) (p.derivative.eval (x - m * L)) x
    simpa using (p.hasDerivAt (x - (m : ℝ) * L)).comp x
      ((hasDerivAt_id x).sub_const ((m : ℝ) * L))
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev.symm hval.symm

private lemma ae_deriv_eq_elemPoly_on_uIoc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) :
    ∀ᵐ q ∂volume, q ∈ uIoc (M.nodes i.castSucc) (M.nodes i.succ) →
      deriv v q = (elemPoly M k v hv i).derivative.eval q := by
  have hne : ∀ᵐ q ∂volume, q ≠ M.nodes i.succ := by simp [ae_iff]
  filter_upwards [hne] with q hne' hq
  rw [uIoc_of_le (M.nodes_castSucc_lt_succ i).le] at hq
  have hq_oo : q ∈ M.elemIoo i := by
    rw [M.elemIoo_def]; exact ⟨hq.1, lt_of_le_of_ne hq.2 hne'⟩
  exact deriv_eq_of_mem_elemIoo M k hv i hq_oo

theorem intervalIntegrable_deriv_elem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) (i : Fin N) :
    IntervalIntegrable (deriv v) volume (M.nodes i.castSucc) (M.nodes i.succ) := by
  have hcont : Continuous fun q ↦ (elemPoly M k v hv i).derivative.eval q :=
    (elemPoly M k v hv i).derivative.continuous
  refine (hcont.intervalIntegrable _ _).congr_ae ?_
  change (fun q ↦ (elemPoly M k v hv i).derivative.eval q) =ᵐ[volume.restrict (uIoc _ _)] deriv v
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  exact (ae_deriv_eq_elemPoly_on_uIoc M k hv i).mono fun q hq hmem ↦ (hq hmem).symm

/-- Every $v \in \mathrm{periodicLagrangeSpace}\ M\ k$ has interval-integrable classical derivative
on every interval $[a, b]$. -/
theorem intervalIntegrable_deriv_of_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) (a b : ℝ) :
    IntervalIntegrable (deriv v) volume a b := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ N),
      IntervalIntegrable (deriv v) volume (M.nodes 0) (M.nodes ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m hm
    induction m with
    | zero => exact IntervalIntegrable.refl
    | succ m ih =>
        have hm' : m ≤ N := Nat.le_of_succ_le hm
        exact (ih hm').trans (intervalIntegrable_deriv_elem M k hv ⟨m, hm⟩)
  have h0L : IntervalIntegrable (deriv v) volume 0 L := by
    have hN := hstep N le_rfl
    have hlast : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
    rwa [M.nodes_zero, hlast, M.nodes_last] at hN
  exact hv.2.1.deriv.intervalIntegrable₀ M.pos_L.ne' h0L a b

/-- **Piecewise-$C^1$ Fundamental Theorem of Calculus** on `periodicLagrangeSpace M k`:
$v(b) - v(a) = \int_a^b v'(q)\,dq$ for all $a, b \in \mathbb{R}$. -/
theorem integral_deriv_eq_sub_of_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) (a b : ℝ) :
    (∫ q in a..b, deriv v q) = v b - v a := by
  choose f' hf' using exists_hasDerivWithinAt_Ioi_of_mem_periodicLagrangeSpace M k hv
  have hae_0L : ∀ᵐ q ∂volume, q ∈ Ioc 0 L → deriv v q = f' q := by
    have hnot_node : ∀ᵐ q ∂volume, ¬ M.IsMeshNode q := by
      have hfin : ({q : ℝ | M.IsMeshNode q}).Finite := by
        have hEq : {q : ℝ | M.IsMeshNode q} = Set.range M.nodes := by
          ext q; simp [PeriodicMesh.isMeshNode_def]
        rw [hEq]
        exact Set.finite_range M.nodes
      exact ae_iff.mpr (by simpa using hfin.measure_zero volume)
    have hnot_L : ∀ᵐ q ∂volume, q ≠ L := by simp [ae_iff]
    filter_upwards [hnot_node, hnot_L] with q hnn hneL hq
    have hq_Ico : q ∈ Ico 0 L := ⟨hq.1.le, lt_of_le_of_ne hq.2 hneL⟩
    have hdiff := differentiableAt_of_not_isMeshNode M k hv hq_Ico hnn
    exact (uniqueDiffWithinAt_Ioi q).eq_deriv (Ioi q) hdiff.hasDerivAt.hasDerivWithinAt (hf' q)
  have hae_global : deriv v =ᵐ[volume] f' := by
    have hall : ∀ᵐ q ∂volume, ∀ m : ℤ, q - m * L ∈ Ioc 0 L →
        deriv v (q - m * L) = f' (q - m * L) :=
      ae_all_iff.mpr fun m ↦ (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
        ((m : ℝ) * L)).quasiMeasurePreserving.ae hae_0L
    have hnot_lat : ∀ᵐ q ∂volume, ∀ m : ℤ, q ≠ m * L :=
      ae_all_iff.mpr fun m ↦ by simp [ae_iff]
    filter_upwards [hall, hnot_lat] with q hq hlat
    let m : ℤ := ⌊q / L⌋
    have hmem : q - m * L ∈ Ioc 0 L := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (q / L)) M.pos_L.le
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (q / L)) M.pos_L
      rw [div_mul_cancel₀ _ M.pos_L.ne'] at h1 h2
      have hne0 : q - m * L ≠ 0 := sub_ne_zero.mpr (hlat m)
      exact ⟨lt_of_le_of_ne (sub_nonneg.mpr h1) hne0.symm, by linarith⟩
    have hf'_per : f' (q - m * L) = f' q := by
      have hshift : HasDerivWithinAt v (f' (q - m * L)) (Ioi q) q := by
        have hcomp : HasDerivWithinAt (v ∘ fun y ↦ y - (m : ℝ) * L)
            (f' (q - m * L)) (Ioi q) q := by
          have hmaps : MapsTo (fun y ↦ y - (m : ℝ) * L) (Ioi q) (Ioi (q - (m : ℝ) * L)) :=
            fun y hy ↦ sub_lt_sub_right hy ((m : ℝ) * L)
          simpa using (hf' (q - m * L)).comp q
            (((hasDerivAt_id q).sub_const ((m : ℝ) * L)).hasDerivWithinAt) hmaps
        exact hcomp.congr (fun y _ ↦ (hv.2.1.sub_int_mul_eq m).symm)
          (hv.2.1.sub_int_mul_eq m).symm
      exact (uniqueDiffWithinAt_Ioi q).eq_deriv (Ioi q) hshift (hf' q)
    have hd_per : deriv v (q - m * L) = deriv v q := hv.2.1.deriv.sub_int_mul_eq m
    rw [← hd_per, hq m hmem, hf'_per]
  have hint_f' : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_deriv_of_mem_periodicLagrangeSpace M k hv a b).congr_ae
      (ae_restrict_of_ae hae_global)
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (ae_restrict_of_ae hae_global))]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hv.1.continuousOn
    (fun x _ ↦ hf' x) hint_f'

/-- Elementwise integral formula for $\int_0^L u'(q)\,v'(q)\,dq$ on
`periodicLagrangeSpace M k`. -/
theorem integral_deriv_mul_deriv_eq_sum_elem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {u v : ℝ → ℝ} (hu : u ∈ periodicLagrangeSpace M k) (hv : v ∈ periodicLagrangeSpace M k) :
    (∫ q in (0 : ℝ)..L, deriv u q * deriv v q) =
      ∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ,
        (elemPoly M k u hu i).derivative.eval q * (elemPoly M k v hv i).derivative.eval q := by
  have helem_int : ∀ i : Fin N,
      IntervalIntegrable (fun q ↦ deriv u q * deriv v q) volume
        (M.nodes i.castSucc) (M.nodes i.succ) := by
    intro i
    have hcont : Continuous fun q ↦
        (elemPoly M k u hu i).derivative.eval q * (elemPoly M k v hv i).derivative.eval q :=
      (elemPoly M k u hu i).derivative.continuous.mul (elemPoly M k v hv i).derivative.continuous
    refine (hcont.intervalIntegrable _ _).congr_ae ?_
    change (fun q ↦ (elemPoly M k u hu i).derivative.eval q *
      (elemPoly M k v hv i).derivative.eval q) =ᵐ[volume.restrict (uIoc _ _)]
        fun q ↦ deriv u q * deriv v q
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [ae_deriv_eq_elemPoly_on_uIoc M k hu i,
      ae_deriv_eq_elemPoly_on_uIoc M k hv i] with q hqu hqv hmem
    rw [hqu hmem, hqv hmem]
  have hstep : ∀ (m : ℕ) (hm : m ≤ N),
      IntervalIntegrable (fun q ↦ deriv u q * deriv v q) volume
        (M.nodes 0) (M.nodes ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m hm
    induction m with
    | zero => exact IntervalIntegrable.refl
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (helem_int ⟨m, hm⟩)
  have h0L : IntervalIntegrable (fun q ↦ deriv u q * deriv v q) volume 0 L := by
    have hN := hstep N le_rfl
    have hlast : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
    rwa [M.nodes_zero, hlast, M.nodes_last] at hN
  rw [M.integral_zero_to_L_eq_sum_elem h0L]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_deriv_eq_elemPoly_on_uIoc M k hu i,
    ae_deriv_eq_elemPoly_on_uIoc M k hv i] with q hqu hqv hmem
  rw [hqu hmem, hqv hmem]

theorem intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ}
    (M : PeriodicMesh L N) (k : ℕ) {u v : ℝ → ℝ}
    (hu : u ∈ periodicLagrangeSpace M k) (hv : v ∈ periodicLagrangeSpace M k) (a b : ℝ) :
    IntervalIntegrable (fun q ↦ deriv u q * deriv v q) volume a b := by
  have helem_int : ∀ i : Fin N,
      IntervalIntegrable (fun q ↦ deriv u q * deriv v q) volume
        (M.nodes i.castSucc) (M.nodes i.succ) := by
    intro i
    have hcont : Continuous fun q ↦
        (elemPoly M k u hu i).derivative.eval q * (elemPoly M k v hv i).derivative.eval q :=
      (elemPoly M k u hu i).derivative.continuous.mul (elemPoly M k v hv i).derivative.continuous
    refine (hcont.intervalIntegrable _ _).congr_ae ?_
    change (fun q ↦ (elemPoly M k u hu i).derivative.eval q *
      (elemPoly M k v hv i).derivative.eval q) =ᵐ[volume.restrict (uIoc _ _)]
        fun q ↦ deriv u q * deriv v q
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [ae_deriv_eq_elemPoly_on_uIoc M k hu i,
      ae_deriv_eq_elemPoly_on_uIoc M k hv i] with q hqu hqv hmem
    rw [hqu hmem, hqv hmem]
  have hstep : ∀ (m : ℕ) (hm : m ≤ N),
      IntervalIntegrable (fun q ↦ deriv u q * deriv v q) volume
        (M.nodes 0) (M.nodes ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m hm
    induction m with
    | zero => exact IntervalIntegrable.refl
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (helem_int ⟨m, hm⟩)
  have h0L : IntervalIntegrable (fun q ↦ deriv u q * deriv v q) volume 0 L := by
    have hN := hstep N le_rfl
    have hlast : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
    rwa [M.nodes_zero, hlast, M.nodes_last] at hN
  exact (hu.2.1.deriv.mul hv.2.1.deriv).intervalIntegrable₀ M.pos_L.ne' h0L a b

/-- Every $v \in \mathrm{periodicLagrangeSpace}\ M\ k$ belongs to $L^p((0, L])$ for all
$p \in [0, \infty]$. -/
theorem memLp_of_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) (p : ℝ≥0∞) :
    MemLp v p (volume.restrict (Ioc 0 L)) := by
  obtain ⟨q_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, M.pos_L.le⟩
    (continuous_norm.comp hv.1).continuousOn
  refine MemLp.of_bound hv.1.measurable.aestronglyMeasurable ‖v q_max‖ ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun q hq ↦ isMaxOn_iff.mp hmax q (Ioc_subset_Icc_self hq)

/-- Every $v \in \mathrm{periodicLagrangeSpace}\ M\ k$ has classical derivative in $L^2((0, L])$. -/
theorem memLp_two_deriv_of_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M k) :
    MemLp (deriv v) 2 (volume.restrict (Ioc 0 L)) := by
  have hint_sq : IntegrableOn (fun q ↦ (deriv v q) ^ 2) (Ioc 0 L) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le M.pos_L.le]
    simpa [sq] using intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k hv hv 0 L
  exact (memLp_two_iff_integrable_sq
    (measurable_deriv v).aestronglyMeasurable).mpr hint_sq

/-- $H^1$-orthogonality between piecewise-linear functions in `periodicLagrangeSpace M 1` and
functions in `periodicLagrangeSpace M k` vanishing at all mesh nodes. -/
theorem integral_deriv_mul_deriv_eq_zero_of_nodes_zero {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {p₁ b : ℝ → ℝ} (hp₁ : p₁ ∈ periodicLagrangeSpace M 1)
    (hb : b ∈ periodicLagrangeSpace M k) (hnodes : ∀ j : Fin (N + 1), b (M.nodes j) = 0) :
    (∫ q in (0 : ℝ)..L, deriv p₁ q * deriv b q) = 0 := by
  have hp₁_k : p₁ ∈ periodicLagrangeSpace M (max 1 k) :=
    periodicLagrangeSpace_mono M (le_max_left 1 k) hp₁
  have hb_k : b ∈ periodicLagrangeSpace M (max 1 k) :=
    periodicLagrangeSpace_mono M (le_max_right 1 k) hb
  rw [integral_deriv_mul_deriv_eq_sum_elem M (max 1 k) hp₁_k hb_k]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hpeq : elemPoly M (max 1 k) p₁ hp₁_k i = elemPoly M 1 p₁ hp₁ i :=
    elemPoly_eq_of_eval_eq M (max 1 k) p₁ hp₁_k i fun q hq ↦
      (eval_elemPoly_eq_on_elemIcc M 1 p₁ hp₁ i hq).symm
  have hdeg0 : (elemPoly M 1 p₁ hp₁ i).derivative ∈ Polynomial.degreeLE ℝ 0 := by
    rw [Polynomial.mem_degreeLE]
    have hd := Polynomial.mem_degreeLE.mp (elemPoly_mem_degreeLE M 1 p₁ hp₁ i)
    have hnd : (elemPoly M 1 p₁ hp₁ i).natDegree ≤ 1 := by
      by_cases hp0 : elemPoly M 1 p₁ hp₁ i = 0
      · simp [hp0]
      · exact Polynomial.natDegree_le_of_degree_le hd
    have hnd_d : ((elemPoly M 1 p₁ hp₁ i).derivative).natDegree = 0 := by
      have h1 := Polynomial.natDegree_derivative_le (p := elemPoly M 1 p₁ hp₁ i)
      omega
    exact Polynomial.degree_le_of_natDegree_le (Nat.le_of_eq hnd_d)
  have hc_eq : ∃ c : ℝ, (elemPoly M 1 p₁ hp₁ i).derivative = Polynomial.C c :=
    ⟨((elemPoly M 1 p₁ hp₁ i).derivative).coeff 0,
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hdeg0)⟩
  obtain ⟨c, hc⟩ := hc_eq
  rw [hpeq, hc]
  simp only [Polynomial.eval_C, intervalIntegral.integral_const_mul]
  let pb := elemPoly M (max 1 k) b hb_k i
  have hftc : (∫ q in M.nodes i.castSucc..M.nodes i.succ, pb.derivative.eval q) =
      pb.eval (M.nodes i.succ) - pb.eval (M.nodes i.castSucc) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ pb.hasDerivAt x)
      (pb.derivative.continuous.intervalIntegrable _ _)
  have hmem_l : M.nodes i.castSucc ∈ M.elemIcc i := by
    rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ i).le⟩
  have hmem_r : M.nodes i.succ ∈ M.elemIcc i := by
    rw [M.elemIcc_def]; exact ⟨(M.nodes_castSucc_lt_succ i).le, le_rfl⟩
  rw [hftc, eval_elemPoly_eq_on_elemIcc M (max 1 k) b hb_k i hmem_r,
    eval_elemPoly_eq_on_elemIcc M (max 1 k) b hb_k i hmem_l,
    hnodes i.succ, hnodes i.castSucc, sub_self, mul_zero]

/-! ### Coercivity, Poincaré–Wirtinger inequality, and discrete Galerkin solvability -/

/-- Periodic Dirichlet bilinear form $a(u, v) = \int_0^L u'(q)\,v'(q)\,dq$. -/
noncomputable def dirichletForm (L : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..L, deriv u q * deriv v q

theorem dirichletForm_def (L : ℝ) (u v : ℝ → ℝ) :
    dirichletForm L u v = ∫ q in (0 : ℝ)..L, deriv u q * deriv v q := by
  simp [dirichletForm]

theorem dirichletForm_comm (L : ℝ) (u v : ℝ → ℝ) :
    dirichletForm L u v = dirichletForm L v u := by
  simp only [dirichletForm_def, mul_comm]

theorem dirichletForm_nonneg {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {u : ℝ → ℝ}
    (hu : u ∈ periodicLagrangeSpace M k) : 0 ≤ dirichletForm L u u := by
  rw [dirichletForm_def, integral_deriv_mul_deriv_eq_sum_elem M k hu hu]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact intervalIntegral.integral_nonneg (M.nodes_castSucc_lt_succ i).le
    fun q _ ↦ mul_self_nonneg _

/-- Positive-definiteness of the Dirichlet bilinear form on the zero-mean CG space $V_h^{(k)}$. -/
theorem dirichletForm_eq_zero_iff_of_mem_periodicCGSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {u : ℝ → ℝ} (hu : u ∈ periodicCGSpace M k) :
    dirichletForm L u u = 0 ↔ u = 0 := by
  constructor
  · intro hzero
    rw [dirichletForm_def, integral_deriv_mul_deriv_eq_sum_elem M k hu.1 hu.1] at hzero
    have hall_elem : ∀ i : Fin N,
        (∫ q in M.nodes i.castSucc..M.nodes i.succ,
          ((elemPoly M k u hu.1 i).derivative.eval q) ^ 2) = 0 := by
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        intervalIntegral.integral_nonneg (M.nodes_castSucc_lt_succ i).le
          fun q _ ↦ mul_self_nonneg ((elemPoly M k u hu.1 i).derivative.eval q)).mp hzero
      intro i
      simpa [sq] using hsum i (Finset.mem_univ i)
    have hp_deriv_zero : ∀ i : Fin N, (elemPoly M k u hu.1 i).derivative = 0 := by
      intro i
      obtain ⟨B, _, hB⟩ := exists_poly_sup_le_l2_on_Icc k
      have hdeg : (elemPoly M k u hu.1 i).derivative ∈ Polynomial.degreeLE ℝ k := by
        rw [Polynomial.mem_degreeLE]
        exact Polynomial.degree_derivative_le.trans
          (Polynomial.mem_degreeLE.mp (elemPoly_mem_degreeLE M k u hu.1 i))
      refine poly_eq_zero_of_eval_eq_zero_on_Icc (M.nodes_castSucc_lt_succ i) fun q hq ↦ ?_
      have hle := hB (M.nodes_castSucc_lt_succ i) hdeg q hq
      rw [hall_elem i, Real.sqrt_zero, mul_zero] at hle
      exact abs_nonpos_iff.mp hle
    have hu_const : ∀ q : ℝ, u q = u 0 := by
      intro q
      have h0L_elem : ∀ i : Fin N, ∀ x ∈ M.elemIcc i, u x = u (M.nodes i.castSucc) := by
        intro i x hx
        have hdeg0 : (elemPoly M k u hu.1 i).natDegree = 0 :=
          Polynomial.derivative_eq_zero.mp (hp_deriv_zero i)
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
        have hmem_l : M.nodes i.castSucc ∈ M.elemIcc i := by
          rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ i).le⟩
        rw [← eval_elemPoly_eq_on_elemIcc M k u hu.1 i hx,
          ← eval_elemPoly_eq_on_elemIcc M k u hu.1 i hmem_l, ← hc]
        simp
      have hnodes_eq : ∀ (m : ℕ) (hm : m ≤ N), u (M.nodes ⟨m, Nat.lt_succ_of_le hm⟩) = u 0 := by
        intro m hm
        induction m with
        | zero =>
            have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (N + 1)) = 0 := rfl
            rw [h0, M.nodes_zero]
        | succ m ih =>
            have hm' : m ≤ N := Nat.le_of_succ_le hm
            let i : Fin N := ⟨m, hm⟩
            have hmem_r : M.nodes i.succ ∈ M.elemIcc i := by
              rw [M.elemIcc_def]; exact ⟨(M.nodes_castSucc_lt_succ i).le, le_rfl⟩
            have hs := h0L_elem i (M.nodes i.succ) hmem_r
            exact hs.trans (ih hm')
      let m : ℤ := ⌊q / L⌋
      have hq_mem : q - m * L ∈ Icc 0 L := by
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (q / L)) M.pos_L.le
        have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (q / L)) M.pos_L
        rw [div_mul_cancel₀ _ M.pos_L.ne'] at h1 h2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨i, hi⟩ := M.exists_mem_elemIcc_of_mem_Icc hq_mem
      rw [← hu.1.2.1.sub_int_mul_eq m, h0L_elem i (q - m * L) hi]
      exact hnodes_eq i.1 i.2.le
    have hu0 : u 0 = 0 := by
      have hm := hu.2
      have hcongr : (∫ q in (0 : ℝ)..L, u q) = ∫ _q in (0 : ℝ)..L, u 0 :=
        intervalIntegral.integral_congr fun q _ ↦ hu_const q
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left M.pos_L.ne'
    ext q
    rw [hu_const q, hu0]
    rfl
  · rintro rfl
    simp [dirichletForm_def]

/-- Pointwise $L^\infty$–$H^1$ Sobolev bound on $V_h^{(k)}$:
$|u(y)| \le \sqrt{L}\,\sqrt{\int_0^L u'(s)^2\,ds}$ for all $y \in \mathbb{R}$. -/
theorem abs_le_sqrt_L_mul_sqrt_dirichletForm {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {u : ℝ → ℝ} (hu : u ∈ periodicCGSpace M k) (y : ℝ) :
    |u y| ≤ Real.sqrt L * Real.sqrt (∫ s in (0 : ℝ)..L, (deriv u s) ^ 2) := by
  have hdu_int : IntervalIntegrable (deriv u) volume 0 L :=
    intervalIntegrable_deriv_of_mem_periodicLagrangeSpace M k hu.1 0 L
  have habs_int : IntervalIntegrable (fun s ↦ |deriv u s|) volume 0 L := hdu_int.abs
  have hsq_int : IntervalIntegrable (fun s ↦ (deriv u s) ^ 2) volume 0 L := by
    simpa [sq] using intervalIntegrable_deriv_mul_deriv_of_mem_periodicLagrangeSpace M k hu.1 hu.1
      0 L
  have hy_0L : ∃ y₀ ∈ Icc 0 L, u y = u y₀ := by
    let m : ℤ := ⌊y / L⌋
    refine ⟨y - m * L, ?_, (hu.1.2.1.sub_int_mul_eq m).symm⟩
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y / L)) M.pos_L.le
    have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y / L)) M.pos_L
    rw [div_mul_cancel₀ _ M.pos_L.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨y₀, hy₀, hy_eq⟩ := hy_0L
  rw [hy_eq]
  have hdiff_le : ∀ x ∈ Icc 0 L, |u y₀ - u x| ≤ ∫ s in (0 : ℝ)..L, |deriv u s| := by
    intro x hx
    rcases le_total x y₀ with hxy | hyx
    · rw [← integral_deriv_eq_sub_of_mem_periodicLagrangeSpace M k hu.1 x y₀]
      calc |∫ s in x..y₀, deriv u s|
          ≤ ∫ s in x..y₀, |deriv u s| :=
            intervalIntegral.abs_integral_le_integral_abs hxy
        _ ≤ ∫ s in (0 : ℝ)..L, |deriv u s| :=
            intervalIntegral.integral_mono_interval hx.1 hxy hy₀.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _) habs_int
    · rw [abs_sub_comm, ← integral_deriv_eq_sub_of_mem_periodicLagrangeSpace M k hu.1 y₀ x]
      calc |∫ s in y₀..x, deriv u s|
          ≤ ∫ s in y₀..x, |deriv u s| :=
            intervalIntegral.abs_integral_le_integral_abs hyx
        _ ≤ ∫ s in (0 : ℝ)..L, |deriv u s| :=
            intervalIntegral.integral_mono_interval hy₀.1 hyx hx.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _) habs_int
  have hmean_rep : L * u y₀ = ∫ x in (0 : ℝ)..L, (u y₀ - u x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hu.1.1.intervalIntegrable 0 L),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hu.2, sub_zero]
  have habs_uy₀ : |u y₀| ≤ ∫ s in (0 : ℝ)..L, |deriv u s| := by
    have hmul : L * |u y₀| ≤ L * ∫ s in (0 : ℝ)..L, |deriv u s| := by
      calc L * |u y₀|
          = |L * u y₀| := by rw [abs_mul, abs_of_pos M.pos_L]
        _ = |∫ x in (0 : ℝ)..L, (u y₀ - u x)| := by rw [hmean_rep]
        _ ≤ ∫ x in (0 : ℝ)..L, |u y₀ - u x| :=
            intervalIntegral.abs_integral_le_integral_abs M.pos_L.le
        _ ≤ ∫ _x in (0 : ℝ)..L, (∫ s in (0 : ℝ)..L, |deriv u s|) :=
            intervalIntegral.integral_mono_on M.pos_L.le
              ((continuous_const.sub hu.1.1).abs.intervalIntegrable 0 L)
              intervalIntegrable_const hdiff_le
        _ = L * ∫ s in (0 : ℝ)..L, |deriv u s| := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact le_of_mul_le_mul_left hmul M.pos_L
  set I₁ : ℝ := ∫ s in (0 : ℝ)..L, |deriv u s|
  set I₂ : ℝ := ∫ s in (0 : ℝ)..L, (deriv u s) ^ 2
  have hI₂_nonneg : 0 ≤ I₂ := intervalIntegral.integral_nonneg M.pos_L.le fun _ _ ↦ sq_nonneg _
  have hcs : I₁ ^ 2 ≤ L * I₂ := by
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..L, (|deriv u s| - I₁ / L) ^ 2 :=
      intervalIntegral.integral_nonneg M.pos_L.le fun _ _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (|deriv u s| - I₁ / L) ^ 2) =
        fun s ↦ ((deriv u s) ^ 2 - (2 * (I₁ / L)) * |deriv u s|) + (I₁ / L) ^ 2 := by
      ext s; rw [sub_sq, sq_abs]; ring
    rw [hexp, intervalIntegral.integral_add (hsq_int.sub (habs_int.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub hsq_int (habs_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hnonneg
    have hmul := mul_nonneg M.pos_L.le hnonneg
    have hsimp : L * ((I₂ - 2 * (I₁ / L) * I₁) + L * (I₁ / L) ^ 2) = L * I₂ - I₁ ^ 2 := by
      field_simp [M.pos_L.ne']; ring
    linarith
  have hI₁_le : I₁ ≤ Real.sqrt L * Real.sqrt I₂ := by
    rw [← Real.sqrt_mul M.pos_L.le]
    exact (Real.le_sqrt (intervalIntegral.integral_nonneg M.pos_L.le fun _ _ ↦ abs_nonneg _)
      (mul_nonneg M.pos_L.le hI₂_nonneg)).mpr hcs
  exact habs_uy₀.trans hI₁_le

/-- **Poincaré–Wirtinger inequality** on $V_h^{(k)}$:
$\int_0^L u(q)^2\,dq \le L^2 \int_0^L u'(q)^2\,dq$. -/
theorem poincare_wirtinger_periodicCGSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {u : ℝ → ℝ} (hu : u ∈ periodicCGSpace M k) :
    (∫ q in (0 : ℝ)..L, (u q) ^ 2) ≤ L ^ 2 * ∫ q in (0 : ℝ)..L, (deriv u q) ^ 2 := by
  have hI₂_nonneg : 0 ≤ ∫ s in (0 : ℝ)..L, (deriv u s) ^ 2 :=
    intervalIntegral.integral_nonneg M.pos_L.le fun _ _ ↦ sq_nonneg _
  have hpt : ∀ q ∈ Icc 0 L, (u q) ^ 2 ≤ L * ∫ s in (0 : ℝ)..L, (deriv u s) ^ 2 := by
    intro q _
    have habs := abs_le_sqrt_L_mul_sqrt_dirichletForm M k hu q
    have hsq : |u q| ^ 2 ≤ (Real.sqrt L * Real.sqrt (∫ s in (0 : ℝ)..L, (deriv u s) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt M.pos_L.le, Real.sq_sqrt hI₂_nonneg] at hsq
    exact hsq
  calc (∫ q in (0 : ℝ)..L, (u q) ^ 2)
      ≤ ∫ _q in (0 : ℝ)..L, L * ∫ s in (0 : ℝ)..L, (deriv u s) ^ 2 :=
        intervalIntegral.integral_mono_on M.pos_L.le
          ((hu.1.1.pow 2).intervalIntegrable 0 L) intervalIntegrable_const hpt
    _ = L ^ 2 * ∫ q in (0 : ℝ)..L, (deriv u q) ^ 2 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Bundled symmetric nondegenerate Dirichlet bilinear form on $V_h^{(k)}$. -/
noncomputable def dirichletBilinForm {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    LinearMap.BilinForm ℝ (periodicCGSpace M k) where
  toFun u :=
    { toFun := fun v ↦ dirichletForm L u.1 v.1
      map_add' := fun v₁ v₂ ↦ by
        rw [dirichletForm_def, dirichletForm_def, dirichletForm_def,
          integral_deriv_mul_deriv_eq_sum_elem M k u.2.1 (v₁ + v₂).2.1,
          integral_deriv_mul_deriv_eq_sum_elem M k u.2.1 v₁.2.1,
          integral_deriv_mul_deriv_eq_sum_elem M k u.2.1 v₂.2.1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hadd : elemPoly M k (v₁ + v₂).1 (v₁ + v₂).2.1 i =
            elemPoly M k v₁.1 v₁.2.1 i + elemPoly M k v₂.1 v₂.2.1 i :=
          elemPoly_add M k v₁.2.1 v₂.2.1 i
        rw [hadd]
        simp only [Polynomial.derivative_add, Polynomial.eval_add, mul_add]
        have h1 : Continuous fun q ↦
            (elemPoly M k u.1 u.2.1 i).derivative.eval q *
              (elemPoly M k v₁.1 v₁.2.1 i).derivative.eval q :=
          (elemPoly M k u.1 u.2.1 i).derivative.continuous.mul
            (elemPoly M k v₁.1 v₁.2.1 i).derivative.continuous
        have h2 : Continuous fun q ↦
            (elemPoly M k u.1 u.2.1 i).derivative.eval q *
              (elemPoly M k v₂.1 v₂.2.1 i).derivative.eval q :=
          (elemPoly M k u.1 u.2.1 i).derivative.continuous.mul
            (elemPoly M k v₂.1 v₂.2.1 i).derivative.continuous
        exact intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)
      map_smul' := fun c v ↦ by
        rw [dirichletForm_def, dirichletForm_def,
          integral_deriv_mul_deriv_eq_sum_elem M k u.2.1 (c • v).2.1,
          integral_deriv_mul_deriv_eq_sum_elem M k u.2.1 v.2.1]
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsmul : elemPoly M k (c • v).1 (c • v).2.1 i = c • elemPoly M k v.1 v.2.1 i :=
          elemPoly_smul M k c v.2.1 i
        rw [hsmul]
        simp only [Polynomial.derivative_smul, Polynomial.eval_smul,
          ← intervalIntegral.integral_const_mul]
        congr 1; ext q; ring }
  map_add' u₁ u₂ := by
    ext v
    change dirichletForm L (u₁ + u₂).1 v.1 = dirichletForm L u₁.1 v.1 + dirichletForm L u₂.1 v.1
    rw [dirichletForm_comm L (u₁ + u₂).1, dirichletForm_comm L u₁.1, dirichletForm_comm L u₂.1]
    rw [dirichletForm_def, dirichletForm_def, dirichletForm_def,
      integral_deriv_mul_deriv_eq_sum_elem M k v.2.1 (u₁ + u₂).2.1,
      integral_deriv_mul_deriv_eq_sum_elem M k v.2.1 u₁.2.1,
      integral_deriv_mul_deriv_eq_sum_elem M k v.2.1 u₂.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd : elemPoly M k (u₁ + u₂).1 (u₁ + u₂).2.1 i =
        elemPoly M k u₁.1 u₁.2.1 i + elemPoly M k u₂.1 u₂.2.1 i :=
      elemPoly_add M k u₁.2.1 u₂.2.1 i
    rw [hadd]
    simp only [Polynomial.derivative_add, Polynomial.eval_add, mul_add]
    have h1 : Continuous fun q ↦
        (elemPoly M k v.1 v.2.1 i).derivative.eval q *
          (elemPoly M k u₁.1 u₁.2.1 i).derivative.eval q :=
      (elemPoly M k v.1 v.2.1 i).derivative.continuous.mul
        (elemPoly M k u₁.1 u₁.2.1 i).derivative.continuous
    have h2 : Continuous fun q ↦
        (elemPoly M k v.1 v.2.1 i).derivative.eval q *
          (elemPoly M k u₂.1 u₂.2.1 i).derivative.eval q :=
      (elemPoly M k v.1 v.2.1 i).derivative.continuous.mul
        (elemPoly M k u₂.1 u₂.2.1 i).derivative.continuous
    exact intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)
  map_smul' c u := by
    ext v
    change dirichletForm L (c • u).1 v.1 = c * dirichletForm L u.1 v.1
    rw [dirichletForm_def, dirichletForm_def,
      integral_deriv_mul_deriv_eq_sum_elem M k (c • u).2.1 v.2.1,
      integral_deriv_mul_deriv_eq_sum_elem M k u.2.1 v.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : elemPoly M k (c • u).1 (c • u).2.1 i = c • elemPoly M k u.1 u.2.1 i :=
      elemPoly_smul M k c u.2.1 i
    rw [hsmul]
    simp only [Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext q; ring

@[simp, grind =]
theorem dirichletBilinForm_apply {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (u v : periodicCGSpace M k) :
    dirichletBilinForm M k u v = dirichletForm L u.1 v.1 := by
  simp [dirichletBilinForm]

theorem nondegenerate_dirichletBilinForm {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    (dirichletBilinForm M k).Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · ext1
    exact (dirichletForm_eq_zero_iff_of_mem_periodicCGSpace M k u.2).mp (hu u)
  · ext1
    exact (dirichletForm_eq_zero_iff_of_mem_periodicCGSpace M k v.2).mp (hv v)

/-- Riesz representation isomorphism
`(Module.Dual ℝ (periodicCGSpace M k)) ≃ₗ[ℝ] periodicCGSpace M k` induced by the Dirichlet form. -/
noncomputable def dirichletRieszEquiv {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) :
    Module.Dual ℝ (periodicCGSpace M k) ≃ₗ[ℝ] periodicCGSpace M k :=
  ((dirichletBilinForm M k).toDual (nondegenerate_dirichletBilinForm M k)).symm

@[simp]
theorem dirichletForm_dirichletRieszEquiv {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (ℓ : Module.Dual ℝ (periodicCGSpace M k)) (v : periodicCGSpace M k) :
    dirichletForm L (dirichletRieszEquiv M k ℓ).1 v.1 = ℓ v := by
  rw [← dirichletBilinForm_apply M k (dirichletRieszEquiv M k ℓ) v]
  exact LinearMap.BilinForm.apply_toDual_symm_apply ℓ v

theorem eq_dirichletRieszEquiv_of_forall {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (ℓ : Module.Dual ℝ (periodicCGSpace M k)) {u : periodicCGSpace M k}
    (h : ∀ v : periodicCGSpace M k, dirichletForm L u.1 v.1 = ℓ v) :
    u = dirichletRieszEquiv M k ℓ := by
  apply ((dirichletBilinForm M k).toDual (nondegenerate_dirichletBilinForm M k)).injective
  rw [dirichletRieszEquiv, LinearEquiv.apply_symm_apply]
  ext v
  exact h v

/-- Point-evaluation linear functional $v_h \mapsto \psi^{\ast} v_h(Q)$ on $V_h^{(k)}$. -/
noncomputable def monopoleRHSFunctional {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q ψStar : ℝ) : Module.Dual ℝ (periodicCGSpace M k) where
  toFun v := ψStar * v.1 Q
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp [mul_left_comm]

/-- Non-nodal dipole linear functional $v_h \mapsto -p^{\ast} v_h'(Q)$ on $V_h^{(k)}$. -/
noncomputable def dipoleRHSFunctional {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) :
    Module.Dual ℝ (periodicCGSpace M k) where
  toFun v := -pStar * deriv v.1 Q
  map_add' v₁ v₂ := by
    have hd₁ := differentiableAt_of_not_isMeshNode M k v₁.2.1 hQ hnode
    have hd₂ := differentiableAt_of_not_isMeshNode M k v₂.2.1 hQ hnode
    change -pStar * deriv (v₁.1 + v₂.1) Q = -pStar * deriv v₁.1 Q + -pStar * deriv v₂.1 Q
    rw [deriv_add hd₁ hd₂]; ring
  map_smul' c v := by
    have hd := differentiableAt_of_not_isMeshNode M k v.2.1 hQ hnode
    change -pStar * deriv (c • v.1) Q = c * (-pStar * deriv v.1 Q)
    rw [deriv_const_smul c hd, smul_eq_mul]; ring

/-- Variational predicate for the single-source periodic CG problem:
$\varphi_h \in V_h^{(k)}$ and
$\int_0^L \varphi_h'(q) v_h'(q)\,dq = \psi^{\ast} v_h(Q) - p^{\ast} v_h'(Q)$
for all $v_h \in V_h^{(k)}$. -/
def IsCGSingleSourceSol {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (Q ψStar pStar : ℝ)
    (φ_h : ℝ → ℝ) : Prop :=
  φ_h ∈ periodicCGSpace M k ∧
    ∀ v_h ∈ periodicCGSpace M k,
      (∫ q in (0 : ℝ)..L, deriv φ_h q * deriv v_h q) = ψStar * v_h Q - pStar * deriv v_h Q

theorem isCGSingleSourceSol_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q ψStar pStar : ℝ) (φ_h : ℝ → ℝ) :
    IsCGSingleSourceSol M k Q ψStar pStar φ_h ↔
      φ_h ∈ periodicCGSpace M k ∧
        ∀ v_h ∈ periodicCGSpace M k,
          (∫ q in (0 : ℝ)..L, deriv φ_h q * deriv v_h q) =
            ψStar * v_h Q - pStar * deriv v_h Q := Iff.rfl

/-- Variational predicate for the $N_p$-particle periodic CG problem:
$\varphi_h \in V_h^{(k)}$ and
$\int_0^L \varphi_h'(q) v_h'(q)\,dq =
  \sum_{a=1}^{N_p}\bigl(\psi_a^{\ast} v_h(Q_a) - p_a^{\ast} v_h'(Q_a)\bigr)$
for all $v_h \in V_h^{(k)}$. -/
def IsCGMultiParticleSol {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (Q ψStar pStar : Fin N_p → ℝ) (φ_h : ℝ → ℝ) : Prop :=
  φ_h ∈ periodicCGSpace M k ∧
    ∀ v_h ∈ periodicCGSpace M k,
      (∫ q in (0 : ℝ)..L, deriv φ_h q * deriv v_h q) =
        ∑ a : Fin N_p, (ψStar a * v_h (Q a) - pStar a * deriv v_h (Q a))

theorem isCGMultiParticleSol_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (Q ψStar pStar : Fin N_p → ℝ) (φ_h : ℝ → ℝ) :
    IsCGMultiParticleSol M k Q ψStar pStar φ_h ↔
      φ_h ∈ periodicCGSpace M k ∧
        ∀ v_h ∈ periodicCGSpace M k,
          (∫ q in (0 : ℝ)..L, deriv φ_h q * deriv v_h q) =
            ∑ a : Fin N_p, (ψStar a * v_h (Q a) - pStar a * deriv v_h (Q a)) := Iff.rfl

/-- The constant background term $-n_0 \int_0^L v_h\,dq$ vanishes identically on $V_h^{(k)}$. -/
theorem background_term_eq_zero_of_mem_periodicCGSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) (n₀ : ℝ) {v_h : ℝ → ℝ} (hv_h : v_h ∈ periodicCGSpace M k) :
    n₀ * (∫ q in (0 : ℝ)..L, v_h q) = 0 := by
  rw [hv_h.2, mul_zero]

/-- Unique monopole continuous Galerkin approximation $\varphi_h^M \in V_h^{(k)}$. -/
noncomputable def cgMonopoleApprox {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q ψStar : ℝ) : ℝ → ℝ :=
  (dirichletRieszEquiv M k (monopoleRHSFunctional M k Q ψStar)).1

/-- Unique dipole continuous Galerkin approximation $\varphi_h^D \in V_h^{(k)}$ for a non-nodal
particle $Q \in [0, L)$. -/
noncomputable def cgDipoleApprox {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) : ℝ → ℝ :=
  (dirichletRieszEquiv M k (dipoleRHSFunctional M k Q hQ hnode pStar)).1

/-- Unique single-source continuous Galerkin approximation $\varphi_h \in V_h^{(k)}$ for a
non-nodal particle $Q \in [0, L)$. -/
noncomputable def cgSingleSourceApprox {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (ψStar pStar : ℝ) : ℝ → ℝ :=
  (dirichletRieszEquiv M k
    (monopoleRHSFunctional M k Q ψStar + dipoleRHSFunctional M k Q hQ hnode pStar)).1

/-- Unique multi-particle continuous Galerkin approximation $\varphi_h \in V_h^{(k)}$ for $N_p$
non-nodal particles $Q_a \in [0, L)$. -/
noncomputable def cgMultiParticleApprox {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) : ℝ → ℝ :=
  (dirichletRieszEquiv M k
    (∑ a : Fin N_p,
      (monopoleRHSFunctional M k (Q a) (ψStar a) +
        dipoleRHSFunctional M k (Q a) (hQ a) (hnode a) (pStar a)))).1

theorem cgMonopoleApprox_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (Q ψStar : ℝ) :
    cgMonopoleApprox M k Q ψStar ∈ periodicCGSpace M k :=
  (dirichletRieszEquiv M k (monopoleRHSFunctional M k Q ψStar)).2

theorem cgDipoleApprox_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) :
    cgDipoleApprox M k Q hQ hnode pStar ∈ periodicCGSpace M k :=
  (dirichletRieszEquiv M k (dipoleRHSFunctional M k Q hQ hnode pStar)).2

theorem cgSingleSourceApprox_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (ψStar pStar : ℝ) :
    cgSingleSourceApprox M k Q hQ hnode ψStar pStar ∈ periodicCGSpace M k :=
  (dirichletRieszEquiv M k _).2

theorem cgMultiParticleApprox_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) :
    cgMultiParticleApprox M k Q hQ hnode ψStar pStar ∈ periodicCGSpace M k :=
  (dirichletRieszEquiv M k _).2

theorem cgMonopoleApprox_variational {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q ψStar : ℝ) {v_h : ℝ → ℝ} (hv_h : v_h ∈ periodicCGSpace M k) :
    (∫ q in (0 : ℝ)..L, deriv (cgMonopoleApprox M k Q ψStar) q * deriv v_h q) =
      ψStar * v_h Q :=
  dirichletForm_dirichletRieszEquiv M k (monopoleRHSFunctional M k Q ψStar) ⟨v_h, hv_h⟩

theorem cgDipoleApprox_variational {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) {v_h : ℝ → ℝ}
    (hv_h : v_h ∈ periodicCGSpace M k) :
    (∫ q in (0 : ℝ)..L, deriv (cgDipoleApprox M k Q hQ hnode pStar) q * deriv v_h q) =
      -pStar * deriv v_h Q :=
  dirichletForm_dirichletRieszEquiv M k (dipoleRHSFunctional M k Q hQ hnode pStar) ⟨v_h, hv_h⟩

theorem isCGSingleSourceSol_cgSingleSourceApprox {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (ψStar pStar : ℝ) :
    IsCGSingleSourceSol M k Q ψStar pStar (cgSingleSourceApprox M k Q hQ hnode ψStar pStar) := by
  refine ⟨cgSingleSourceApprox_mem M k Q hQ hnode ψStar pStar, fun v_h hv_h ↦ ?_⟩
  have h := dirichletForm_dirichletRieszEquiv M k
    (monopoleRHSFunctional M k Q ψStar + dipoleRHSFunctional M k Q hQ hnode pStar) ⟨v_h, hv_h⟩
  change
      ∫ q in (0 : ℝ)..L, deriv (cgSingleSourceApprox M k Q hQ hnode ψStar pStar) q * deriv v_h q =
    ψStar * v_h Q - pStar * deriv v_h Q
  rw [← dirichletForm_def]
  change dirichletForm L (dirichletRieszEquiv M k
    (monopoleRHSFunctional M k Q ψStar + dipoleRHSFunctional M k Q hQ hnode pStar)).1 v_h = _
  rw [h]
  change monopoleRHSFunctional M k Q ψStar ⟨v_h, hv_h⟩ +
    dipoleRHSFunctional M k Q hQ hnode pStar ⟨v_h, hv_h⟩ = ψStar * v_h Q - pStar * deriv v_h Q
  dsimp [monopoleRHSFunctional, dipoleRHSFunctional]
  ring

theorem eq_cgSingleSourceApprox_of_isCGSingleSourceSol {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (ψStar pStar : ℝ)
    {φ_h : ℝ → ℝ} (hsol : IsCGSingleSourceSol M k Q ψStar pStar φ_h) :
    φ_h = cgSingleSourceApprox M k Q hQ hnode ψStar pStar := by
  have hsub := eq_dirichletRieszEquiv_of_forall M k
    (monopoleRHSFunctional M k Q ψStar + dipoleRHSFunctional M k Q hQ hnode pStar)
    (u := ⟨φ_h, hsol.1⟩) fun v ↦ by
      rw [dirichletForm_def, hsol.2 v.1 v.2]
      dsimp [monopoleRHSFunctional, dipoleRHSFunctional]
      ring
  exact congrArg Subtype.val hsub

/-- **Existence and uniqueness** of the single-source Galerkin solution
$\varphi_h \in V_h^{(k)}$. -/
theorem existsUnique_cgSingleSourceSol {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (ψStar pStar : ℝ) :
    ∃! φ_h : ℝ → ℝ, IsCGSingleSourceSol M k Q ψStar pStar φ_h :=
  ⟨cgSingleSourceApprox M k Q hQ hnode ψStar pStar,
    isCGSingleSourceSol_cgSingleSourceApprox M k Q hQ hnode ψStar pStar,
    fun _ hsol ↦ eq_cgSingleSourceApprox_of_isCGSingleSourceSol M k Q hQ hnode ψStar pStar hsol⟩

theorem eq_cgDipoleApprox_of_variational {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (pStar : ℝ) {φ_h : ℝ → ℝ}
    (hmem : φ_h ∈ periodicCGSpace M k)
    (hvar : ∀ v_h ∈ periodicCGSpace M k,
      (∫ q in (0 : ℝ)..L, deriv φ_h q * deriv v_h q) = -pStar * deriv v_h Q) :
    φ_h = cgDipoleApprox M k Q hQ hnode pStar :=
  congrArg Subtype.val <| eq_dirichletRieszEquiv_of_forall M k
    (dipoleRHSFunctional M k Q hQ hnode pStar) (u := ⟨φ_h, hmem⟩) fun v ↦ hvar v.1 v.2

/-- Monopole-dipole superposition of the single-source CG solution:
$\varphi_h = \varphi_h^M + \varphi_h^D$. -/
theorem cgSingleSourceApprox_eq_add {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (ψStar pStar : ℝ) :
    cgSingleSourceApprox M k Q hQ hnode ψStar pStar =
      cgMonopoleApprox M k Q ψStar + cgDipoleApprox M k Q hQ hnode pStar := by
  simp only [cgSingleSourceApprox, cgMonopoleApprox, cgDipoleApprox, map_add, Submodule.coe_add]

theorem isCGMultiParticleSol_cgMultiParticleApprox {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) :
    IsCGMultiParticleSol M k Q ψStar pStar (cgMultiParticleApprox M k Q hQ hnode ψStar pStar) := by
  refine ⟨cgMultiParticleApprox_mem M k Q hQ hnode ψStar pStar, fun v_h hv_h ↦ ?_⟩
  have h := dirichletForm_dirichletRieszEquiv M k
    (∑ a : Fin N_p,
      (monopoleRHSFunctional M k (Q a) (ψStar a) +
        dipoleRHSFunctional M k (Q a) (hQ a) (hnode a) (pStar a))) ⟨v_h, hv_h⟩
  change ∫ q in (0 : ℝ)..L,
      deriv (cgMultiParticleApprox M k Q hQ hnode ψStar pStar) q * deriv v_h q =
    ∑ a : Fin N_p, (ψStar a * v_h (Q a) - pStar a * deriv v_h (Q a))
  rw [← dirichletForm_def]
  dsimp only [cgMultiParticleApprox]
  rw [h, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp [monopoleRHSFunctional, dipoleRHSFunctional]
  ring

/-- **Existence and uniqueness** of the multi-particle periodic CG solution
$\varphi_h \in V_h^{(k)}$. -/
theorem existsUnique_cgMultiParticleSol {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) :
    ∃! φ_h : ℝ → ℝ, IsCGMultiParticleSol M k Q ψStar pStar φ_h := by
  refine ⟨cgMultiParticleApprox M k Q hQ hnode ψStar pStar,
    isCGMultiParticleSol_cgMultiParticleApprox M k Q hQ hnode ψStar pStar, fun φ_h hsol ↦ ?_⟩
  have hsub := eq_dirichletRieszEquiv_of_forall M k
    (∑ a : Fin N_p,
      (monopoleRHSFunctional M k (Q a) (ψStar a) +
        dipoleRHSFunctional M k (Q a) (hQ a) (hnode a) (pStar a)))
    (u := ⟨φ_h, hsol.1⟩) fun v ↦ by
      rw [dirichletForm_def, hsol.2 v.1 v.2, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [monopoleRHSFunctional, dipoleRHSFunctional]
      ring
  exact congrArg Subtype.val hsub

/-- Multi-particle superposition of the discrete CG solution:
`cgMultiParticleApprox` is the sum of the per-particle `cgSingleSourceApprox` solutions. -/
theorem cgMultiParticleApprox_eq_sum {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) (q : ℝ) :
    cgMultiParticleApprox M k Q hQ hnode ψStar pStar q =
      ∑ a : Fin N_p, cgSingleSourceApprox M k (Q a) (hQ a) (hnode a) (ψStar a) (pStar a) q := by
  have hmap : cgMultiParticleApprox M k Q hQ hnode ψStar pStar =
      ∑ a : Fin N_p, cgSingleSourceApprox M k (Q a) (hQ a) (hnode a) (ψStar a) (pStar a) := by
    simp only [cgMultiParticleApprox, cgSingleSourceApprox, map_sum,
      Submodule.coe_sum]
  rw [hmap, Finset.sum_apply]

end Papers.arxiv_2605_21794
