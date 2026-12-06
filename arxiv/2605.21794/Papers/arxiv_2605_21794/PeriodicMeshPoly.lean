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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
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
# Periodic Finite Element Mesh and Polynomial $L^\infty$–$L^2$ Inverse Inequalities

This module formalizes under standard Lean axioms the periodic finite element partition
$\mathcal{T}_h$, elementwise integral additivity, non-nodal particle localization, uniform and
quasi-uniform meshes, and univariate polynomial $L^\infty$–$L^2$ inverse inequalities on full and
half elements for `arXiv:2605.21794v1`.

## Main declarations

- `Papers.arxiv_2605_21794.PeriodicMesh`, `Papers.arxiv_2605_21794.uniformPeriodicMesh`:
  periodic mesh $\mathcal{T}_h = \{0 = q_0 < \dots < q_N = L\}$, element intervals and lengths,
  mesh size $h$, non-nodal particle characterization, quasi-uniformity, and uniform partitions.
- `Papers.arxiv_2605_21794.poly_eq_zero_of_eval_eq_zero_on_Icc`,
  `Papers.arxiv_2605_21794.exists_poly_sup_le_l2_on_Icc`,
  `Papers.arxiv_2605_21794.exists_poly_sup_le_half_l2_on_Icc`: univariate polynomial
  uniqueness and $L^\infty$–$L^2$ inverse inequalities on $[a, b]$ and on both half-intervals
  $[a, (a+b)/2]$ and $[(a+b)/2, b]$.

## Source correspondence

- `main.tex`, Section 5:
  periodic finite element partition $\mathcal{T}_h$ and non-nodal particle cell membership.
- `numerical-analysis.tex`, Section 6:
  quasi-uniform mesh assumptions and polynomial $L^\infty$–$L^2$ inverse estimates on full and
  half elements.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_21794

open Filter MeasureTheory Set
open scoped ENNReal NNReal Polynomial Topology

/-! ### Periodic finite element mesh $\mathcal{T}_h$ -/

/-- Partition $\mathcal{T}_h = \{0 = q_0 < q_1 < \dots < q_N = L\}$ of $[0, L]$ into $N \ge 1$
mesh elements. -/
@[ext]
structure PeriodicMesh (L : ℝ) (N : ℕ) where
  /-- Positivity of the periodic domain length $L > 0$. -/
  pos_L : 0 < L
  /-- Nonemptiness of the element partition ($N \ge 1$). -/
  one_le_N : 1 ≤ N
  /-- Ordered mesh node coordinates $q_0, \dots, q_N \in [0, L]$. -/
  nodes : Fin (N + 1) → ℝ
  /-- Left endpoint condition $q_0 = 0$. -/
  nodes_zero : nodes 0 = 0
  /-- Right endpoint condition $q_N = L$. -/
  nodes_last : nodes (Fin.last N) = L
  /-- Strict monotonicity $q_0 < q_1 < \dots < q_N$. -/
  strictMono_nodes : StrictMono nodes

/-- Closed element interval $e_i = [q_i, q_{i+1}]$ for $i \in \{0, \dots, N - 1\}$. -/
def PeriodicMesh.elemIcc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) : Set ℝ :=
  Icc (M.nodes i.castSucc) (M.nodes i.succ)

/-- Open element interval $(q_i, q_{i+1})$ for $i \in \{0, \dots, N - 1\}$. -/
def PeriodicMesh.elemIoo {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) : Set ℝ :=
  Ioo (M.nodes i.castSucc) (M.nodes i.succ)

/-- Element length $h_i = q_{i+1} - q_i$. -/
def PeriodicMesh.elemLen {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) : ℝ :=
  M.nodes i.succ - M.nodes i.castSucc

theorem PeriodicMesh.elemIcc_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) :
    M.elemIcc i = Icc (M.nodes i.castSucc) (M.nodes i.succ) := by
  simp [PeriodicMesh.elemIcc]

theorem PeriodicMesh.elemIoo_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) :
    M.elemIoo i = Ioo (M.nodes i.castSucc) (M.nodes i.succ) := by
  simp [PeriodicMesh.elemIoo]

theorem PeriodicMesh.elemLen_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) :
    M.elemLen i = M.nodes i.succ - M.nodes i.castSucc := by
  simp [PeriodicMesh.elemLen]

theorem PeriodicMesh.nodes_castSucc_lt_succ {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) :
    M.nodes i.castSucc < M.nodes i.succ :=
  M.strictMono_nodes i.castSucc_lt_succ

theorem PeriodicMesh.elemLen_pos {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) :
    0 < M.elemLen i := by
  rw [M.elemLen_def]
  exact sub_pos.mpr (M.nodes_castSucc_lt_succ i)

theorem PeriodicMesh.nodes_nonneg {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin (N + 1)) :
    0 ≤ M.nodes j := by
  rw [← M.nodes_zero]
  exact M.strictMono_nodes.monotone (Fin.zero_le j)

theorem PeriodicMesh.nodes_le_L {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin (N + 1)) :
    M.nodes j ≤ L := by
  have h : M.nodes j ≤ M.nodes (Fin.last N) := M.strictMono_nodes.monotone (Fin.le_last j)
  rwa [M.nodes_last] at h

theorem PeriodicMesh.elemIcc_subset_Icc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) :
    M.elemIcc i ⊆ Icc 0 L := by
  rw [M.elemIcc_def]
  exact fun _ hq ↦ ⟨(M.nodes_nonneg i.castSucc).trans hq.1, hq.2.trans (M.nodes_le_L i.succ)⟩

theorem PeriodicMesh.elemIoo_subset_elemIcc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) :
    M.elemIoo i ⊆ M.elemIcc i := by
  rw [M.elemIoo_def, M.elemIcc_def]
  exact Ioo_subset_Icc_self

private lemma fin_sum_succ_sub_castSucc (n : ℕ) (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun j ↦ f j.castSucc)
      have h1 : (∑ x : Fin n, (f x.castSucc.succ - f x.castSucc.castSucc)) =
          ∑ x : Fin n, (f x.succ.castSucc - f x.castSucc.castSucc) := rfl
      rw [h1, hih]
      have hl : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      rw [hl]
      change f (Fin.last n).castSucc - f 0 + (f (Fin.last (n + 1)) - f (Fin.last n).castSucc) =
        f (Fin.last (n + 1)) - f 0
      ring

/-- Telescoping partition identity $\sum_{i=0}^{N-1} h_i = L$. -/
theorem PeriodicMesh.sum_elemLen {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) :
    (∑ i : Fin N, M.elemLen i) = L := by
  simp only [elemLen_def, fin_sum_succ_sub_castSucc, M.nodes_last, M.nodes_zero, sub_zero]

/-- Elementwise additive decomposition of an interval integral over $[0, L]$. -/
theorem PeriodicMesh.integral_zero_to_L_eq_sum_elem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 L) :
    (∫ q in (0 : ℝ)..L, g q) =
      ∑ i : Fin N, ∫ q in M.nodes i.castSucc..M.nodes i.succ, g q := by
  have hsub : ∀ j₁ j₂ : Fin (N + 1), j₁ ≤ j₂ →
      IntervalIntegrable g volume (M.nodes j₁) (M.nodes j₂) := by
    intro j₁ j₂ hj
    refine hg.mono_set ?_
    rw [uIcc_of_le (M.strictMono_nodes.monotone hj), uIcc_of_le M.pos_L.le]
    exact fun x hx ↦ ⟨(M.nodes_nonneg j₁).trans hx.1, hx.2.trans (M.nodes_le_L j₂)⟩
  have hstep : ∀ (m : ℕ) (hm : m ≤ N),
      (∫ q in M.nodes 0..M.nodes ⟨m, Nat.lt_succ_of_le hm⟩, g q) =
        ∑ i : Fin m, ∫ q in M.nodes ⟨i.1, Nat.lt_succ_of_lt (lt_of_lt_of_le i.2 hm)⟩..
          M.nodes ⟨i.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le i.2 hm)⟩, g q := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have hm' : m ≤ N := Nat.le_of_succ_le hm
        rw [Fin.sum_univ_castSucc]
        have hih_eq : (∑ x : Fin m,
            ∫ q in M.nodes ⟨(x.castSucc : Fin (m + 1)).1,
              Nat.lt_succ_of_lt (lt_of_lt_of_le (x.castSucc).2 hm)⟩..
              M.nodes ⟨(x.castSucc : Fin (m + 1)).1 + 1,
              Nat.succ_lt_succ (lt_of_lt_of_le (x.castSucc).2 hm)⟩, g q) =
            ∑ i : Fin m, ∫ q in M.nodes ⟨i.1, Nat.lt_succ_of_lt (lt_of_lt_of_le i.2 hm')⟩..
              M.nodes ⟨i.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le i.2 hm')⟩, g q := rfl
        rw [hih_eq, ← ih hm']
        have hlast_eq : (⟨(Fin.last m).1, Nat.lt_succ_of_lt (lt_of_lt_of_le (Fin.last m).2 hm)⟩ :
            Fin (N + 1)) = ⟨m, Nat.lt_succ_of_le hm'⟩ := by ext; simp
        have hsucc_eq : (⟨(Fin.last m).1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le (Fin.last m).2 hm)⟩ :
            Fin (N + 1)) = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := by ext; simp
        rw [hlast_eq, hsucc_eq]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 ⟨m, Nat.lt_succ_of_le hm'⟩ (Fin.zero_le _))
          (hsub ⟨m, Nat.lt_succ_of_le hm'⟩ ⟨m + 1, Nat.lt_succ_of_le hm⟩
            (Fin.mk_le_mk.mpr (Nat.le_succ m)))).symm
  have hN := hstep N le_rfl
  have hlastN : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
  rw [M.nodes_zero, hlastN, M.nodes_last] at hN
  rw [hN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- Maximum element length $h = \max_{0 \le i < N} h_i$. -/
def PeriodicMesh.meshSize {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) : ℝ :=
  Finset.univ.sup' ⟨⟨0, M.one_le_N⟩, Finset.mem_univ _⟩ M.elemLen

theorem PeriodicMesh.meshSize_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) :
    M.meshSize = Finset.univ.sup' ⟨⟨0, M.one_le_N⟩, Finset.mem_univ _⟩ M.elemLen := by
  simp [PeriodicMesh.meshSize]

theorem PeriodicMesh.elemLen_le_meshSize {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i : Fin N) :
    M.elemLen i ≤ M.meshSize := by
  rw [M.meshSize_def]
  exact Finset.le_sup' M.elemLen (Finset.mem_univ i)

theorem PeriodicMesh.meshSize_pos {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) :
    0 < M.meshSize :=
  (M.elemLen_pos ⟨0, M.one_le_N⟩).trans_le (M.elemLen_le_meshSize _)

theorem PeriodicMesh.meshSize_le_L {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) :
    M.meshSize ≤ L := by
  rw [M.meshSize_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have h0 := M.nodes_nonneg i.castSucc
  have hL := M.nodes_le_L i.succ
  rw [elemLen_def]
  linarith

/-- Predicate asserting that $q \in \mathbb{R}$ coincides with one of the mesh nodes
$q_0, \dots, q_N$. -/
def PeriodicMesh.IsMeshNode {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (q : ℝ) : Prop :=
  ∃ j : Fin (N + 1), M.nodes j = q

theorem PeriodicMesh.isMeshNode_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (q : ℝ) :
    M.IsMeshNode q ↔ ∃ j : Fin (N + 1), M.nodes j = q := Iff.rfl

theorem PeriodicMesh.disjoint_elemIoo {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {i₁ i₂ : Fin N}
    (hne : i₁ ≠ i₂) : Disjoint (M.elemIoo i₁) (M.elemIoo i₂) := by
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  rw [M.elemIoo_def] at hq₁ hq₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i₁.succ ≤ i₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have hnodes := M.strictMono_nodes.monotone hle
    linarith [hq₁.2, hq₂.1]
  · have hle : i₂.succ ≤ i₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have hnodes := M.strictMono_nodes.monotone hle
    linarith [hq₂.2, hq₁.1]

/-- Every point $q \in [0, L)$ lies in a unique half-open element $[q_i, q_{i+1})$. -/
theorem PeriodicMesh.existsUnique_mem_Ico {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {q : ℝ}
    (hq : q ∈ Ico 0 L) :
    ∃! i : Fin N, q ∈ Ico (M.nodes i.castSucc) (M.nodes i.succ) := by
  classical
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun j ↦ M.nodes j ≤ q
  have h0_mem : (0 : Fin (N + 1)) ∈ S := by
    simp [S, M.nodes_zero, hq.1]
  let j_max : Fin (N + 1) := S.max' ⟨0, h0_mem⟩
  have hj_le : M.nodes j_max ≤ q := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0_mem⟩)).2
  have hj_ne_last : j_max ≠ Fin.last N := by
    intro hEq
    rw [hEq, M.nodes_last] at hj_le
    linarith [hq.2]
  have hj_lt_N : j_max.1 < N := Nat.lt_of_le_of_ne (Fin.le_last j_max) (by
    intro hEq; exact hj_ne_last (Fin.ext hEq))
  let i₀ : Fin N := ⟨j_max.1, hj_lt_N⟩
  have hi₀_cast : i₀.castSucc = j_max := Fin.ext rfl
  have hlt_succ : q < M.nodes i₀.succ := by
    by_contra hnot
    push Not at hnot
    have hmem_succ : i₀.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle_max : i₀.succ ≤ j_max := Finset.le_max' S i₀.succ hmem_succ
    rw [← hi₀_cast] at hle_max
    exact absurd hle_max (not_le.mpr i₀.castSucc_lt_succ)
  refine ⟨i₀, ⟨by rwa [hi₀_cast], hlt_succ⟩, fun i hi ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i.succ ≤ i₀.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have hnodes := M.strictMono_nodes.monotone hle
    rw [hi₀_cast] at hnodes
    linarith [hi.2, hj_le]
  · have hle : i₀.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have hnodes := M.strictMono_nodes.monotone hle
    linarith [hi.1, hlt_succ]

/-- Every point $q \in [0, L]$ belongs to at least one closed element $e_i$. -/
theorem PeriodicMesh.exists_mem_elemIcc_of_mem_Icc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {q : ℝ}
    (hq : q ∈ Icc 0 L) : ∃ i : Fin N, q ∈ M.elemIcc i := by
  rcases eq_or_lt_of_le hq.2 with rfl | hlt
  · refine ⟨⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩, ?_⟩
    have hsucc : (⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩ : Fin N).succ = Fin.last N := by
      ext; simp [M.one_le_N]
    rw [elemIcc_def, hsucc, M.nodes_last]
    exact ⟨M.nodes_le_L _, le_rfl⟩
  · obtain ⟨i, hi, _⟩ := M.existsUnique_mem_Ico ⟨hq.1, hlt⟩
    refine ⟨i, ?_⟩
    rw [M.elemIcc_def]
    exact ⟨hi.1, hi.2.le⟩

/-- For $Q \in [0, L)$, $Q$ is not a mesh node if and only if $Q$ lies strictly inside a unique
open element $(q_i, q_{i+1})$. -/
theorem PeriodicMesh.not_isMeshNode_iff_existsUnique_elemIoo {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    {Q : ℝ} (hQ : Q ∈ Ico 0 L) :
    ¬ M.IsMeshNode Q ↔ ∃! i : Fin N, Q ∈ M.elemIoo i := by
  constructor
  · intro hnot
    obtain ⟨i, hi, _⟩ := M.existsUnique_mem_Ico hQ
    have hne : M.nodes i.castSucc ≠ Q := fun hEq ↦ hnot ⟨i.castSucc, hEq⟩
    have hmem : Q ∈ M.elemIoo i := by
      rw [M.elemIoo_def]; exact ⟨lt_of_le_of_ne hi.1 hne, hi.2⟩
    refine ⟨i, hmem, fun i' hi' ↦ ?_⟩
    by_contra hne'
    exact Set.disjoint_left.mp (M.disjoint_elemIoo hne') hi' hmem
  · rintro ⟨i, hi, _⟩ ⟨j, rfl⟩
    rw [M.elemIoo_def] at hi
    rcases le_or_gt j i.castSucc with hle | hgt
    · have hnodes := M.strictMono_nodes.monotone hle
      linarith [hi.1]
    · have hge : i.succ ≤ j := by
        change i.1 + 1 ≤ j.1
        change i.1 < j.1 at hgt
        omega
      have hnodes := M.strictMono_nodes.monotone hge
      linarith [hi.2]

/-- Unique element index $i_Q \in \{0, \dots, N - 1\}$ containing a non-nodal particle
$Q \in [0, L)$. -/
noncomputable def PeriodicMesh.elemOf {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {Q : ℝ}
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) : Fin N :=
  ((M.not_isMeshNode_iff_existsUnique_elemIoo hQ).mp hnode).choose

theorem PeriodicMesh.mem_elemIoo_elemOf {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {Q : ℝ}
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) :
    Q ∈ M.elemIoo (M.elemOf hQ hnode) :=
  ((M.not_isMeshNode_iff_existsUnique_elemIoo hQ).mp hnode).choose_spec.1

theorem PeriodicMesh.elemOf_unique {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {Q : ℝ}
    (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) {i : Fin N} (hi : Q ∈ M.elemIoo i) :
    i = M.elemOf hQ hnode :=
  ((M.not_isMeshNode_iff_existsUnique_elemIoo hQ).mp hnode).choose_spec.2 i hi

/-- Quasi-uniformity condition $\rho h \le h_i$ for all elements $i$ with $\rho > 0$. -/
def PeriodicMesh.IsQuasiUniform {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ i : Fin N, ρ * M.meshSize ≤ M.elemLen i

theorem PeriodicMesh.isQuasiUniform_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (ρ : ℝ) :
    M.IsQuasiUniform ρ ↔ 0 < ρ ∧ ∀ i : Fin N, ρ * M.meshSize ≤ M.elemLen i := Iff.rfl

/-- Canonical uniform periodic mesh on $[0, L]$ with $N \ge 1$ elements of equal length $L / N$. -/
noncomputable def uniformPeriodicMesh (L : ℝ) (N : ℕ) (hL : 0 < L) (hN : 1 ≤ N) :
    PeriodicMesh L N where
  pos_L := hL
  one_le_N := hN
  nodes j := (j : ℝ) * L / (N : ℝ)
  nodes_zero := by simp
  nodes_last := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Fin.last, mul_div_cancel_left₀ L hN0]
  strictMono_nodes := by
    intro j₁ j₂ hlt
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hlt
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hj hL) hN_pos

@[simp, grind =]
theorem uniformPeriodicMesh_nodes (L : ℝ) (N : ℕ) (hL : 0 < L) (hN : 1 ≤ N)
    (j : Fin (N + 1)) :
    (uniformPeriodicMesh L N hL hN).nodes j = (j : ℝ) * L / (N : ℝ) := by
  simp [uniformPeriodicMesh]

@[simp, grind =]
theorem uniformPeriodicMesh_elemLen (L : ℝ) (N : ℕ) (hL : 0 < L) (hN : 1 ≤ N) (i : Fin N) :
    (uniformPeriodicMesh L N hL hN).elemLen i = L / (N : ℝ) := by
  rw [PeriodicMesh.elemLen_def, uniformPeriodicMesh_nodes, uniformPeriodicMesh_nodes]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

@[simp, grind =]
theorem uniformPeriodicMesh_meshSize (L : ℝ) (N : ℕ) (hL : 0 < L) (hN : 1 ≤ N) :
    (uniformPeriodicMesh L N hL hN).meshSize = L / (N : ℝ) := by
  apply le_antisymm
  · rw [PeriodicMesh.meshSize_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [uniformPeriodicMesh_elemLen]
  · have hle := (uniformPeriodicMesh L N hL hN).elemLen_le_meshSize ⟨0, hN⟩
    rwa [uniformPeriodicMesh_elemLen] at hle

theorem isQuasiUniform_uniformPeriodicMesh (L : ℝ) (N : ℕ) (hL : 0 < L) (hN : 1 ≤ N) :
    (uniformPeriodicMesh L N hL hN).IsQuasiUniform 1 := by
  refine ⟨zero_lt_one, fun i ↦ ?_⟩
  rw [one_mul, uniformPeriodicMesh_meshSize, uniformPeriodicMesh_elemLen]

/-! ### Univariate polynomial uniqueness and $L^\infty$–$L^2$ inverse inequalities -/

/-- A univariate real polynomial vanishing on a nontrivial closed interval $[a, b]$ ($a < b$) is
identically zero. -/
theorem poly_eq_zero_of_eval_eq_zero_on_Icc {a b : ℝ} (hab : a < b) {p : Polynomial ℝ}
    (h : ∀ q ∈ Icc a b, p.eval q = 0) : p = 0 := by
  classical
  by_contra hp
  let m : ℕ := p.natDegree + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let pts : Fin m ↪ ℝ :=
    { toFun := fun r ↦ a + ((r : ℝ) / (m : ℝ)) * (b - a)
      inj' := fun r₁ r₂ hEq ↦ by
        have h1 : ((r₁ : ℝ) / (m : ℝ)) * (b - a) = ((r₂ : ℝ) / (m : ℝ)) * (b - a) := by
          linarith
        have h2 : (r₁ : ℝ) / (m : ℝ) = (r₂ : ℝ) / (m : ℝ) := mul_right_cancel₀ hba_ne h1
        have h3 : (r₁ : ℝ) = (r₂ : ℝ) := (div_left_inj₀ hm_pos.ne').mp h2
        exact Fin.ext (Nat.cast_injective h3) }
  have hsub : Finset.univ.map pts ⊆ p.roots.toFinset := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨r, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    refine h (pts r) ?_
    have hr0 : 0 ≤ (r : ℝ) / (m : ℝ) := by positivity
    have hr1 : (r : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      exact_mod_cast (Nat.le_of_lt r.2)
    have hmul0 : 0 ≤ ((r : ℝ) / (m : ℝ)) * (b - a) := mul_nonneg hr0 (sub_pos.mpr hab).le
    have hmul1 : ((r : ℝ) / (m : ℝ)) * (b - a) ≤ b - a :=
      mul_le_of_le_one_left (sub_pos.mpr hab).le hr1
    change a ≤ a + ((r : ℝ) / (m : ℝ)) * (b - a) ∧ a + ((r : ℝ) / (m : ℝ)) * (b - a) ≤ b
    exact ⟨by linarith, by linarith⟩
  have hcard1 : m ≤ p.roots.toFinset.card := by
    simpa [Finset.card_map] using Finset.card_le_card hsub
  have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  omega

/-- Two real polynomials agreeing on a nontrivial closed interval $[a, b]$ ($a < b$) are equal. -/
theorem poly_eq_of_eval_eq_on_Icc {a b : ℝ} (hab : a < b) {p₁ p₂ : Polynomial ℝ}
    (h : ∀ q ∈ Icc a b, p₁.eval q = p₂.eval q) : p₁ = p₂ :=
  sub_eq_zero.mp <| poly_eq_zero_of_eval_eq_zero_on_Icc hab fun q hq ↦ by
    rw [Polynomial.eval_sub, h q hq, sub_self]

/-- Unified reference-interval polynomial $L^\infty$–$L^2$ inverse inequality: for any degree
$m \in \mathbb{N}$ and any nontrivial subinterval $[\alpha, \beta] \subseteq [0, 1]$
($\alpha < \beta$), the $L^\infty([0, 1])$ norm on $\mathbb{P}_m$ is controlled by the
$L^2([\alpha, \beta])$ norm. -/
private lemma exists_poly_unit_sup_le_subinterval_l2 (m : ℕ) {α β : ℝ} (hαβ : α < β) :
    ∃ B > 0, ∀ p ∈ Polynomial.degreeLE ℝ m, ∀ t ∈ Icc (0 : ℝ) 1,
      |p.eval t| ≤ B * Real.sqrt (∫ u in α..β, (p.eval u) ^ 2) := by
  let V := Fin (m + 1) → ℝ
  let e : Polynomial.degreeLT ℝ (m + 1) ≃ₗ[ℝ] V := Polynomial.degreeLTEquiv ℝ (m + 1)
  let P : V → Polynomial ℝ := fun c ↦ (e.symm c).1
  have hP_eval : ∀ (c : V) (x : ℝ), (P c).eval x = ∑ j : Fin (m + 1), c j * x ^ (j : ℕ) := by
    intro c x
    have h := Polynomial.eval_eq_sum_degreeLTEquiv (e.symm c).2 x
    simpa [P, e] using h
  have hP_sup : ∀ (c : V) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      |(P c).eval t| ≤ ((m : ℝ) + 1) * ‖c‖ := by
    intro c t ht
    rw [hP_eval]
    calc |∑ j : Fin (m + 1), c j * t ^ (j : ℕ)|
        ≤ ∑ j : Fin (m + 1), |c j * t ^ (j : ℕ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (m + 1), ‖c‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_pow, abs_of_nonneg ht.1]
          have hpow : t ^ (j : ℕ) ≤ 1 := pow_le_one₀ ht.1 ht.2
          calc |c j| * t ^ (j : ℕ)
              ≤ |c j| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
            _ = ‖c j‖ := by rw [mul_one, Real.norm_eq_abs]
            _ ≤ ‖c‖ := norm_le_pi_norm c j
      _ = ((m : ℝ) + 1) * ‖c‖ := by simp [Nat.cast_add, Nat.cast_one]
  let Φ : V → ℝ := fun c ↦ ∫ u in α..β, ((P c).eval u) ^ 2
  have hΦ_eq : ∀ c : V, Φ c =
      ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
        c j * c l * (∫ u in α..β, u ^ ((j : ℕ) + (l : ℕ))) := by
    intro c
    dsimp only [Φ]
    have hexp : (fun u : ℝ ↦ ((P c).eval u) ^ 2) =
        fun u ↦ ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
          (c j * c l) * u ^ ((j : ℕ) + (l : ℕ)) := by
      ext u
      rw [hP_eval, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [pow_add]
      ring
    rw [hexp]
    have hsum1 : (∫ u in α..β, ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
        (c j * c l) * u ^ ((j : ℕ) + (l : ℕ))) =
        ∑ j : Fin (m + 1), ∫ u in α..β, ∑ l : Fin (m + 1),
          (c j * c l) * u ^ ((j : ℕ) + (l : ℕ)) := by
      refine intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin (m + 1))))
        fun j _ ↦ ?_
      have hc_inner : Continuous (fun u : ℝ ↦
          ∑ l : Fin (m + 1), (c j * c l) * u ^ ((j : ℕ) + (l : ℕ))) := by fun_prop
      exact hc_inner.intervalIntegrable α β
    rw [hsum1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum2 : (∫ u in α..β, ∑ l : Fin (m + 1),
        (c j * c l) * u ^ ((j : ℕ) + (l : ℕ))) =
        ∑ l : Fin (m + 1), ∫ u in α..β, (c j * c l) * u ^ ((j : ℕ) + (l : ℕ)) := by
      refine intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin (m + 1))))
        fun l _ ↦ ?_
      exact (continuous_const.mul (continuous_pow ((j : ℕ) + (l : ℕ)))).intervalIntegrable α β
    rw [hsum2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  have hΦ_cont : Continuous Φ := by
    have hfun : Φ = fun c : V ↦ ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
        c j * c l * (∫ u in α..β, u ^ ((j : ℕ) + (l : ℕ))) := funext hΦ_eq
    rw [hfun]
    fun_prop
  let c₀ : V := Pi.single 0 1
  have hc₀ : c₀ ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [c₀]
    rw [Pi.norm_single]
    exact norm_one
  obtain ⟨c_min, hc_sphere, hc_min⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMinOn ⟨c₀, hc₀⟩ hΦ_cont.continuousOn
  have hc_norm : ‖c_min‖ = 1 := by simpa [Metric.mem_sphere] using hc_sphere
  have hc_ne : c_min ≠ 0 := fun h0 ↦ by simp [h0] at hc_norm
  have hp_ne : P c_min ≠ 0 := by
    intro hp0
    apply hc_ne
    apply e.symm.injective
    ext1
    simpa [P] using hp0
  have hex_nz : ∃ u₀ ∈ Icc α β, 0 < ((P c_min).eval u₀) ^ 2 := by
    by_contra hall
    push Not at hall
    refine hp_ne (poly_eq_zero_of_eval_eq_zero_on_Icc hαβ fun u hu ↦ ?_)
    exact sq_eq_zero_iff.mp (le_antisymm (hall u hu) (sq_nonneg _))
  have hΦ_pos : 0 < Φ c_min := by
    have hc_cont : Continuous fun u ↦ ((P c_min).eval u) ^ 2 :=
      ((P c_min).continuous).pow 2
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hαβ
      continuousOn_const hc_cont.continuousOn (fun u _ ↦ sq_nonneg _) hex_nz
    simpa [Φ] using hlt
  let B : ℝ := ((m : ℝ) + 1) / Real.sqrt (Φ c_min)
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun p hp t ht ↦ ?_⟩
  have hp_lt : p ∈ Polynomial.degreeLT ℝ (m + 1) := by
    rwa [Polynomial.degreeLT_succ_eq_degreeLE]
  let c : V := e ⟨p, hp_lt⟩
  have hPc : P c = p := by simp [P, c]
  have hΦ_nonneg : 0 ≤ Φ c :=
    intervalIntegral.integral_nonneg hαβ.le fun u _ ↦ sq_nonneg _
  rw [← hPc]
  by_cases hc0 : c = 0
  · rw [hc0]
    have hP0 : P 0 = 0 := by simp [P]
    simp [hP0]
  · have hcn_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    let w : V := ‖c‖⁻¹ • c
    have hw_mem : w ∈ Metric.sphere (0 : V) 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hcn_pos.ne']
    have hmin_w : Φ c_min ≤ Φ w := isMinOn_iff.mp hc_min w hw_mem
    have hΦ_w : Φ w = ‖c‖⁻¹ ^ 2 * Φ c := by
      dsimp only [Φ, w, P]
      have hsmul : (fun u ↦ (((e.symm (‖c‖⁻¹ • c)).1).eval u) ^ 2) =
          fun u ↦ ‖c‖⁻¹ ^ 2 * (((e.symm c).1).eval u) ^ 2 := by
        ext u
        rw [map_smul, Submodule.coe_smul, Polynomial.eval_smul, smul_eq_mul, mul_pow]
      rw [hsmul, intervalIntegral.integral_const_mul]
    rw [hΦ_w] at hmin_w
    have hnorm_le : ‖c‖ * Real.sqrt (Φ c_min) ≤ Real.sqrt (Φ c) := by
      have hsq : (‖c‖ * Real.sqrt (Φ c_min)) ^ 2 ≤ Φ c := by
        rw [mul_pow, Real.sq_sqrt hΦ_pos.le]
        have hmul := mul_le_mul_of_nonneg_left hmin_w (sq_nonneg ‖c‖)
        have hcancel : ‖c‖ ^ 2 * (‖c‖⁻¹ ^ 2 * Φ c) = Φ c := by
          field_simp [hcn_pos.ne']
        linarith
      exact (Real.le_sqrt (by positivity) hΦ_nonneg).mpr hsq
    have hc_le : ‖c‖ ≤ Real.sqrt (Φ c) / Real.sqrt (Φ c_min) :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hΦ_pos)).mpr hnorm_le
    calc |(P c).eval t|
        ≤ ((m : ℝ) + 1) * ‖c‖ := hP_sup c ht
      _ ≤ ((m : ℝ) + 1) * (Real.sqrt (Φ c) / Real.sqrt (Φ c_min)) :=
          mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = B * Real.sqrt (Φ c) := by dsimp [B]; ring

private lemma poly_comp_affine_mem_degreeLE {m : ℕ} (a h : ℝ) {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ m) :
    p.comp (Polynomial.C a + Polynomial.C h * Polynomial.X) ∈ Polynomial.degreeLE ℝ m := by
  rw [Polynomial.mem_degreeLE] at hp ⊢
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [← Polynomial.natDegree_le_iff_degree_le] at hp ⊢
    have hdegA : (Polynomial.C a + Polynomial.C h * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le h Polynomial.X).trans (by simp)
    exact Polynomial.natDegree_comp.trans_le ((Nat.mul_le_mul_left _ hdegA).trans (by omega))

/-- **Polynomial $L^\infty$–$L^2$ inverse inequality on $[a, b]$**: for every $m \in \mathbb{N}$,
there exists $B > 0$ depending only on $m$ such that for all $a < b$, all
$w \in \mathrm{Polynomial.degreeLE}\ \mathbb{R}\ m$, and all $q \in [a, b]$,
$|w(q)| \le B (b - a)^{-1/2} \sqrt{\int_a^b w(s)^2\,ds}$. -/
theorem exists_poly_sup_le_l2_on_Icc (m : ℕ) :
    ∃ B > 0, ∀ {a b : ℝ}, a < b → ∀ {w : Polynomial ℝ}, w ∈ Polynomial.degreeLE ℝ m →
      ∀ q ∈ Icc a b,
        |w.eval q| ≤ B * (b - a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ s in a..b, (w.eval s) ^ 2) := by
  obtain ⟨B, hB_pos, hB⟩ := exists_poly_unit_sup_le_subinterval_l2 m (α := 0) (β := 1) zero_lt_one
  refine ⟨B, hB_pos, fun {a b} hab {w} hw q hq ↦ ?_⟩
  have hh_pos : 0 < b - a := sub_pos.mpr hab
  let pHat : Polynomial ℝ := w.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  have hpHat : pHat ∈ Polynomial.degreeLE ℝ m := poly_comp_affine_mem_degreeLE a (b - a) hw
  let t : ℝ := (q - a) / (b - a)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hq.1) hh_pos.le,
      (div_le_one hh_pos).mpr (by linarith [hq.2])⟩
  have heval_t : pHat.eval t = w.eval q := by
    simp only [pHat, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, t]
    rw [mul_div_cancel₀ _ hh_pos.ne', add_sub_cancel]
  have hint_eq : (∫ u in (0 : ℝ)..1, (pHat.eval u) ^ 2) =
      (b - a)⁻¹ * ∫ s in a..b, (w.eval s) ^ 2 := by
    have hfun : (fun u : ℝ ↦ (pHat.eval u) ^ 2) =
        fun u ↦ (w.eval (a + (b - a) * u)) ^ 2 := by
      ext u; simp [pHat]
    rw [hfun, intervalIntegral.integral_comp_add_mul (f := fun s ↦ (w.eval s) ^ 2) hh_pos.ne' a]
    simp [smul_eq_mul]
  have hrpow : Real.sqrt ((b - a)⁻¹) = (b - a) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hh_pos.le, Real.rpow_neg hh_pos.le]
  have h1 := hB pHat hpHat t ht
  rw [heval_t, hint_eq, Real.sqrt_mul (inv_nonneg.mpr hh_pos.le), hrpow] at h1
  linarith

/-- **Half-interval polynomial $L^\infty$–$L^2$ inverse inequality on $[a, b]$**: for every degree
$k \in \mathbb{N}$, there exists $B_{\mathrm{half}} > 0$ depending only on $k$ such that for all
$a < b$, all $p \in \mathrm{Polynomial.degreeLE}\ \mathbb{R}\ k$, and all $q \in [a, b]$, $|p(q)|$
is controlled by the $L^2$ norm on $[a, (a + b)/2]$ and also by the $L^2$ norm on
$[(a + b)/2, b]$. -/
theorem exists_poly_sup_le_half_l2_on_Icc (k : ℕ) :
    ∃ B_half > 0, ∀ {a b : ℝ}, a < b → ∀ {p : Polynomial ℝ}, p ∈ Polynomial.degreeLE ℝ k →
      ∀ q ∈ Icc a b,
        |p.eval q| ≤
          B_half * (b - a) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ s in a..((a + b) / 2), (p.eval s) ^ 2) ∧
        |p.eval q| ≤
          B_half * (b - a) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ s in ((a + b) / 2)..b, (p.eval s) ^ 2) := by
  obtain ⟨B₁, hB₁_pos, hB₁⟩ :=
    exists_poly_unit_sup_le_subinterval_l2 k (α := 0) (β := 1 / 2) (by norm_num)
  obtain ⟨B₂, hB₂_pos, hB₂⟩ :=
    exists_poly_unit_sup_le_subinterval_l2 k (α := 1 / 2) (β := 1) (by norm_num)
  let B_half : ℝ := max B₁ B₂
  refine ⟨B_half, lt_of_lt_of_le hB₁_pos (le_max_left _ _), fun {a b} hab {p} hp q hq ↦ ?_⟩
  have hh_pos : 0 < b - a := sub_pos.mpr hab
  let pHat : Polynomial ℝ := p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  have hpHat : pHat ∈ Polynomial.degreeLE ℝ k := poly_comp_affine_mem_degreeLE a (b - a) hp
  let t : ℝ := (q - a) / (b - a)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hq.1) hh_pos.le,
      (div_le_one hh_pos).mpr (by linarith [hq.2])⟩
  have heval_t : pHat.eval t = p.eval q := by
    simp only [pHat, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, t]
    rw [mul_div_cancel₀ _ hh_pos.ne', add_sub_cancel]
  have hrpow : Real.sqrt ((b - a)⁻¹) = (b - a) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hh_pos.le, Real.rpow_neg hh_pos.le]
  have hfun : (fun u : ℝ ↦ (pHat.eval u) ^ 2) = fun u ↦ (p.eval (a + (b - a) * u)) ^ 2 := by
    ext u; simp [pHat]
  constructor
  · have hint₁ : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), (pHat.eval u) ^ 2) =
        (b - a)⁻¹ * ∫ s in a..((a + b) / 2), (p.eval s) ^ 2 := by
      rw [hfun, intervalIntegral.integral_comp_add_mul (f := fun s ↦ (p.eval s) ^ 2) hh_pos.ne' a]
      have hend : a + (b - a) * (1 / 2 : ℝ) = (a + b) / 2 := by ring
      rw [hend]
      simp [smul_eq_mul]
    have h1 := hB₁ pHat hpHat t ht
    rw [heval_t, hint₁, Real.sqrt_mul (inv_nonneg.mpr hh_pos.le), hrpow] at h1
    have hleB : B₁ ≤ B_half := le_max_left _ _
    have hnonneg : 0 ≤ (b - a) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∫ s in a..((a + b) / 2), (p.eval s) ^ 2) := by positivity
    calc |p.eval q|
        ≤ B₁ * ((b - a) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ s in a..((a + b) / 2), (p.eval s) ^ 2)) := h1
      _ ≤ B_half * ((b - a) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ s in a..((a + b) / 2), (p.eval s) ^ 2)) :=
          mul_le_mul_of_nonneg_right hleB hnonneg
      _ = B_half * (b - a) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ s in a..((a + b) / 2), (p.eval s) ^ 2) := by ring
  · have hint₂ : (∫ u in (1 / 2 : ℝ)..(1 : ℝ), (pHat.eval u) ^ 2) =
        (b - a)⁻¹ * ∫ s in ((a + b) / 2)..b, (p.eval s) ^ 2 := by
      rw [hfun, intervalIntegral.integral_comp_add_mul (f := fun s ↦ (p.eval s) ^ 2) hh_pos.ne' a]
      have hend1 : a + (b - a) * (1 / 2 : ℝ) = (a + b) / 2 := by ring
      have hend2 : a + (b - a) * (1 : ℝ) = b := by ring
      rw [hend1, hend2]
      simp [smul_eq_mul]
    have h2 := hB₂ pHat hpHat t ht
    rw [heval_t, hint₂, Real.sqrt_mul (inv_nonneg.mpr hh_pos.le), hrpow] at h2
    have hleB : B₂ ≤ B_half := le_max_right _ _
    have hnonneg : 0 ≤ (b - a) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∫ s in ((a + b) / 2)..b, (p.eval s) ^ 2) := by positivity
    calc |p.eval q|
        ≤ B₂ * ((b - a) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ s in ((a + b) / 2)..b, (p.eval s) ^ 2)) := h2
      _ ≤ B_half * ((b - a) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ s in ((a + b) / 2)..b, (p.eval s) ^ 2)) :=
          mul_le_mul_of_nonneg_right hleB hnonneg
      _ = B_half * (b - a) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ s in ((a + b) / 2)..b, (p.eval s) ^ 2) := by ring

end Papers.arxiv_2605_21794
