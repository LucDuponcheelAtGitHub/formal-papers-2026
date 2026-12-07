module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs

import Papers.arxiv_2609_21523.Width
import Papers.arxiv_2609_21523.ExactFrontier
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Robust Approximate Frontier and Sharpness of the $\sqrt{|C|}$ Sandwich

Formalizes Theorem 2.7 (`thm:approx`) and Proposition 2.8 (`prop:sharp`) of Katende
(arXiv:2609.21523v2):

- **Theorem 2.7 (`thm:approx`)**: For every cell $C$,
  $\sigma_{p+1}(T_C) / \sqrt{|C|} \le E_p^{\max}(C) \le \sigma_{p+1}(T_C)$, and hence
  $\min_{|\mathcal{P}|\le K} \max_{C\in\mathcal{P}} r_{\sqrt{|C|}\varepsilon}(T_C)
  \le p^*_{K,\varepsilon} \le
  \min_{|\mathcal{P}|\le K} \max_{C\in\mathcal{P}} r_\varepsilon(T_C)$,
  with $b$-bit specialization $p^*_{\min(2^b,m),\varepsilon}$ and $\varepsilon=0$ collapse to
  $p^*(K)$.
- **Proposition 2.8 (`prop:sharp`)**: Sharpness of both constants in the $\sqrt{|C|}$ sandwich
  via identical branches $T_1 = \cdots = T_q = L$ and single active branch $T_1 = L,
  T_2 = \cdots = T_q = 0$, including $K=1$ bracket endpoint exactness.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Theorem 2.7 (`thm:approx`,
  L261–291) and Proposition 2.8 (`prop:sharp`, L293–313).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module

/-! ### Section 1: Singular-Value Thresholding and Cell Sandwich (Theorem 2.7) -/

section TheoremApprox

/-- Equivalence between numerical rank threshold `numericalRank L τ ≤ p` and singular-value bound
`L.singularValues p ≤ τ` for `0 ≤ τ`. -/
theorem numericalRank_le_iff {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) {τ : ℝ} (hτ : 0 ≤ τ) (p : ℕ) :
    numericalRank L τ ≤ p ↔ L.singularValues p ≤ τ := by
  rw [numericalRank_def]
  let m := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ τ < L.singularValues j)
  constructor
  · intro hS
    by_cases hp : m ≤ p
    · rw [L.singularValues_of_finrank_le hp]; exact hτ
    · have hpm : p < m := Nat.lt_of_not_ge hp
      by_contra! hgt
      let prefixSet : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ p)
      have hsub : prefixSet ⊆ S := fun j hj ↦ by
        simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgt.trans_le (L.singularValues_antitone hj)
      have hcard_pre : prefixSet.card = p + 1 := by
        have hbij : prefixSet = (Finset.range (p + 1)).attach.image
            (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp i.2) hpm⟩) := by
          ext j
          simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro hj
            exact ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hbij, Finset.card_image_of_injective _ fun a b hab ↦
            Subtype.ext (Fin.mk.inj hab), Finset.card_attach, Finset.card_range]
      have hcontr : p + 1 ≤ S.card := hcard_pre ▸ Finset.card_le_card hsub
      change S.card ≤ p at hS
      omega
  · intro hle
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin m ↦ j.1 < p) := fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra! hpj
      have := (L.singularValues_antitone hpj).trans hle
      linarith
    have hcard_lt : (Finset.univ.filter (fun j : Fin m ↦ j.1 < p)).card ≤ p := by
      have himg :
          (Finset.univ.filter (fun j : Fin m ↦ j.1 < p)).image Fin.val ⊆ Finset.range p := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      calc (Finset.univ.filter (fun j : Fin m ↦ j.1 < p)).card
          = ((Finset.univ.filter (fun j : Fin m ↦ j.1 < p)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range p).card := Finset.card_le_card himg
        _ = p := Finset.card_range p
    exact (Finset.card_le_card hsub).trans hcard_lt

theorem singularValues_le_of_cellMaxError_le {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) (p : ℕ) {e : ℝ} (he : 0 ≤ e)
    (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
    (ψ : ∀ u ∈ C, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u)))
    (hφ : Continuous φ) (hψ : ∀ u (hu : u ∈ C), Continuous (ψ u hu))
    (hbound : ∀ u (hu : u ∈ C) x, ‖T u x.1 - ψ u hu (φ x)‖ ≤ e) :
    (stackedOp T C).singularValues p ≤ Real.sqrt (C.card : ℝ) * e := by
  let ψC : EuclideanSpace ℝ (Fin p) → StackedCodomain r C :=
    fun z ↦ WithLp.toLp 2 (fun u : C ↦ ψ u.1 u.2 z)
  have hψC : Continuous ψC :=
    (PiLp.continuous_toLp (p := 2)
      (β := fun u : C ↦ EuclideanSpace ℝ (Fin (r u.1)))).comp
      (continuous_pi fun u ↦ hψ u.1 u.2)
  have hstack_bound : ∀ x,
      ‖stackedOp T C x.1 - ψC (φ x)‖ ≤ Real.sqrt (C.card : ℝ) * e := fun x ↦ by
    have hsq : ‖stackedOp T C x.1 - ψC (φ x)‖ ^ 2 ≤ (Real.sqrt (C.card : ℝ) * e) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg C.card)]
      calc ∑ u : C, ‖(stackedOp T C x.1 - ψC (φ x)) u‖ ^ 2
          = ∑ u : C, ‖T u.1 x.1 - ψ u.1 u.2 (φ x)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [ψC]
        _ ≤ ∑ _u : C, e ^ 2 :=
            Finset.sum_le_sum fun u _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hbound u.1 u.2 x) 2
        _ = (C.card : ℝ) * e ^ 2 := by simp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) he) two_ne_zero).mp hsq
  exact singularValues_le_of_continuousRecovery (stackedOp T C) p
    (mul_nonneg (Real.sqrt_nonneg _) he) φ ψC hφ hψC hstack_bound

/-- **Theorem 2.7 (`thm:approx`, branchwise cell sandwich eq. `eq:sandwich`).**
For every cell $C$,
$\sigma_{p+1}(T_C) / \sqrt{|C|} \le E_p^{\max}(C) \le \sigma_{p+1}(T_C)$. -/
theorem cellMaxError_sandwich {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) (p : ℕ) :
    (stackedOp T C).singularValues p / Real.sqrt (C.card : ℝ) ≤ cellMaxError T C p ∧
      cellMaxError T C p ≤ (stackedOp T C).singularValues p := by
  classical
  let σ := (stackedOp T C).singularValues p
  obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hbound₀⟩ := continuousRecovery_upper (stackedOp T C) p
  let ψC : ∀ u ∈ C, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u)) :=
    fun u hu z ↦ ψ₀ z ⟨u, hu⟩
  have hψC : ∀ u (hu : u ∈ C), Continuous (ψC u hu) := fun u hu ↦
    (PiLp.continuous_apply 2 (fun v : C ↦ EuclideanSpace ℝ (Fin (r v.1))) ⟨u, hu⟩).comp hψ₀
  have hmem : σ ∈ { e : ℝ | 0 ≤ e ∧
      ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
        (ψ : ∀ u ∈ C, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u))),
        Continuous φ ∧ (∀ u (hu : u ∈ C), Continuous (ψ u hu)) ∧
          ∀ u (hu : u ∈ C) x, ‖T u x.1 - ψ u hu (φ x)‖ ≤ e } := by
    refine ⟨(stackedOp T C).singularValues_nonneg p, φ₀, ψC, hφ₀, hψC, fun u hu x ↦ ?_⟩
    have hcomp : ‖T u x.1 - ψC u hu (φ₀ x)‖ ≤ ‖stackedOp T C x.1 - ψ₀ (φ₀ x)‖ := by
      have hsq : ‖T u x.1 - ψC u hu (φ₀ x)‖ ^ 2 ≤ ‖stackedOp T C x.1 - ψ₀ (φ₀ x)‖ ^ 2 := by
        have hle_sum : ‖(stackedOp T C x.1 - ψ₀ (φ₀ x)) ⟨u, hu⟩‖ ^ 2 ≤
            ∑ v : C, ‖(stackedOp T C x.1 - ψ₀ (φ₀ x)) v‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun v : C ↦ ‖(stackedOp T C x.1 - ψ₀ (φ₀ x)) v‖ ^ 2)
            (fun v _ ↦ sq_nonneg _) (Finset.mem_univ (⟨u, hu⟩ : C))
        rw [← PiLp.norm_sq_eq_of_L2] at hle_sum
        simpa only [PiLp.sub_apply, stackedOp_apply, ψC] using hle_sum
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
    exact hcomp.trans (hbound₀ x)
  have hub : cellMaxError T C p ≤ σ := by
    rw [cellMaxError_def]
    exact csInf_le ⟨0, fun _ he ↦ he.1⟩ hmem
  have hlb : σ / Real.sqrt (C.card : ℝ) ≤ cellMaxError T C p := by
    by_cases hC : C = ∅
    · subst hC
      simp only [Finset.card_empty, Nat.cast_zero, Real.sqrt_zero, div_zero]
      rw [cellMaxError_def]
      exact le_csInf ⟨σ, hmem⟩ fun _ he ↦ he.1
    · have hC_pos : 0 < Real.sqrt (C.card : ℝ) := Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC)))
      rw [cellMaxError_def]
      refine le_csInf ⟨σ, hmem⟩ ?_
      rintro e ⟨he, φ, ψ, hφ, hψ, hbound⟩
      rw [div_le_iff₀ hC_pos]
      rw [mul_comm]
      exact singularValues_le_of_cellMaxError_le T C p he φ ψ hφ hψ hbound
  exact ⟨hlb, hub⟩

theorem hasApproxRecovery_iff_exists_finpartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K p : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ P : Finpartition (Finset.univ : Finset ι), P.parts.card ≤ K ∧
        ∀ C ∈ P.parts, numericalRank (stackedOp T C) ε ≤ p) →
      HasApproxRecovery T K p ε := by
  classical
  rintro ⟨P, hcard, hrank⟩
  obtain ⟨a, _, hfib_P⟩ := exists_advice_of_finpartition P hcard
  have hex_j : ∀ j : Fin K, ∃ (φj : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      EuclideanSpace ℝ (Fin p))
      (ψj : EuclideanSpace ℝ (Fin p) →
        StackedCodomain r (Finset.univ.filter (fun u ↦ a u = j))),
      Continuous φj ∧ Continuous ψj ∧
        ∀ x, ‖stackedOp T (Finset.univ.filter (fun u ↦ a u = j)) x.1 - ψj (φj x)‖ ≤ ε := by
    intro j
    let Cj : Finset ι := Finset.univ.filter (fun u ↦ a u = j)
    by_cases hne : Cj.Nonempty
    · have hCj_mem : Cj ∈ P.parts := hfib_P j hne
      have hσ : (stackedOp T Cj).singularValues p ≤ ε :=
        (numericalRank_le_iff (stackedOp T Cj) hε p).mp (hrank Cj hCj_mem)
      obtain ⟨φj, ψj, hφj, hψj, hb⟩ := continuousRecovery_upper (stackedOp T Cj) p
      exact ⟨φj, ψj, hφj, hψj, fun x ↦ (hb x).trans hσ⟩
    · refine ⟨fun _ ↦ 0, fun _ ↦ 0, continuous_const, continuous_const, fun x ↦ ?_⟩
      have hzero : stackedOp T Cj x.1 = 0 := by
        ext u
        exact absurd ⟨u.1, u.2⟩ hne
      rw [hzero, sub_zero, norm_zero]
      exact hε
  let φ : Fin K → Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      EuclideanSpace ℝ (Fin p) := fun j ↦ Classical.choose (hex_j j)
  let ψ_cell : ∀ j : Fin K, EuclideanSpace ℝ (Fin p) →
      StackedCodomain r (Finset.univ.filter (fun u ↦ a u = j)) :=
    fun j ↦ Classical.choose (Classical.choose_spec (hex_j j))
  have hφ_cont : ∀ j, Continuous (φ j) :=
    fun j ↦ (Classical.choose_spec (Classical.choose_spec (hex_j j))).1
  have hψ_cell_cont : ∀ j, Continuous (ψ_cell j) :=
    fun j ↦ (Classical.choose_spec (Classical.choose_spec (hex_j j))).2.1
  have hcell_bound : ∀ j x,
      ‖stackedOp T (Finset.univ.filter (fun u ↦ a u = j)) x.1 - ψ_cell j (φ j x)‖ ≤ ε :=
    fun j x ↦ (Classical.choose_spec (Classical.choose_spec (hex_j j))).2.2 x
  let ψ : ∀ u : ι, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u)) :=
    fun u z ↦ (ψ_cell (a u) z) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  have hψ_cont : ∀ u, Continuous (ψ u) := fun u ↦
    (PiLp.continuous_apply 2 (fun v : Finset.univ.filter (fun w ↦ a w = a u) ↦
      EuclideanSpace ℝ (Fin (r v.1)))
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).comp (hψ_cell_cont (a u))
  refine (hasApproxRecovery_def T K p ε).mpr ⟨hε, a, φ, ψ, hφ_cont, hψ_cont, fun u x ↦ ?_⟩
  let C_u := Finset.univ.filter (fun w ↦ a w = a u)
  let idx : C_u := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  have hsq : ‖T u x.1 - ψ u (φ (a u) x)‖ ^ 2 ≤
      ‖stackedOp T C_u x.1 - ψ_cell (a u) (φ (a u) x)‖ ^ 2 := by
    have hle_sum : ‖(stackedOp T C_u x.1 - ψ_cell (a u) (φ (a u) x)) idx‖ ^ 2 ≤
        ∑ v : C_u, ‖(stackedOp T C_u x.1 - ψ_cell (a u) (φ (a u) x)) v‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun v : C_u ↦ ‖(stackedOp T C_u x.1 - ψ_cell (a u) (φ (a u) x)) v‖ ^ 2)
        (fun v _ ↦ sq_nonneg _) (Finset.mem_univ idx)
    rw [← PiLp.norm_sq_eq_of_L2] at hle_sum
    simpa only [PiLp.sub_apply, stackedOp_apply, idx, ψ] using hle_sum
  have hle : ‖T u x.1 - ψ u (φ (a u) x)‖ ≤
      ‖stackedOp T C_u x.1 - ψ_cell (a u) (φ (a u) x)‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  exact hle.trans (hcell_bound (a u) x)

theorem hasApproxRecovery_implies_finpartition_numericalRank {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K p : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h : HasApproxRecovery T K p ε) :
    ∃ P : Finpartition (Finset.univ : Finset ι), P.parts.card ≤ K ∧
      ∀ C ∈ P.parts, numericalRank (stackedOp T C) (Real.sqrt (C.card : ℝ) * ε) ≤ p := by
  classical
  obtain ⟨_, a, φ, ψ, hφ, hψ, hbound⟩ := (hasApproxRecovery_def T K p ε).mp h
  refine ⟨partitionOfAdvice a, card_partitionOfAdvice_le a, fun C hC ↦ ?_⟩
  obtain ⟨_, j, hj⟩ := (mem_parts_partitionOfAdvice_iff a C).mp hC
  have hσ : (stackedOp T C).singularValues p ≤ Real.sqrt (C.card : ℝ) * ε :=
    singularValues_le_of_cellMaxError_le T C p hε (φ j) (fun u _ ↦ ψ u) (hφ j)
      (fun u _ ↦ hψ u) fun u hu x ↦ by
        rw [hj] at hu
        have haj : a u = j := (Finset.mem_filter.mp hu).2
        rw [← haj]; exact hbound u x
  exact (numericalRank_le_iff (stackedOp T C) (mul_nonneg (Real.sqrt_nonneg _) hε) p).mpr hσ

/-- **Theorem 2.7 (`thm:approx`, numerical-rank bracket eq. `eq:approxfrontier`).**
For $1 \le K$ and $\varepsilon \ge 0$,
$\min_{|\mathcal{P}|\le K} \max_{C\in\mathcal{P}} r_{\sqrt{|C|}\varepsilon}(T_C)
\le p^*_{K,\varepsilon}
\le \min_{|\mathcal{P}|\le K} \max_{C\in\mathcal{P}} r_\varepsilon(T_C)$. -/
theorem approxFrontier_bracket {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) :
    sInf { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι), P.parts.card ≤ K ∧
        P.parts.sup (fun C ↦ numericalRank (stackedOp T C) (Real.sqrt (C.card : ℝ) * ε)) = m } ≤
      approxFrontier T K ε ∧
    approxFrontier T K ε ≤
      sInf { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι), P.parts.card ≤ K ∧
        P.parts.sup (fun C ↦ numericalRank (stackedOp T C) ε) = m } := by
  classical
  constructor
  · obtain ⟨P, hP_card, hP_rank⟩ :=
      hasApproxRecovery_implies_finpartition_numericalRank T hε (approxFrontier_spec T hK hε)
    have hsup : P.parts.sup (fun C ↦
        numericalRank (stackedOp T C) (Real.sqrt (C.card : ℝ) * ε)) ≤ approxFrontier T K ε :=
      Finset.sup_le hP_rank
    have hmem : P.parts.sup (fun C ↦
          numericalRank (stackedOp T C) (Real.sqrt (C.card : ℝ) * ε)) ∈
        { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι), P.parts.card ≤ K ∧
          P.parts.sup (fun C ↦
            numericalRank (stackedOp T C) (Real.sqrt (C.card : ℝ) * ε)) = m } :=
      ⟨P, hP_card, rfl⟩
    exact (Nat.sInf_le hmem).trans hsup
  · let SU : Set ℕ := { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι),
      P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ numericalRank (stackedOp T C) ε) = m }
    have hSU_ne : SU.Nonempty := by
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · let P0 := Finpartition.indiscrete hne.ne_empty
        exact ⟨_, P0, by simp [P0, hK], rfl⟩
      · have hbot : (Finset.univ : Finset ι) = ⊥ := Finset.not_nonempty_iff_eq_empty.mp hne
        let P0 : Finpartition (Finset.univ : Finset ι) :=
          { parts := ∅
            supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr (by simp)
            sup_parts := by simpa using hbot.symm
            bot_notMem := Finset.notMem_empty _ }
        exact ⟨_, P0, by simp [P0], rfl⟩
    refine le_csInf hSU_ne ?_
    rintro m ⟨P, hP_card, rfl⟩
    refine (approxFrontier_le_iff T hK hε).mpr ?_
    exact hasApproxRecovery_iff_exists_finpartition T K _ hε
      ⟨P, hP_card, fun C hC ↦ Finset.le_sup (f := fun D ↦ numericalRank (stackedOp T D) ε) hC⟩

/-- **Theorem 2.7 (`thm:approx`, $b$-bit specialization and $\varepsilon = 0$ collapse).** -/
theorem bitApproxFrontier_eq_and_zero_eq {ι : Type*} [Fintype ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K b : ℕ) (ε : ℝ) :
    bitApproxFrontier T b ε = approxFrontier T (min (2 ^ b) (Fintype.card ι)) ε ∧
      approxFrontier T K 0 = exactFrontier T K :=
  ⟨bitApproxFrontier_def T b ε, approxFrontier_zero T K⟩

end TheoremApprox

/-! ### Section 2: Sharpness of the $\sqrt{|C|}$ Sandwich (Proposition 2.8) -/

section PropositionSharp

/-- **Proposition 2.8 (`prop:sharp`, identical branches eq. `eq:lowersharp`).**
When $T_1 = \cdots = T_q = L$ ($q \ge 1$), $E_p^{\max}(C) = \sigma_{p+1}(L) = \sigma_{p+1}(T_C) /
\sqrt{q}$, and at $K = 1$ the lower endpoint of `eq:approxfrontier` is attained exactly for every
$\varepsilon \ge 0$. -/
theorem sharp_identical_branches {q n d p : ℕ} (hq : 1 ≤ q)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 ≤ ε) :
    let T : Fin q → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := fun _ ↦ L
    cellMaxError T Finset.univ p = L.singularValues p ∧
      (stackedOp T Finset.univ).singularValues p = Real.sqrt (q : ℝ) * L.singularValues p ∧
      cellMaxError T Finset.univ p =
        (stackedOp T Finset.univ).singularValues p / Real.sqrt (q : ℝ) ∧
      approxFrontier T 1 ε =
        numericalRank (stackedOp T Finset.univ) (Real.sqrt (q : ℝ) * ε) := by
  intro T
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖stackedOp T Finset.univ x‖ = ‖(Real.sqrt (q : ℝ)) • L x‖ := fun x ↦ by
    have hsq : ‖stackedOp T Finset.univ x‖ ^ 2 = ‖(Real.sqrt (q : ℝ)) • L x‖ ^ 2 := by
      rw [norm_sq_stackedOp, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg q)]
      simp [T]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsv_fun : (stackedOp T Finset.univ).singularValues =
      (Real.sqrt (q : ℝ)) • L.singularValues := by
    have hsmul := L.singularValues_smul (Real.sqrt (q : ℝ))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsmul
    rw [← hsmul]
    exact LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq
  have hsv : (stackedOp T Finset.univ).singularValues p =
      Real.sqrt (q : ℝ) * L.singularValues p := by
    rw [hsv_fun, Finsupp.smul_apply, smul_eq_mul]
  have hcell : cellMaxError T Finset.univ p = L.singularValues p := by
    obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hb₀⟩ := continuousRecovery_upper L p
    have hmem : L.singularValues p ∈ { e : ℝ | 0 ≤ e ∧
        ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
          (ψ : ∀ u ∈ (Finset.univ : Finset (Fin q)),
            EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)),
          Continuous φ ∧ (∀ u hu, Continuous (ψ u hu)) ∧
            ∀ u hu x, ‖T u x.1 - ψ u hu (φ x)‖ ≤ e } :=
      ⟨L.singularValues_nonneg p, φ₀, fun _ _ ↦ ψ₀, hφ₀, fun _ _ ↦ hψ₀,
        fun _ _ x ↦ hb₀ x⟩
    refine le_antisymm ?_ ?_
    · rw [cellMaxError_def]; exact csInf_le ⟨0, fun _ he ↦ he.1⟩ hmem
    · rw [cellMaxError_def]
      refine le_csInf ⟨L.singularValues p, hmem⟩ ?_
      rintro e ⟨he, φ, ψ, hφ, hψ, hb⟩
      let u₀ : Fin q := ⟨0, hq⟩
      exact singularValues_le_of_continuousRecovery L p he φ (ψ u₀ (Finset.mem_univ u₀))
        hφ (hψ u₀ (Finset.mem_univ u₀)) (hb u₀ (Finset.mem_univ u₀))
  have hdiv : cellMaxError T Finset.univ p =
      (stackedOp T Finset.univ).singularValues p / Real.sqrt (q : ℝ) := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
    rw [hcell, hsv, mul_div_cancel_left₀ _ hsqrt_pos.ne']
  have hfront : approxFrontier T 1 ε =
      numericalRank (stackedOp T Finset.univ) (Real.sqrt (q : ℝ) * ε) := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
    have hrk_eq : ∀ k : ℕ,
        numericalRank (stackedOp T Finset.univ) (Real.sqrt (q : ℝ) * ε) ≤ k ↔
          L.singularValues k ≤ ε := fun k ↦ by
      rw [numericalRank_le_iff (stackedOp T Finset.univ)
          (mul_nonneg hsqrt_pos.le hε) k, hsv_fun, Finsupp.smul_apply, smul_eq_mul,
        mul_le_mul_iff_right₀ hsqrt_pos]
    have hfront_iff : ∀ k : ℕ, approxFrontier T 1 ε ≤ k ↔ L.singularValues k ≤ ε := fun k ↦ by
      rw [approxFrontier_le_iff T le_rfl hε]
      constructor
      · intro h
        obtain ⟨_, a, φ, ψ, hφ, hψ, hb⟩ := (hasApproxRecovery_def T 1 k ε).mp h
        let u₀ : Fin q := ⟨0, hq⟩
        exact singularValues_le_of_continuousRecovery L k hε (φ (a u₀)) (ψ u₀)
          (hφ (a u₀)) (hψ u₀) (hb u₀)
      · intro hσ
        obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hb₀⟩ := continuousRecovery_upper L k
        refine (hasApproxRecovery_def T 1 k ε).mpr
          ⟨hε, fun _ ↦ 0, fun _ ↦ φ₀, fun _ ↦ ψ₀, fun _ ↦ hφ₀, fun _ ↦ hψ₀,
            fun _ x ↦ (hb₀ x).trans hσ⟩
    refine le_antisymm ?_ ?_
    · rw [hfront_iff, ← hrk_eq]
    · rw [hrk_eq, ← hfront_iff]
  exact ⟨hcell, hsv, hdiv, hfront⟩

/-- **Proposition 2.8 (`prop:sharp`, single active branch eq. `eq:uppersharp`).**
When $T_1 = L$ and $T_2 = \cdots = T_q = 0$ ($q \ge 1$), $E_p^{\max}(C) = \sigma_{p+1}(L) =
\sigma_{p+1}(T_C)$, and at $K = 1$ the upper endpoint of `eq:approxfrontier` is attained exactly
for every $\varepsilon \ge 0$. -/
theorem sharp_single_active_branch {q n d p : ℕ} (hq : 1 ≤ q)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 ≤ ε) :
    let T : Fin q → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun u ↦ if u.1 = 0 then L else 0
    cellMaxError T Finset.univ p = L.singularValues p ∧
      (stackedOp T Finset.univ).singularValues p = L.singularValues p ∧
      cellMaxError T Finset.univ p = (stackedOp T Finset.univ).singularValues p ∧
      approxFrontier T 1 ε = numericalRank (stackedOp T Finset.univ) ε := by
  intro T
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖stackedOp T Finset.univ x‖ = ‖L x‖ := fun x ↦ by
    have hsq : ‖stackedOp T Finset.univ x‖ ^ 2 = ‖L x‖ ^ 2 := by
      rw [norm_sq_stackedOp, Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
      · simp [T]
      · intro u _ hu
        have hu0 : u.1 ≠ 0 := fun h ↦ hu (Fin.ext h)
        simp [T, hu0]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsv_fun : (stackedOp T Finset.univ).singularValues = L.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq
  have hsv : (stackedOp T Finset.univ).singularValues p = L.singularValues p := by
    rw [hsv_fun]
  have hcell : cellMaxError T Finset.univ p = L.singularValues p := by
    obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hb₀⟩ := continuousRecovery_upper L p
    have hmem : L.singularValues p ∈ { e : ℝ | 0 ≤ e ∧
        ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
          (ψ : ∀ u ∈ (Finset.univ : Finset (Fin q)),
            EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)),
          Continuous φ ∧ (∀ u hu, Continuous (ψ u hu)) ∧
            ∀ u hu x, ‖T u x.1 - ψ u hu (φ x)‖ ≤ e } := by
      refine ⟨L.singularValues_nonneg p, φ₀, fun u _ ↦ if u.1 = 0 then ψ₀ else 0, hφ₀,
        fun u _ ↦ by dsimp only; split_ifs <;> [exact hψ₀; exact continuous_const],
        fun u _ x ↦ ?_⟩
      by_cases hu0 : u.1 = 0
      · simp only [T, hu0, ↓reduceIte]; exact hb₀ x
      · simp only [T, hu0, ↓reduceIte, LinearMap.zero_apply, Pi.zero_apply, sub_zero, norm_zero]
        exact L.singularValues_nonneg p
    refine le_antisymm ?_ ?_
    · rw [cellMaxError_def]; exact csInf_le ⟨0, fun _ he ↦ he.1⟩ hmem
    · rw [cellMaxError_def]
      refine le_csInf ⟨L.singularValues p, hmem⟩ ?_
      rintro e ⟨he, φ, ψ, hφ, hψ, hb⟩
      let u₀ : Fin q := ⟨0, hq⟩
      have h0 := hb u₀ (Finset.mem_univ u₀)
      rw [show T u₀ = L by simp [T, u₀]] at h0
      exact singularValues_le_of_continuousRecovery L p he φ (ψ u₀ (Finset.mem_univ u₀))
        hφ (hψ u₀ (Finset.mem_univ u₀)) h0
  have hfront : approxFrontier T 1 ε = numericalRank (stackedOp T Finset.univ) ε := by
    have hrk_eq : ∀ k : ℕ,
        numericalRank (stackedOp T Finset.univ) ε ≤ k ↔ L.singularValues k ≤ ε := fun k ↦ by
      rw [numericalRank_le_iff (stackedOp T Finset.univ) hε k, hsv_fun]
    have hfront_iff : ∀ k : ℕ, approxFrontier T 1 ε ≤ k ↔ L.singularValues k ≤ ε := fun k ↦ by
      rw [approxFrontier_le_iff T le_rfl hε]
      constructor
      · intro h
        obtain ⟨_, a, φ, ψ, hφ, hψ, hb⟩ := (hasApproxRecovery_def T 1 k ε).mp h
        let u₀ : Fin q := ⟨0, hq⟩
        have h0 := hb u₀
        rw [show T u₀ = L by simp [T, u₀]] at h0
        exact singularValues_le_of_continuousRecovery L k hε (φ (a u₀)) (ψ u₀)
          (hφ (a u₀)) (hψ u₀) h0
      · intro hσ
        obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hb₀⟩ := continuousRecovery_upper L k
        refine (hasApproxRecovery_def T 1 k ε).mpr
          ⟨hε, fun _ ↦ 0, fun _ ↦ φ₀, fun u ↦ if u.1 = 0 then ψ₀ else 0,
            fun _ ↦ hφ₀,
            fun u ↦ by dsimp only; split_ifs <;> [exact hψ₀; exact continuous_const],
            fun u x ↦ ?_⟩
        by_cases hu0 : u.1 = 0
        · simp only [T, hu0, ↓reduceIte]; exact (hb₀ x).trans hσ
        · simp only [T, hu0, ↓reduceIte, LinearMap.zero_apply, Pi.zero_apply, sub_zero, norm_zero]
          exact hε
    refine le_antisymm ?_ ?_
    · rw [hfront_iff, ← hrk_eq]
    · rw [hrk_eq, ← hfront_iff]
  exact ⟨hcell, hsv, hcell.trans hsv.symm, hfront⟩

end PropositionSharp

end Papers.arxiv_2609_21523
