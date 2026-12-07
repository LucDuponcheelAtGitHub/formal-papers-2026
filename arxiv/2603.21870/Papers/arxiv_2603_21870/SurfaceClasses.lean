module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.DiscreteIsothermic
public import Papers.arxiv_2603_21870.Permutability
public import PaperLib.LinearAlgebra.Grassmannian.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applications of the Discretization Principle to Integrable Surface Classes

This module formalizes Section 3 (`Applications to various surface classes`) of
Cho, Pember, and Rossman (`arXiv:2603.21870`):

1. **Metric and constant-term invariance along Bäcklund and discrete edges**:
   - `discrete_edge_preserves_coeff_zero`, `discrete_edge_preserves_inner_poly`,
     `discrete_const_edge_invariant`, `discrete_linear_edge_invariants`,
     `natQuadGrid_coeff_zero_const`, `natQuadGrid_const_invariant`, and
     `natQuadGrid_linear_invariants`.
2. **Constant mean curvature (CMC) surfaces in space forms and `ℝ³` (Section 3.1, Corollary 3.1)**:
   - `IsSmoothCMCSurface`, `IsDiscreteCMCSurface`, `cmc_smooth_preserved_on_lattice`,
     `cmc_discrete_from_bianchi_lattice`, `IsSmoothEuclideanCMCSurface`,
     `IsDiscreteEuclideanCMCSurface`, and `cmc_euclidean_discrete_from_bianchi_lattice`.
3. **Lie quadric, contact elements, Legendre maps, `Ω`-surfaces, and Lie–Darboux
   transformations (Section 3.2, Theorem 3.2, Corollary 3.3)**:
   - `LieQuadric`, `ContactElement`, `omegaContactElement`, `omegaContactElement_mem_plus`,
     `omegaContactElement_mem_neg`, `IsLegendreMap`, `isLegendreMap_omegaContactElement`,
     `pointSphereSection`, `pointSphereSection_subsingleton`, `IsSmoothOmegaSurface`,
     `IsSmoothOmegaSurface.symm`, `IsLieDarbouxTransformWith`, `IsLieDarbouxTransform`,
     `IsLieDarbouxTransform.symm`, `lieDarbouxTransform_of_permiso`, `IsDiscreteOmegaSurface`,
     `IsDiscreteOmegaSurface.symm`, `OmegaBianchiLattice`, `OmegaBianchiLattice.symm`,
     `discreteOmega_from_lieDarboux_lattice` (Theorem 3.2), and
     `discreteSpecialOmega_from_backlundLieDarboux_lattice` (Corollary 3.3).

See `Papers.arxiv_2603_21870.SurfaceClassesOmega` for Sections 3.2.1–3.2.4.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section MetricInvariants

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Along any discrete edge `(p, q)` with `m_{pq} ≠ 0` and degree-`d` edge transport
`Γ(t)_{qp} P_p(t) = P_q(t)`, evaluating at `t = 0` yields `P_q^{(0)} = P_p^{(0)}`. -/
theorem discrete_edge_preserves_coeff_zero {B : LinearMap.BilinForm ℝ V}
    {L_p L_q : Projectivization ℝ V} {m_pq : ℝ} (hm : m_pq ≠ 0)
    {d : ℕ} (P_p P_q : Fin (d + 1) → V)
    (hedge : ∀ t : ℝ, t ≠ m_pq →
      B.lorentzBoost L_p L_q (1 - t / m_pq) (∑ ι : Fin (d + 1), (t ^ ι.1) • P_p ι) =
        ∑ ι : Fin (d + 1), (t ^ ι.1) • P_q ι) :
    P_q 0 = P_p 0 := by
  have h0 := hedge 0 hm.symm
  have hsum (P : Fin (d + 1) → V) : ∑ ι : Fin (d + 1), ((0 : ℝ) ^ ι.1) • P ι = P 0 := by
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp
    · intro ι _ hι
      have hne : ι.1 ≠ 0 := fun h ↦ hι (Fin.ext h)
      simp [zero_pow hne]
    · intro hmem
      exact (hmem (Finset.mem_univ 0)).elim
  rw [zero_div, sub_zero, B.lorentzBoost_one, LinearMap.id_apply, hsum, hsum] at h0
  exact h0.symm

/-- Along any discrete edge `(p, q)` with `m_{pq} ≠ 0`, `B.NotOrthoLines (F p) (F q)`, and
degree-`d` edge transport `Γ(t)_{qp} P_p(t) = P_q(t)`, the quadratic norm `B(P(t), P(t))` is
preserved identically for all `t ∈ ℝ` because `Γ_{F_p}^{F_q}(1 - t / m_{pq})` is a `B`-isometry.
-/
theorem discrete_edge_preserves_inner_poly {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L_p L_q : Projectivization ℝ V} (hLp : B.IsNullLine L_p) (hLq : B.IsNullLine L_q)
    (hno : B.NotOrthoLines L_p L_q) {m_pq : ℝ} (hm : m_pq ≠ 0)
    {d : ℕ} (P_p P_q : Fin (d + 1) → V)
    (hedge : ∀ t : ℝ, t ≠ m_pq →
      B.lorentzBoost L_p L_q (1 - t / m_pq) (∑ ι : Fin (d + 1), (t ^ ι.1) • P_p ι) =
        ∑ ι : Fin (d + 1), (t ^ ι.1) • P_q ι) (t : ℝ) :
    B (∑ ι : Fin (d + 1), (t ^ ι.1) • P_q ι) (∑ ι : Fin (d + 1), (t ^ ι.1) • P_q ι) =
      B (∑ ι : Fin (d + 1), (t ^ ι.1) • P_p ι) (∑ ι : Fin (d + 1), (t ^ ι.1) • P_p ι) := by
  let Ppoly : Polynomial ℝ :=
    ∑ ι : Fin (d + 1), ∑ κ : Fin (d + 1),
      Polynomial.C (B (P_q ι) (P_q κ)) * Polynomial.X ^ (ι.1 + κ.1)
  let Qpoly : Polynomial ℝ :=
    ∑ ι : Fin (d + 1), ∑ κ : Fin (d + 1),
      Polynomial.C (B (P_p ι) (P_p κ)) * Polynomial.X ^ (ι.1 + κ.1)
  have hP_eval : ∀ s : ℝ, Ppoly.eval s =
      B (∑ ι : Fin (d + 1), (s ^ ι.1) • P_q ι) (∑ ι : Fin (d + 1), (s ^ ι.1) • P_q ι) := by
    intro s
    simp only [Ppoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [pow_add, hB.eq (P_q ι) (P_q κ)]
    ring
  have hQ_eval : ∀ s : ℝ, Qpoly.eval s =
      B (∑ ι : Fin (d + 1), (s ^ ι.1) • P_p ι) (∑ ι : Fin (d + 1), (s ^ ι.1) • P_p ι) := by
    intro s
    simp only [Qpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [pow_add, hB.eq (P_p ι) (P_p κ)]
    ring
  have heq_ne : ∀ s : ℝ, s ≠ m_pq → Ppoly.eval s = Qpoly.eval s := by
    intro s hs
    have hlam : 1 - s / m_pq ≠ 0 :=
      sub_ne_zero.mpr (fun heq ↦ hs ((div_eq_one_iff_eq hm).mp heq.symm))
    rw [hP_eval s, hQ_eval s, ← hedge s hs]
    exact B.lorentzBoost_isometry hB hLp hLq hno hlam _ _
  by_cases ht : t = m_pq
  · subst ht
    rw [← hP_eval t, ← hQ_eval t]
    exact real_poly_eval_eq_at_point Ppoly Qpoly heq_ne
  · rw [← hP_eval t, ← hQ_eval t]
    exact heq_ne t ht

/-- For `d = 0`, discrete edge transport preserves `B(P^{(0)}, P^{(0)})`. -/
theorem discrete_const_edge_invariant {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L_p L_q : Projectivization ℝ V} (hLp : B.IsNullLine L_p) (hLq : B.IsNullLine L_q)
    (hno : B.NotOrthoLines L_p L_q) {m_pq : ℝ} (hm : m_pq ≠ 0)
    (P_p P_q : Fin 1 → V)
    (hedge : ∀ t : ℝ, t ≠ m_pq →
      B.lorentzBoost L_p L_q (1 - t / m_pq) (∑ ι : Fin 1, (t ^ ι.1) • P_p ι) =
        ∑ ι : Fin 1, (t ^ ι.1) • P_q ι) :
    B (P_q 0) (P_q 0) = B (P_p 0) (P_p 0) := by
  have h0 := discrete_edge_preserves_inner_poly hB hLp hLq hno hm P_p P_q hedge 0
  simpa [Fin.sum_univ_one] using h0

private theorem bilinear_quad_coeffs_eq {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P_p P_q : Fin 2 → V)
    (hall : ∀ t : ℝ,
      B (∑ ι : Fin 2, (t ^ ι.1) • P_q ι) (∑ ι : Fin 2, (t ^ ι.1) • P_q ι) =
        B (∑ ι : Fin 2, (t ^ ι.1) • P_p ι) (∑ ι : Fin 2, (t ^ ι.1) • P_p ι)) :
    B (P_q 0) (P_q 0) = B (P_p 0) (P_p 0) ∧
      B (P_q 0) (P_q 1) = B (P_p 0) (P_p 1) ∧
      B (P_q 1) (P_q 1) = B (P_p 1) (P_p 1) := by
  let a : Fin 3 → ℝ := ![
    B (P_q 0) (P_q 0) - B (P_p 0) (P_p 0),
    2 * (B (P_q 0) (P_q 1) - B (P_p 0) (P_p 1)),
    B (P_q 1) (P_q 1) - B (P_p 1) (P_p 1)
  ]
  have ha_eval : ∀ t : ℝ, ∑ ι : Fin 3, a ι * t ^ ι.1 = 0 := by
    intro t
    have ht := hall t
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at ht
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul] at ht
    have hsym_q : B (P_q 1) (P_q 0) = B (P_q 0) (P_q 1) := hB.eq _ _
    have hsym_p : B (P_p 1) (P_p 0) = B (P_p 0) (P_p 1) := hB.eq _ _
    calc
      ∑ ι : Fin 3, a ι * t ^ ι.1
        = (t ^ 0 * (t ^ 0 * B (P_q 0) (P_q 0) + t ^ 1 * B (P_q 1) (P_q 0)) +
            t ^ 1 * (t ^ 0 * B (P_q 0) (P_q 1) + t ^ 1 * B (P_q 1) (P_q 1))) -
          (t ^ 0 * (t ^ 0 * B (P_p 0) (P_p 0) + t ^ 1 * B (P_p 1) (P_p 0)) +
            t ^ 1 * (t ^ 0 * B (P_p 0) (P_p 1) + t ^ 1 * B (P_p 1) (P_p 1))) := by
          simp only [a, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
            Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, hsym_q, hsym_p]
          ring
      _ = 0 := sub_eq_zero.mpr ht
  have ha0 := fin_real_poly_coeff_eq_zero a ha_eval
  refine ⟨sub_eq_zero.mp (ha0 0), sub_eq_zero.mp ?_, sub_eq_zero.mp (ha0 2)⟩
  have h1 := ha0 1
  simp only [a, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  linarith

/-- For `d = 1`, discrete edge transport preserves `B(P^{(0)}, P^{(0)})`, `B(P^{(0)}, P^{(1)})`,
and `B(P^{(1)}, P^{(1)})`. -/
theorem discrete_linear_edge_invariants {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L_p L_q : Projectivization ℝ V} (hLp : B.IsNullLine L_p) (hLq : B.IsNullLine L_q)
    (hno : B.NotOrthoLines L_p L_q) {m_pq : ℝ} (hm : m_pq ≠ 0)
    (P_p P_q : Fin 2 → V)
    (hedge : ∀ t : ℝ, t ≠ m_pq →
      B.lorentzBoost L_p L_q (1 - t / m_pq) (∑ ι : Fin 2, (t ^ ι.1) • P_p ι) =
        ∑ ι : Fin 2, (t ^ ι.1) • P_q ι) :
    B (P_q 0) (P_q 0) = B (P_p 0) (P_p 0) ∧
      B (P_q 0) (P_q 1) = B (P_p 0) (P_p 1) ∧
      B (P_q 1) (P_q 1) = B (P_p 1) (P_p 1) :=
  bilinear_quad_coeffs_eq hB P_p P_q
    (discrete_edge_preserves_inner_poly hB hLp hLq hno hm P_p P_q hedge)

private theorem natQuadGrid_isElemQuad (a b : ℕ) : IsElemQuad natQuadGrid (a : ℤ) (b : ℤ) := by
  rw [isElemQuad_def]
  refine ⟨(mem_natQuadGrid _).mpr ⟨by omega, by omega⟩,
    (mem_natQuadGrid _).mpr ⟨by omega, by omega⟩,
    (mem_natQuadGrid _).mpr ⟨by omega, by omega⟩,
    (mem_natQuadGrid _).mpr ⟨by omega, by omega⟩⟩

/-- On `natQuadGrid`, the constant term `P.coeff 0` of any discrete polynomial conserved quantity
is constant across all lattice vertices: `P.coeff 0 (m, n) = P.coeff 0 (0, 0)`. -/
theorem natQuadGrid_coeff_zero_const {B : LinearMap.BilinForm ℝ V}
    {F : DiscreteIsothermicSurface B natQuadGrid} {d : ℕ}
    (P : DiscretePolynomialConservedQuantity B natQuadGrid F.F F.edgeLabel d)
    (m n : ℕ) :
    P.coeff 0 (m, n) = P.coeff 0 (0, 0) := by
  have hhoriz (a b : ℕ) : P.coeff 0 (a + 1, b) = P.coeff 0 (a, b) := by
    have hq := natQuadGrid_isElemQuad a b
    have hcast : ((a : ℤ) + 1, (b : ℤ)) = (((a + 1 : ℕ) : ℤ), (b : ℤ)) := by ext <;> simp
    have hinv := discrete_edge_preserves_coeff_zero (F.edgeLabel_ne_zero_horiz (a : ℤ) (b : ℤ) hq)
      (fun ι ↦ P.coeff ι ((a : ℤ), (b : ℤ))) (fun ι ↦ P.coeff ι ((a : ℤ) + 1, (b : ℤ)))
      (fun t ht ↦ by have he :=
        (P.edge_horiz (a : ℤ) (b : ℤ) hq t ht).1; rwa [discreteConn_def] at he)
    rwa [hcast] at hinv
  have hvert (a b : ℕ) : P.coeff 0 (a, b + 1) = P.coeff 0 (a, b) := by
    have hq := natQuadGrid_isElemQuad a b
    have hcast : ((a : ℤ), (b : ℤ) + 1) = ((a : ℤ), ((b + 1 : ℕ) : ℤ)) := by ext <;> simp
    have hinv := discrete_edge_preserves_coeff_zero (F.edgeLabel_ne_zero_vert (a : ℤ) (b : ℤ) hq)
      (fun ι ↦ P.coeff ι ((a : ℤ), (b : ℤ))) (fun ι ↦ P.coeff ι ((a : ℤ), (b : ℤ) + 1))
      (fun t ht ↦ by have he :=
        (P.edge_vert (a : ℤ) (b : ℤ) hq t ht).1; rwa [discreteConn_def] at he)
    rwa [hcast] at hinv
  have hrow : ∀ a : ℕ, P.coeff 0 (a, 0) = P.coeff 0 (0, 0) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => exact (hhoriz a 0).trans ih
  induction n with
  | zero => exact hrow m
  | succ n ih => exact (hvert m n).trans ih

private theorem natQuadGrid_inner_poly_const {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {F : DiscreteIsothermicSurface B natQuadGrid} {d : ℕ}
    (P : DiscretePolynomialConservedQuantity B natQuadGrid F.F F.edgeLabel d)
    (m n : ℕ) (t : ℝ) :
    B (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (m, n))
        (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (m, n)) =
      B (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (0, 0))
        (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (0, 0)) := by
  have hhoriz (a b : ℕ) :
      B (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a + 1, b))
          (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a + 1, b)) =
        B (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a, b))
          (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a, b)) := by
    have hq := natQuadGrid_isElemQuad a b
    have hq' := (isElemQuad_def natQuadGrid (a : ℤ) (b : ℤ)).mp hq
    have hcast : ((a : ℤ) + 1, (b : ℤ)) = (((a + 1 : ℕ) : ℤ), (b : ℤ)) := by ext <;> simp
    have hinv := discrete_edge_preserves_inner_poly hB (F.null_line ((a : ℤ), (b : ℤ)) hq'.1)
      (F.null_line ((a : ℤ) + 1, (b : ℤ)) hq'.2.1) (F.adj_not_ortho_horiz (a : ℤ) (b : ℤ) hq).1
      (F.edgeLabel_ne_zero_horiz (a : ℤ) (b : ℤ) hq)
      (fun ι ↦ P.coeff ι ((a : ℤ), (b : ℤ))) (fun ι ↦ P.coeff ι ((a : ℤ) + 1, (b : ℤ)))
      (fun s hs ↦ by have he :=
        (P.edge_horiz (a : ℤ) (b : ℤ) hq s hs).1; rwa [discreteConn_def] at he) t
    rwa [hcast] at hinv
  have hvert (a b : ℕ) :
      B (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a, b + 1))
          (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a, b + 1)) =
        B (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a, b))
          (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a, b)) := by
    have hq := natQuadGrid_isElemQuad a b
    have hq' := (isElemQuad_def natQuadGrid (a : ℤ) (b : ℤ)).mp hq
    have hcast : ((a : ℤ), (b : ℤ) + 1) = ((a : ℤ), ((b + 1 : ℕ) : ℤ)) := by ext <;> simp
    have hinv := discrete_edge_preserves_inner_poly hB (F.null_line ((a : ℤ), (b : ℤ)) hq'.1)
      (F.null_line ((a : ℤ), (b : ℤ) + 1) hq'.2.2.2) (F.adj_not_ortho_vert (a : ℤ) (b : ℤ) hq).1
      (F.edgeLabel_ne_zero_vert (a : ℤ) (b : ℤ) hq)
      (fun ι ↦ P.coeff ι ((a : ℤ), (b : ℤ))) (fun ι ↦ P.coeff ι ((a : ℤ), (b : ℤ) + 1))
      (fun s hs ↦ by have he :=
        (P.edge_vert (a : ℤ) (b : ℤ) hq s hs).1; rwa [discreteConn_def] at he) t
    rwa [hcast] at hinv
  have hrow : ∀ a : ℕ,
      B (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a, 0))
          (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (a, 0)) =
        B (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (0, 0))
          (∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι (0, 0)) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => exact (hhoriz a 0).trans ih
  induction n with
  | zero => exact hrow m
  | succ n ih => exact (hvert m n).trans ih

/-- On `natQuadGrid`, a discrete constant conserved quantity (`d = 0`) has constant quadratic
norm `B(P^{(0)}_{m, n}, P^{(0)}_{m, n}) = B(P^{(0)}_{0, 0}, P^{(0)}_{0, 0})` at every vertex. -/
theorem natQuadGrid_const_invariant {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {F : DiscreteIsothermicSurface B natQuadGrid}
    (P : DiscretePolynomialConservedQuantity B natQuadGrid F.F F.edgeLabel 0)
    (m n : ℕ) :
    B (P.coeff 0 (m, n)) (P.coeff 0 (m, n)) = B (P.coeff 0 (0, 0)) (P.coeff 0 (0, 0)) := by
  simpa [Fin.sum_univ_one] using natQuadGrid_inner_poly_const hB P m n 0

/-- On `natQuadGrid`, a discrete linear conserved quantity (`d = 1`) preserves all three
quadratic invariants `B(P^{(0)}, P^{(0)})`, `B(P^{(0)}, P^{(1)})`, and `B(P^{(1)}, P^{(1)})` from
`(0, 0)` to every vertex `(m, n)`. -/
theorem natQuadGrid_linear_invariants {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {F : DiscreteIsothermicSurface B natQuadGrid}
    (P : DiscretePolynomialConservedQuantity B natQuadGrid F.F F.edgeLabel 1)
    (m n : ℕ) :
    B (P.coeff 0 (m, n)) (P.coeff 0 (m, n)) = B (P.coeff 0 (0, 0)) (P.coeff 0 (0, 0)) ∧
      B (P.coeff 0 (m, n)) (P.coeff 1 (m, n)) = B (P.coeff 0 (0, 0)) (P.coeff 1 (0, 0)) ∧
      B (P.coeff 1 (m, n)) (P.coeff 1 (m, n)) = B (P.coeff 1 (0, 0)) (P.coeff 1 (0, 0)) :=
  bilinear_quad_coeffs_eq hB (fun ι ↦ P.coeff ι (0, 0)) (fun ι ↦ P.coeff ι (m, n))
    (natQuadGrid_inner_poly_const hB P m n)

end MetricInvariants

section SurfaceApplications

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-! ### Section 3.1: Constant Mean Curvature (CMC) Surfaces in Space Forms and `ℝ³` -/

/-- **Section 3.1 (Smooth CMC `H` surface in a 3D Riemannian space form)**: for `p = 3, q = 0`,
a smooth isothermic surface `S` in `ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})` admitting a linear conserved quantity
`p(t) = 𝔮 + t Y` (`d = 1`) with constant space-form vector `𝔮 ≠ 0`, unit normalization
`(Y, Y) = 1`, and constant mean curvature `H = -(𝔮, Y)`. -/
@[expose] def IsSmoothCMCSurface (S : SmoothIsothermicSurface (pseudoMetric 3 0) I M)
    (qVec : PseudoEuclideanSpace 3 0) (meanCurv : ℝ) : Prop :=
  qVec ≠ 0 ∧
  ∃ p : LinearConservedQuantity S.eta,
    (∀ x : M, p.coeff 0 x = qVec) ∧
    (∀ x : M, pseudoMetric 3 0 (p.coeff 1 x) (p.coeff 1 x) = 1) ∧
    (∀ x : M, -pseudoMetric 3 0 qVec (p.coeff 1 x) = meanCurv)

/-- **Section 3.1 (Discrete CMC `H` surface in a 3D Riemannian space form)**: for `p = 3, q = 0`,
a discrete isothermic surface `F` on `D` admitting a discrete linear conserved quantity
`P(t)_v = 𝔮 + t Y_v` (`d = 1`) with `(Y_v, Y_v) = 1` and `H = -(𝔮, Y_v)` at every vertex `v ∈ D`.
-/
def IsDiscreteCMCSurface {D : Set (ℤ × ℤ)}
    (F : DiscreteIsothermicSurface (pseudoMetric 3 0) D)
    (qVec : PseudoEuclideanSpace 3 0) (meanCurv : ℝ) : Prop :=
  qVec ≠ 0 ∧
  ∃ P : DiscretePolynomialConservedQuantity (pseudoMetric 3 0) D F.F F.edgeLabel 1,
    (∀ v ∈ D, P.coeff 0 v = qVec) ∧
    (∀ v ∈ D, pseudoMetric 3 0 (P.coeff 1 v) (P.coeff 1 v) = 1) ∧
    (∀ v ∈ D, -pseudoMetric 3 0 qVec (P.coeff 1 v) = meanCurv)

/-- Smooth CMC preservation on a `BacklundLattice` (`p = 3, q = 0, d = 1`): if the initial surface
at `(0, 0)` has constant space-form vector `𝔮 ≠ 0`, unit normalization `(Y, Y) = 1`, and mean
curvature `H = -(𝔮, Y)`, then every smooth surface `L.base.S m n` in the lattice is CMC `H` in
the same space form. -/
theorem cmc_smooth_preserved_on_lattice
    (L : BacklundLattice (pseudoMetric_isSymm 3 0) I M 1)
    (qVec : PseudoEuclideanSpace 3 0) (hq : qVec ≠ 0) (meanCurv : ℝ)
    (hcmc_init :
      (∀ x : M, (L.bdry.pRow 0).coeff 0 x = qVec) ∧
      (∀ x : M, pseudoMetric 3 0 ((L.bdry.pRow 0).coeff 1 x) ((L.bdry.pRow 0).coeff 1 x) = 1) ∧
      (∀ x : M, -pseudoMetric 3 0 qVec ((L.bdry.pRow 0).coeff 1 x) = meanCurv))
    (m n : ℕ) :
    IsSmoothCMCSurface (L.base.S m n) qVec meanCurv := by
  refine ⟨hq, L.bdry.p m n, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hc := natQuadGrid_coeff_zero_const (L.bdry.sampleConservedQuantity x) m n
    simp only [BacklundBoundaryData.sampleConservedQuantity_coeff, Int.toNat_natCast,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hc
    exact hc.trans (hcmc_init.1 x)
  · have hinv := natQuadGrid_linear_invariants (pseudoMetric_isSymm 3 0)
      (L.bdry.sampleConservedQuantity x) m n
    simp only [BacklundBoundaryData.sampleConservedQuantity_coeff, Int.toNat_natCast,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinv
    exact hinv.2.2.trans (hcmc_init.2.1 x)
  · have hc0 := natQuadGrid_coeff_zero_const (L.bdry.sampleConservedQuantity x) m n
    have hinv := natQuadGrid_linear_invariants (pseudoMetric_isSymm 3 0)
      (L.bdry.sampleConservedQuantity x) m n
    simp only [BacklundBoundaryData.sampleConservedQuantity_coeff, Int.toNat_natCast,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hc0 hinv
    have h0mn : (L.bdry.p m n).coeff 0 x = qVec := hc0.trans (hcmc_init.1 x)
    have h01 := hinv.2.1
    rw [h0mn, hcmc_init.1 x] at h01
    calc -pseudoMetric 3 0 qVec ((L.bdry.p m n).coeff 1 x)
        = -pseudoMetric 3 0 qVec ((L.bdry.pRow 0).coeff 1 x) := by rw [h01]
      _ = meanCurv := hcmc_init.2.2 x

/-- **Corollary 3.1**: Discrete constant mean curvature `H` surfaces in `3`-dimensional
Riemannian space forms of constant sectional curvature (and in Euclidean `3`-space `ℝ³` when
`(𝔮, 𝔮) = 0`) are obtained as Bianchi quadrilaterals / lattices of CMC Darboux transformations
(Bianchi–Bäcklund transformations in `ℝ³`). -/
theorem cmc_discrete_from_bianchi_lattice
    (L : BacklundLattice (pseudoMetric_isSymm 3 0) I M 1)
    (qVec : PseudoEuclideanSpace 3 0) (hq : qVec ≠ 0) (meanCurv : ℝ)
    (hcmc_init : ∀ x : M,
      (L.p 0 0).coeff 0 x = qVec ∧
      pseudoMetric 3 0 ((L.p 0 0).coeff 1 x) ((L.p 0 0).coeff 1 x) = 1 ∧
      -pseudoMetric 3 0 qVec ((L.p 0 0).coeff 1 x) = meanCurv)
    (x : M) :
    IsDiscreteCMCSurface (L.sampleSurface x) qVec meanCurv := by
  let P := L.sampleConservedQuantity x
  have h0_const (v : ℤ × ℤ) (hv : v ∈ natQuadGrid) : P.coeff 0 v = qVec := by
    rcases (mem_natQuadGrid v).mp hv with ⟨hv1, hv2⟩
    have hpair : ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) = v := by
      ext <;> simp [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2]
    have hc := natQuadGrid_coeff_zero_const P v.1.toNat v.2.toNat
    rw [hpair] at hc
    simpa [P] using hc.trans (hcmc_init x).1
  refine ⟨hq, P, h0_const, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases (mem_natQuadGrid v).mp hv with ⟨hv1, hv2⟩
    have hinv := natQuadGrid_linear_invariants (pseudoMetric_isSymm 3 0) P v.1.toNat v.2.toNat
    have hpair : ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) = v := by
      ext <;> simp [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2]
    have h1 := hinv.2.2
    rw [hpair] at h1
    simpa [P] using h1.trans (hcmc_init x).2.1
  · rcases (mem_natQuadGrid v).mp hv with ⟨hv1, hv2⟩
    have hinv := natQuadGrid_linear_invariants (pseudoMetric_isSymm 3 0) P v.1.toNat v.2.toNat
    have hpair : ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) = v := by
      ext <;> simp [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2]
    have h01 := hinv.2.1
    rw [hpair] at h01
    have h0v : P.coeff 0 v = qVec := h0_const v hv
    have h00 : P.coeff 0 (0, 0) = qVec :=
      h0_const (0, 0) ((mem_natQuadGrid (0, 0)).mpr ⟨le_rfl, le_rfl⟩)
    rw [h0v, h00] at h01
    calc
      -pseudoMetric 3 0 qVec (P.coeff 1 v)
        = -pseudoMetric 3 0 qVec (P.coeff 1 (0, 0)) := by rw [h01]
      _ = meanCurv := by simpa [P] using (hcmc_init x).2.2

/-- **Section 3.1 (Smooth CMC `H` surface in Euclidean `3`-space `ℝ³`)**: a smooth CMC surface
whose space-form vector `𝔮 ≠ 0` is lightlike (`(𝔮, 𝔮) = 0`). -/
@[expose] def IsSmoothEuclideanCMCSurface (S : SmoothIsothermicSurface (pseudoMetric 3 0) I M)
    (qVec : PseudoEuclideanSpace 3 0) (meanCurv : ℝ) : Prop :=
  pseudoMetric 3 0 qVec qVec = 0 ∧ IsSmoothCMCSurface S qVec meanCurv

/-- **Section 3.1 (Discrete CMC `H` surface in Euclidean `3`-space `ℝ³`)**: a discrete CMC
surface whose space-form vector `𝔮 ≠ 0` is lightlike (`(𝔮, 𝔮) = 0`). -/
def IsDiscreteEuclideanCMCSurface {D : Set (ℤ × ℤ)}
    (F : DiscreteIsothermicSurface (pseudoMetric 3 0) D)
    (qVec : PseudoEuclideanSpace 3 0) (meanCurv : ℝ) : Prop :=
  pseudoMetric 3 0 qVec qVec = 0 ∧ IsDiscreteCMCSurface F qVec meanCurv

/-- **Corollary 3.1 (Euclidean `ℝ³` case)**: discrete CMC `H` surfaces in `ℝ³` (`(𝔮, 𝔮) = 0`)
are obtained as Bianchi lattices of Bianchi–Bäcklund transformations. -/
theorem cmc_euclidean_discrete_from_bianchi_lattice
    (L : BacklundLattice (pseudoMetric_isSymm 3 0) I M 1)
    (qVec : PseudoEuclideanSpace 3 0) (hq : qVec ≠ 0)
    (hq_null : pseudoMetric 3 0 qVec qVec = 0) (meanCurv : ℝ)
    (hcmc_init : ∀ x : M,
      (L.p 0 0).coeff 0 x = qVec ∧
      pseudoMetric 3 0 ((L.p 0 0).coeff 1 x) ((L.p 0 0).coeff 1 x) = 1 ∧
      -pseudoMetric 3 0 qVec ((L.p 0 0).coeff 1 x) = meanCurv)
    (x : M) :
    IsDiscreteEuclideanCMCSurface (L.sampleSurface x) qVec meanCurv :=
  ⟨hq_null, cmc_discrete_from_bianchi_lattice L qVec hq meanCurv hcmc_init x⟩

/-! ### Section 3.2: Lie Quadric, Contact Elements, Legendre Maps, `Ω`-Surfaces, and
Lie–Darboux Transformations -/

/-- The **Lie quadric** `ℙ(ℒ) ⊂ ℙ(ℝ^{4,2})` (`p = 3, q = 1`), the space of oriented spheres. -/
def LieQuadric : Set (Projectivization ℝ (PseudoEuclideanSpace 3 1)) :=
  ConformalSphere (pseudoMetric 3 1)

/-- The manifold `Z` of **contact elements** (lines in the Lie quadric): `2`-dimensional
totally `(pseudoMetric 3 1)`-isotropic subspaces of `ℝ^{4,2}`. -/
@[expose] def ContactElement : Type :=
  {Λ : Grassmannian ℝ 2 (PseudoEuclideanSpace 3 1) //
    ∀ u ∈ (Λ : Submodule ℝ (PseudoEuclideanSpace 3 1)),
      ∀ v ∈ (Λ : Submodule ℝ (PseudoEuclideanSpace 3 1)),
        pseudoMetric 3 1 u v = 0}

/-- **Section 3.2 (Smooth `Ω`-surface)**: a Legendre map `Λ = f^+ ⊕ f^- : M → Z` spanned
pointwise by an isotropic Darboux pair `(SPlus, SNeg)` of smooth isothermic sphere congruences
in the Lie quadric `ℙ(ℒ)` satisfying the contact condition `⟨d SPlus.lift, SNeg.lift⟩ = 0`. -/
structure IsSmoothOmegaSurface
    (SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M) : Prop where
  /-- `(SPlus, SNeg)` is an isotropic Darboux pair of smooth isothermic sphere congruences. -/
  iso : IsIsotropicDarbouxPair (pseudoMetric_isSymm 3 1) SPlus SNeg
  /-- Legendre cross-contact condition `⟨d SPlus.lift, SNeg.lift⟩ = 0` on `Λ = f^+ ⊕ f^-`. -/
  contact : ∀ (x : M) (v : TangentSpace I x),
    pseudoMetric 3 1 (mvfderiv I SPlus.lift x v) (SNeg.lift x) = 0

private theorem submodule_disjoint_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L₁ L₂ : Projectivization ℝ V} (hne : L₁ ≠ L₂) : Disjoint L₁.submodule L₂.submodule := by
  rw [Submodule.disjoint_def]
  intro v hv₁ hv₂
  by_contra hv0
  have mk_eq (L : Projectivization ℝ V) (hv : v ∈ L.submodule) :
      Projectivization.mk ℝ v hv0 = L := by
    rw [← L.mk_rep, Projectivization.mk_eq_mk_iff']
    have hsp : L.submodule = ℝ ∙ L.rep := by
      conv_lhs => rw [← L.mk_rep]; exact Projectivization.submodule_mk L.rep L.rep_ne_zero
    exact Submodule.mem_span_singleton.mp (hsp ▸ hv)
  exact hne ((mk_eq L₁ hv₁).symm.trans (mk_eq L₂ hv₂))

private theorem bilin_eq_zero_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {L₁ L₂ : Projectivization ℝ V}
    (hortho : B L₁.rep L₂.rep = 0) {u v : V} (hu : u ∈ L₁.submodule) (hv : v ∈ L₂.submodule) :
    B u v = 0 := by
  have mem_span (L : Projectivization ℝ V) {w : V} (hw : w ∈ L.submodule) :
      ∃ c : ℝ, c • L.rep = w := by
    have hsp : L.submodule = ℝ ∙ L.rep := by
      conv_lhs => rw [← L.mk_rep]; exact Projectivization.submodule_mk L.rep L.rep_ne_zero
    exact Submodule.mem_span_singleton.mp (hsp ▸ hw)
  rcases mem_span L₁ hu with ⟨_, rfl⟩
  rcases mem_span L₂ hv with ⟨_, rfl⟩
  simp [hortho]

/-- The contact element `Λ(x) = f^+(x) ⊕ f^-(x) ∈ Z` spanned pointwise by an `Ω`-surface
`(SPlus, SNeg)`. -/
def omegaContactElement {SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M}
    (h : IsSmoothOmegaSurface SPlus SNeg) (x : M) : ContactElement :=
  let U : Submodule ℝ (PseudoEuclideanSpace 3 1) :=
    (SPlus.f x).submodule ⊔ (SNeg.f x).submodule
  have hrank : Module.finrank ℝ U = 2 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (SPlus.f x).submodule (SNeg.f x).submodule
    have hinf : (SPlus.f x).submodule ⊓ (SNeg.f x).submodule = ⊥ :=
      (submodule_disjoint_of_ne (h.iso.ne_congruence x)).eq_bot
    rw [hinf, finrank_bot, add_zero, Projectivization.finrank_submodule,
      Projectivization.finrank_submodule] at hadd
    exact hadd
  ⟨⟨U, inferInstance, hrank⟩, fun u hu v hv ↦ by
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have h11 := bilin_eq_zero_of_mem (pseudoMetric 3 1)
      (isNullLine_apply (SPlus.null_line x) (rep_mem_line (SPlus.f x))) hu₁ hv₁
    have h12 := bilin_eq_zero_of_mem (pseudoMetric 3 1) (h.iso.ortho_congruence x) hu₁ hv₂
    have h21 := bilin_eq_zero_of_mem (pseudoMetric 3 1)
      ((pseudoMetric_isSymm 3 1).eq _ _ ▸ h.iso.ortho_congruence x) hu₂ hv₁
    have h22 := bilin_eq_zero_of_mem (pseudoMetric 3 1)
      (isNullLine_apply (SNeg.null_line x) (rep_mem_line (SNeg.f x))) hu₂ hv₂
    simp only [map_add, LinearMap.add_apply, h11, h12, h21, h22, add_zero]⟩

/-- The plus sphere line `SPlus.f x` lies in `omegaContactElement h x`. -/
theorem omegaContactElement_mem_plus
    {SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M}
    (h : IsSmoothOmegaSurface SPlus SNeg) (x : M) :
    (SPlus.f x).submodule ≤ (omegaContactElement h x).1.submodule :=
  (le_sup_left : (SPlus.f x).submodule ≤ (omegaContactElement h x).1.submodule)

/-- The minus sphere line `SNeg.f x` lies in `omegaContactElement h x`. -/
theorem omegaContactElement_mem_neg
    {SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M}
    (h : IsSmoothOmegaSurface SPlus SNeg) (x : M) :
    (SNeg.f x).submodule ≤ (omegaContactElement h x).1.submodule :=
  (le_sup_right : (SNeg.f x).submodule ≤ (omegaContactElement h x).1.submodule)

/-- **Section 3.2 (Legendre map `Λ : M → Z`)**: `Λ` admits local smooth spanning sections
`u₁, u₂` on an open neighborhood of every point satisfying the contact condition
`⟨duᵢ, uⱼ⟩ = 0` (`i, j ∈ {1, 2}`). -/
def IsLegendreMap (I : ModelWithCorners ℝ E H) (Λ : M → ContactElement) : Prop :=
  ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
    ∃ u₁ u₂ : M → PseudoEuclideanSpace 3 1,
      ContMDiffOn I 𝓘(ℝ, PseudoEuclideanSpace 3 1) ∞ u₁ U ∧
      ContMDiffOn I 𝓘(ℝ, PseudoEuclideanSpace 3 1) ∞ u₂ U ∧
      (∀ x ∈ U, Submodule.span ℝ {u₁ x, u₂ x} = (Λ x).1.submodule) ∧
      (∀ x ∈ U, ∀ v : TangentSpace I x,
        pseudoMetric 3 1 (mvfderiv I u₁ x v) (u₁ x) = 0 ∧
        pseudoMetric 3 1 (mvfderiv I u₁ x v) (u₂ x) = 0 ∧
        pseudoMetric 3 1 (mvfderiv I u₂ x v) (u₁ x) = 0 ∧
        pseudoMetric 3 1 (mvfderiv I u₂ x v) (u₂ x) = 0)

private def bilinCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.comp B).toContinuousLinearMap

private theorem bilinCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (u w : V) :
    bilinCLM B u w = B u w := by
  simp [bilinCLM, LinearMap.coe_toContinuousLinearMap']

omit [IsManifold I 2 M] in
private theorem mvfderiv_bilin_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) {a b : M → V}
    (ha : MDifferentiable I 𝓘(ℝ, V) a) (hb : MDifferentiable I 𝓘(ℝ, V) b)
    (hab : ∀ w : M, B (a w) (b w) = 0) (x : M) (v : TangentSpace I x) :
    B (mvfderiv I a x v) (b x) + B (a x) (mvfderiv I b x v) = 0 := by
  let Φ := bilinCLM B
  have hc := Φ.mdifferentiableAt.comp x (ha x)
  have hux : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) := I.uniqueDiffWithinAt_image
  have hc_d := hc.differentiableWithinAt_writtenInExtChartAt
  have hb_d := (hb x).differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id] at hc_d hb_d
  let vE : E := v
  have h1 := congrArg (fun L : E →L[ℝ] ℝ ↦ L vE) (fderivWithin_clm_apply hux hc_d hb_d)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)] at h1
  have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) (hc.clm_apply (hb x)).mvfderiv
  have h2 := congrArg (fun L : TangentSpace I x →L[ℝ] V ↦ L v) (hb x).mvfderiv
  have h3 := congrArg (fun L : TangentSpace I x →L[ℝ] (V →L[ℝ] ℝ) ↦ L v) hc.mvfderiv
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id] at h0 h2 h3
  have h0' : mvfderiv I (fun y ↦ Φ (a y) (b y)) x v = fderivWithin ℝ (fun y ↦ Φ
      (a ((extChartAt I x).symm y)) (b ((extChartAt I x).symm y))) (Set.range I)
      (extChartAt I x x) vE := h0
  have h2' : fderivWithin ℝ (fun y ↦ b ((extChartAt I x).symm y)) (Set.range I)
      (extChartAt I x x) vE = mvfderiv I b x v := h2.symm
  have h3' : fderivWithin ℝ (fun y ↦ Φ (a ((extChartAt I x).symm y))) (Set.range I)
      (extChartAt I x x) vE = mvfderiv I (fun y ↦ Φ (a y)) x v := h3.symm
  have hprod : mvfderiv I (fun y ↦ Φ (a y) (b y)) x v =
      Φ (mvfderiv I a x v) (b x) + Φ (a x) (mvfderiv I b x v) := by
    rw [h0', h1, h2', h3', add_comm]; congr 1
    exact congrFun (congrArg DFunLike.coe (Φ.mvfderiv_comp_apply (ha x) v)) (b x)
  have hzero : mvfderiv I (fun y ↦ Φ (a y) (b y)) x v = 0 := by
    have hfun : (fun y ↦ Φ (a y) (b y)) = (0 : M → ℝ) :=
      funext fun w ↦ by simp [Φ, bilinCLM_apply, hab w]
    rw [hfun, mvfderiv_zero, zero_apply]
  rw [hzero] at hprod
  simpa only [Φ, bilinCLM_apply] using hprod.symm

/-- Symmetry of smooth `Ω`-surfaces `(SPlus, SNeg) ↦ (SNeg, SPlus)`. -/
theorem IsSmoothOmegaSurface.symm
    {SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M}
    (h : IsSmoothOmegaSurface SPlus SNeg) :
    IsSmoothOmegaSurface SNeg SPlus where
  iso := h.iso.symm
  contact x v := by
    have h12 := mvfderiv_bilin_eq_zero (pseudoMetric 3 1) SPlus.lift_mdifferentiable
      SNeg.lift_mdifferentiable (fun w ↦ bilin_eq_zero_of_mem (pseudoMetric 3 1)
        (h.iso.ortho_congruence w) (SPlus.lift_mem w) (SNeg.lift_mem w)) x v
    have hs := (pseudoMetric_isSymm 3 1).eq (SPlus.lift x) (mvfderiv I SNeg.lift x v)
    linarith [h.contact x v]

/-- Every smooth `Ω`-surface `(SPlus, SNeg)` induces a Legendre map
`omegaContactElement h : M → Z` with global smooth spanning sections `SPlus.lift` and `SNeg.lift`.
-/
theorem isLegendreMap_omegaContactElement
    {SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M}
    (h : IsSmoothOmegaSurface SPlus SNeg) :
    IsLegendreMap I (omegaContactElement h) := by
  intro x₀
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ x₀, SPlus.lift, SNeg.lift,
    SPlus.lift_smooth.contMDiffOn, SNeg.lift_smooth.contMDiffOn, ?_, ?_⟩
  · intro x _
    rw [Set.insert_eq, Submodule.span_union,
      ← line_submodule_eq_span (SPlus.lift_mem x) (SPlus.lift_ne_zero x),
      ← line_submodule_eq_span (SNeg.lift_mem x) (SNeg.lift_ne_zero x)]
    rfl
  · intro x _ v
    have h11 := mvfderiv_bilin_eq_zero (pseudoMetric 3 1) SPlus.lift_mdifferentiable
      SPlus.lift_mdifferentiable (fun w ↦ isNullLine_apply (SPlus.null_line w) (SPlus.lift_mem w))
      x v
    have h22 := mvfderiv_bilin_eq_zero (pseudoMetric 3 1) SNeg.lift_mdifferentiable
      SNeg.lift_mdifferentiable (fun w ↦ isNullLine_apply (SNeg.null_line w) (SNeg.lift_mem w))
      x v
    have h12 := mvfderiv_bilin_eq_zero (pseudoMetric 3 1) SPlus.lift_mdifferentiable
      SNeg.lift_mdifferentiable (fun w ↦ bilin_eq_zero_of_mem (pseudoMetric 3 1)
        (h.iso.ortho_congruence w) (SPlus.lift_mem w) (SNeg.lift_mem w)) x v
    have hs1 := (pseudoMetric_isSymm 3 1).eq (SPlus.lift x) (mvfderiv I SPlus.lift x v)
    have hs2 := (pseudoMetric_isSymm 3 1).eq (SNeg.lift x) (mvfderiv I SNeg.lift x v)
    have hs12 := (pseudoMetric_isSymm 3 1).eq (SPlus.lift x) (mvfderiv I SNeg.lift x v)
    have hc := h.contact x v
    refine ⟨by linarith, hc, by linarith, by linarith⟩

/-- Space-form surface recovery `𝔣 = Λ ∩ M ∩ 𝔭⊥` at a contact element `Λ ∈ Z` with respect to
space-form vector `𝔮` and point sphere complex `𝔭`. -/
def pointSphereSection (qVec pVec : PseudoEuclideanSpace 3 1) (Λ : ContactElement) :
    Set (PseudoEuclideanSpace 3 1) :=
  {X ∈ (Λ.1 : Submodule ℝ (PseudoEuclideanSpace 3 1)) |
    X ∈ SpaceForm (pseudoMetric 3 1) qVec ∧ pseudoMetric 3 1 X pVec = 0}

/-- Membership characterization for `pointSphereSection`. -/
theorem mem_pointSphereSection_iff (qVec pVec : PseudoEuclideanSpace 3 1) (Λ : ContactElement)
    {X : PseudoEuclideanSpace 3 1} :
    X ∈ pointSphereSection qVec pVec Λ ↔
      X ∈ (Λ.1 : Submodule ℝ (PseudoEuclideanSpace 3 1)) ∧
        X ∈ SpaceForm (pseudoMetric 3 1) qVec ∧ pseudoMetric 3 1 X pVec = 0 :=
  Iff.rfl

/-- Whenever `Λ` is not contained in `𝔭⊥`, the space-form surface recovery
`pointSphereSection qVec pVec Λ = Λ ∩ M ∩ 𝔭⊥` contains at most one point. -/
theorem pointSphereSection_subsingleton (qVec pVec : PseudoEuclideanSpace 3 1)
    (Λ : ContactElement)
    (hnondeg : ∃ w ∈ (Λ.1 : Submodule ℝ (PseudoEuclideanSpace 3 1)),
      pseudoMetric 3 1 w pVec ≠ 0) :
    (pointSphereSection qVec pVec Λ).Subsingleton := by
  intro X hX Y hY
  rcases hX with ⟨hXΛ, hXM, hXp⟩
  rcases hY with ⟨hYΛ, hYM, hYp⟩
  have hXq : pseudoMetric 3 1 X qVec = -1 := (mem_spaceForm_iff.mp hXM).2
  have hYq : pseudoMetric 3 1 Y qVec = -1 := (mem_spaceForm_iff.mp hYM).2
  rcases hnondeg with ⟨w, hwΛ, hwp⟩
  let U : Submodule ℝ (PseudoEuclideanSpace 3 1) := Λ.1.submodule
  let φ : U →ₗ[ℝ] ℝ := ((pseudoMetric 3 1).flip pVec).comp U.subtype
  have hrange_top : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r * (pseudoMetric 3 1 w pVec)⁻¹) • ⟨w, hwΛ⟩, ?_⟩
    simp only [φ, map_smul, LinearMap.comp_apply, Submodule.subtype_apply, smul_eq_mul]
    change r * (pseudoMetric 3 1 w pVec)⁻¹ * pseudoMetric 3 1 w pVec = r
    rw [mul_assoc, inv_mul_cancel₀ hwp, mul_one]
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self] at hrn
    have hU : Module.finrank ℝ U = 2 := Λ.1.2.2
    omega
  have hX_ker : (⟨X, hXΛ⟩ : U) ∈ LinearMap.ker φ := by
    simp [φ, LinearMap.mem_ker, hXp]
  have hY_ker : (⟨Y, hYΛ⟩ : U) ∈ LinearMap.ker φ := by
    simp [φ, LinearMap.mem_ker, hYp]
  have hX_ne : (⟨X, hXΛ⟩ : U) ≠ 0 := fun h0 ↦ by
    have hX0 : X = 0 := congrArg Subtype.val h0
    rw [hX0, map_zero, LinearMap.zero_apply] at hXq
    norm_num at hXq
  have hspan_le : ℝ ∙ (⟨X, hXΛ⟩ : U) ≤ LinearMap.ker φ :=
    Submodule.span_singleton_le_iff_mem _ _ |>.mpr hX_ker
  have hspan_eq : ℝ ∙ (⟨X, hXΛ⟩ : U) = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hX_ne, hker_dim])
  have hY_mem : (⟨Y, hYΛ⟩ : U) ∈ ℝ ∙ (⟨X, hXΛ⟩ : U) := hspan_eq ▸ hY_ker
  rcases Submodule.mem_span_singleton.mp hY_mem with ⟨c, hc⟩
  have hY_eq : c • X = Y := congrArg Subtype.val hc
  have hc1 : c = 1 := by
    have hq := congrArg (fun z ↦ pseudoMetric 3 1 z qVec) hY_eq
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hXq, hYq] at hq
    linarith
  rw [← hY_eq, hc1, one_smul]

/-- **Section 3.2 (Witnessed Lie–Darboux transformation of `Ω`-surfaces)**:
induced from a finite Darboux transformation `(SPlus, SHatPlus)` with spectral parameter `μ ≠ 0`
together with the permuted isotropic Darboux pair `(SHatPlus, SHatNeg)` satisfying the
Theorem 2.3 permutability intertwining relation
`Γ_{f⁻}^{f̂⁻}(1 - t/μ) ∘ U_τ(t) = U_{τ̂}(t) ∘ Γ_{f⁺}^{f̂⁺}(1 - t/μ)` for all `t ≠ μ`. -/
structure IsLieDarbouxTransformWith
    (SPlus SNeg SHatPlus SHatNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M)
    (μ : ℝ)
    (τ : M → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1))
    (τForm : SmoothForm I M (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0)
    (τHat : M → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1))
    (τHatForm : SmoothForm I M (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0) :
    Prop where
  /-- `(SPlus, SNeg)` is a smooth `Ω`-surface (including the Legendre contact condition). -/
  omega : IsSmoothOmegaSurface SPlus SNeg
  /-- `(SHatPlus, SHatNeg)` is a smooth `Ω`-surface (including the Legendre contact condition). -/
  omegaHat : IsSmoothOmegaSurface SHatPlus SHatNeg
  /-- Witnessed isotropic Darboux pair `(SPlus, SNeg)` with `(τ, τForm)`. -/
  iso : IsIsotropicDarbouxWith (pseudoMetric_isSymm 3 1) SPlus SNeg τ τForm
  /-- Witnessed isotropic Darboux pair `(SHatPlus, SHatNeg)` with `(τHat, τHatForm)`. -/
  isoHat : IsIsotropicDarbouxWith (pseudoMetric_isSymm 3 1) SHatPlus SHatNeg τHat τHatForm
  /-- Finite `μ`-Darboux pair `(SPlus, SHatPlus)`. -/
  darbouxPlus : IsDarbouxPair (pseudoMetric_isSymm 3 1) SPlus SHatPlus μ
  /-- Finite `μ`-Darboux pair `(SNeg, SHatNeg)`. -/
  darbouxNeg : IsDarbouxPair (pseudoMetric_isSymm 3 1) SNeg SHatNeg μ
  /-- Permutability intertwining identity
  `Γ_{f⁻}^{f̂⁻}(1 - t/μ) ∘ U_τ(t) = U_{τ̂}(t) ∘ Γ_{f⁺}^{f̂⁺}(1 - t/μ)` for all `t ≠ μ`. -/
  intertwine : ∀ (x : M) (t : ℝ), t ≠ μ →
    (pseudoMetric 3 1).lorentzBoost (SNeg.f x) (SHatNeg.f x) (1 - t / μ) ∘ₗ
        (pseudoMetric 3 1).unipotentGauge (τ x) t =
      (pseudoMetric 3 1).unipotentGauge (τHat x) t ∘ₗ
        (pseudoMetric 3 1).lorentzBoost (SPlus.f x) (SHatPlus.f x) (1 - t / μ)

private theorem unipotentGauge_neg_biv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (biv : ExteriorAlgebra ℝ V) (t : ℝ) :
    B.unipotentGauge (-biv) t = B.unipotentGauge biv (-t) := by
  ext y
  simp [B.unipotentGauge_apply, map_neg, LinearMap.neg_apply, smul_neg, neg_smul]

private theorem wedgeSkewEndo_sq_of_inWedgeTwoLines {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L₁ L₂ : Projectivization ℝ V} (hL₁ : B.IsNullLine L₁) (hL₂ : B.IsNullLine L₂)
    (hortho : B L₁.rep L₂.rep = 0) {biv : ExteriorAlgebra ℝ V}
    (hbiv : InWedgeTwoLines L₁ L₂ biv) :
    B.wedgeSkewEndo biv ∘ₗ B.wedgeSkewEndo biv = 0 := by
  rcases Submodule.mem_span_singleton.mp hbiv with ⟨c, rfl⟩
  rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
    B.wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic hB
      (isNullLine_apply hL₁ (rep_mem_line L₁))
      (isNullLine_apply hL₂ (rep_mem_line L₂)) hortho,
    smul_zero, smul_zero]

private theorem intertwine_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {L₁ L₂ L₁' L₂' : Projectivization ℝ V}
    {τ τ' : ExteriorAlgebra ℝ V}
    (hsq : B.wedgeSkewEndo τ ∘ₗ B.wedgeSkewEndo τ = 0)
    (hsq' : B.wedgeSkewEndo τ' ∘ₗ B.wedgeSkewEndo τ' = 0) {lam t : ℝ}
    (h : B.lorentzBoost L₂ L₂' lam ∘ₗ B.unipotentGauge τ t =
      B.unipotentGauge τ' t ∘ₗ B.lorentzBoost L₁ L₁' lam) :
    B.lorentzBoost L₁ L₁' lam ∘ₗ B.unipotentGauge (-τ) t =
      B.unipotentGauge (-τ') t ∘ₗ B.lorentzBoost L₂ L₂' lam := by
  rw [unipotentGauge_neg_biv, unipotentGauge_neg_biv]
  calc B.lorentzBoost L₁ L₁' lam ∘ₗ B.unipotentGauge τ (-t)
      = (B.unipotentGauge τ' (-t) ∘ₗ B.unipotentGauge τ' t) ∘ₗ
          B.lorentzBoost L₁ L₁' lam ∘ₗ B.unipotentGauge τ (-t) := by
        rw [B.unipotentGauge_comp hsq' (-t) t, neg_add_cancel, B.unipotentGauge_zero,
          LinearMap.id_comp]
    _ = B.unipotentGauge τ' (-t) ∘ₗ
          (B.unipotentGauge τ' t ∘ₗ B.lorentzBoost L₁ L₁' lam) ∘ₗ
          B.unipotentGauge τ (-t) := by
        simp only [LinearMap.comp_assoc]
    _ = B.unipotentGauge τ' (-t) ∘ₗ
          (B.lorentzBoost L₂ L₂' lam ∘ₗ B.unipotentGauge τ t) ∘ₗ
          B.unipotentGauge τ (-t) := by rw [← h]
    _ = B.unipotentGauge τ' (-t) ∘ₗ B.lorentzBoost L₂ L₂' lam ∘ₗ
          (B.unipotentGauge τ t ∘ₗ B.unipotentGauge τ (-t)) := by
        simp only [LinearMap.comp_assoc]
    _ = B.unipotentGauge τ' (-t) ∘ₗ B.lorentzBoost L₂ L₂' lam := by
        rw [B.unipotentGauge_comp hsq t (-t), add_neg_cancel, B.unipotentGauge_zero,
          LinearMap.comp_id]

/-- Symmetry of witnessed Lie–Darboux transformations under swapping `(SPlus, SNeg)` and
`(SHatPlus, SHatNeg)` while negating `τ` and `τHat`. -/
theorem IsLieDarbouxTransformWith.symm
    {SPlus SNeg SHatPlus SHatNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M}
    {μ : ℝ}
    {τ : M → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1)}
    {τForm : SmoothForm I M (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0}
    {τHat : M → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1)}
    {τHatForm : SmoothForm I M (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0}
    (h : IsLieDarbouxTransformWith SPlus SNeg SHatPlus SHatNeg μ τ τForm τHat τHatForm) :
    IsLieDarbouxTransformWith SNeg SPlus SHatNeg SHatPlus μ
      (fun x ↦ -τ x) (-τForm) (fun x ↦ -τHat x) (-τHatForm) where
  omega := h.omega.symm
  omegaHat := h.omegaHat.symm
  iso := h.iso.symm
  isoHat := h.isoHat.symm
  darbouxPlus := h.darbouxNeg
  darbouxNeg := h.darbouxPlus
  intertwine x t ht :=
    intertwine_symm
      (wedgeSkewEndo_sq_of_inWedgeTwoLines (pseudoMetric_isSymm 3 1) (SPlus.null_line x)
        (SNeg.null_line x) (h.iso.ortho_congruence x) (h.iso.tau_mem x))
      (wedgeSkewEndo_sq_of_inWedgeTwoLines (pseudoMetric_isSymm 3 1) (SHatPlus.null_line x)
        (SHatNeg.null_line x) (h.isoHat.ortho_congruence x) (h.isoHat.tau_mem x))
      (h.intertwine x t ht)

/-- **Section 3.2 (Lie–Darboux transformation of `Ω`-surfaces)**: induced from a finite Darboux
transform `SHatPlus` of `SPlus` with spectral parameter `μ ≠ 0` together with the unique fourth
isothermic sphere congruence `SHatNeg` given by Theorem 2.3 (`permiso_isotropic_darboux`),
spanning `ΛHat = fHatPlus ⊕ fHatNeg` and satisfying permutability intertwining. -/
@[expose] def IsLieDarbouxTransform
    (SPlus SNeg SHatPlus SHatNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M)
    (μ : ℝ) : Prop :=
  ∃ τ τForm τHat τHatForm,
    IsLieDarbouxTransformWith SPlus SNeg SHatPlus SHatNeg μ τ τForm τHat τHatForm

/-- Symmetry of `IsLieDarbouxTransform` under swapping the plus and minus sphere congruences. -/
theorem IsLieDarbouxTransform.symm
    {SPlus SNeg SHatPlus SHatNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M} {μ : ℝ}
    (h : IsLieDarbouxTransform SPlus SNeg SHatPlus SHatNeg μ) :
    IsLieDarbouxTransform SNeg SPlus SHatNeg SHatPlus μ := by
  rcases h with ⟨τ, τForm, τHat, τHatForm, hw⟩
  exact ⟨_, _, _, _, hw.symm⟩

/-- **Theorem 2.3 applied to Lie–Darboux transformations**: given an `Ω`-surface `(SPlus, SNeg)`
witnessed by `(τ, τForm)` (`τ ≠ 0`) with Legendre contact condition `hcontact` and a `μ`-Darboux
transform `SHatPlus` of `SPlus` non-orthogonal to `SNeg`, permutability
(`permiso_isotropic_darboux`) produces a fourth smooth isothermic sphere congruence `SHatNeg`
forming a Lie–Darboux transform `(SHatPlus, SHatNeg)` with unique null-line map `SHatNeg.f`. -/
theorem lieDarbouxTransform_of_permiso
    (SPlus SNeg SHatPlus : SmoothIsothermicSurface (pseudoMetric 3 1) I M) {μ : ℝ}
    (hDarboux : IsDarbouxPair (pseudoMetric_isSymm 3 1) SPlus SHatPlus μ)
    (τ : M → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1))
    (τForm : SmoothForm I M (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0)
    (hIso : IsIsotropicDarbouxWith (pseudoMetric_isSymm 3 1) SPlus SNeg τ τForm)
    (hcontact : ∀ (x : M) (v : TangentSpace I x),
      pseudoMetric 3 1 (mvfderiv I SPlus.lift x v) (SNeg.lift x) = 0)
    (hno_neg : ∀ x : M, (pseudoMetric 3 1).NotOrthoLines (SNeg.f x) (SHatPlus.f x))
    (hτ_ne : ∀ x : M, τ x ≠ 0)
    (heta_ne : ∃ tauHatForm :
        SmoothForm I M (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0,
      (∀ (x : M) (y : PseudoEuclideanSpace 3 1),
        tauHatForm.1 x ![] y = (pseudoMetric 3 1).wedgeSkewEndo
          ((μ * pseudoMetric 3 1 (SHatPlus.lift x) (SPlus.lift x) *
              pseudoMetric 3 1 (SHatPlus.lift x) (SNeg.lift x))⁻¹ •
            (ExteriorAlgebra.ι ℝ (SHatPlus.lift x) *
              ExteriorAlgebra.ι ℝ ((pseudoMetric 3 1).wedgeSkewEndo
                (ExteriorAlgebra.ι ℝ (SPlus.lift x) * ExteriorAlgebra.ι ℝ (SNeg.lift x))
                  (SHatPlus.lift x)))) y) ∧
      ∀ x : M, (SHatPlus.eta - mextDerivₗ I 0 tauHatForm).1 x ≠ 0) :
    ∃ SHatNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M,
      IsLieDarbouxTransform SPlus SNeg SHatPlus SHatNeg μ ∧
      ∀ fHatNeg' : M → Projectivization ℝ (PseudoEuclideanSpace 3 1),
        (∀ x : M, (pseudoMetric 3 1).IsNullLine (fHatNeg' x) ∧
          (pseudoMetric 3 1).NotOrthoLines (SNeg.f x) (fHatNeg' x) ∧
          pseudoMetric 3 1 (SHatPlus.f x).rep (fHatNeg' x).rep = 0 ∧
          ∃ tauHat' : ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1),
            InWedgeTwoLines (SHatPlus.f x) (fHatNeg' x) tauHat' ∧
            ∃ t : ℝ, t ≠ 0 ∧ t ≠ μ ∧
              (pseudoMetric 3 1).lorentzBoost (SNeg.f x) (fHatNeg' x) (1 - t / μ) ∘ₗ
                  (pseudoMetric 3 1).unipotentGauge (τ x) t =
                (pseudoMetric 3 1).unipotentGauge tauHat' t ∘ₗ
                  (pseudoMetric 3 1).lorentzBoost (SPlus.f x) (SHatPlus.f x) (1 - t / μ)) →
        fHatNeg' = SHatNeg.f := by
  have hperm := permiso_isotropic_darboux (pseudoMetric_isSymm 3 1) SPlus SHatPlus SNeg
    hDarboux τ τForm hIso hno_neg hτ_ne
  rcases hperm with ⟨hmain, ⟨tauHatForm, htauHatForm, hbuild⟩, huniq⟩
  rcases heta_ne with ⟨tauHatForm', htauHatForm', hne'⟩
  have hform_eq : tauHatForm = tauHatForm' := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦ ?_)
    have hu : u = ![] := Subsingleton.elim u ![]
    rw [hu]
    exact ContinuousLinearMap.ext fun y ↦ (htauHatForm x y).trans (htauHatForm' x y).symm
  rw [hform_eq] at hbuild
  obtain ⟨SHatNeg, hf_eq, hlift_eq, _, hD_neg, hIso_hat_with, hIso_hat⟩ := hbuild hne'
  have hcontact_hat : ∀ (x : M) (v : TangentSpace I x),
      pseudoMetric 3 1 (mvfderiv I SHatPlus.lift x v) (SHatNeg.lift x) = 0 :=
    permiso_hat_contact_ortho (pseudoMetric_isSymm 3 1) SHatPlus SNeg SHatNeg τ τForm hIso
      hτ_ne hD_neg hlift_eq (fun x ↦ by rw [hlift_eq]; exact (hmain x).2.2.1)
  have hLD_with : IsLieDarbouxTransformWith SPlus SNeg SHatPlus SHatNeg μ τ τForm _ tauHatForm' :=
    { omega := ⟨hIso.toIsIsotropicDarbouxPair, hcontact⟩
      omegaHat := ⟨hIso_hat, hcontact_hat⟩
      iso := hIso
      isoHat := hIso_hat_with
      darbouxPlus := hDarboux
      darbouxNeg := hD_neg
      intertwine := fun x t ht ↦ by
        rw [hf_eq]
        exact (hmain x).2.2.2.2.2 t ht }
  refine ⟨SHatNeg, ⟨τ, τForm, _, tauHatForm', hLD_with⟩,
    fun fHatNeg' h' ↦ (huniq fHatNeg' h').trans hf_eq.symm⟩

/-- **Section 3.2 (Discrete `Ω`-surface, [BHJ+23, Theorem 6.2])**: a discrete Legendre congruence
spanned at every vertex `v ∈ D` by an isotropic Darboux pair `(FPlus, FNeg)` of discrete
isothermic sphere congruences sharing the edge labeling `edgeLabel` (`FPlus_v ≠ FNeg_v`,
`FPlus_v ⊥ FNeg_v`), together with vertex bivectors `τ_v ∈ FPlus_v ∧ FNeg_v` whose unipotent gauge
transformations `U_{τ_v}(t)` intertwine the discrete connections `Γ^+` and `Γ^-` along every
horizontal and vertical edge of `D`. -/
def IsDiscreteOmegaSurface {D : Set (ℤ × ℤ)}
    (FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D) : Prop :=
  FPlus.edgeLabel = FNeg.edgeLabel ∧
  (∀ v ∈ D, FPlus.F v ≠ FNeg.F v) ∧
  (∀ v ∈ D, pseudoMetric 3 1 (FPlus.F v).rep (FNeg.F v).rep = 0) ∧
  ∃ τ : ℤ × ℤ → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1),
    (∀ v ∈ D, InWedgeTwoLines (FPlus.F v) (FNeg.F v) (τ v)) ∧
    (∀ m n : ℤ, IsElemQuad D m n →
      ∀ t : ℝ, t ≠ FPlus.edgeLabel (m, n) (m + 1, n) →
        discreteConn (pseudoMetric 3 1) FNeg.F FNeg.edgeLabel (m + 1, n) (m, n) t ∘ₗ
            (pseudoMetric 3 1).unipotentGauge (τ (m, n)) t =
          (pseudoMetric 3 1).unipotentGauge (τ (m + 1, n)) t ∘ₗ
            discreteConn (pseudoMetric 3 1) FPlus.F FPlus.edgeLabel (m + 1, n) (m, n) t ∧
        discreteConn (pseudoMetric 3 1) FNeg.F FNeg.edgeLabel (m + 1, n + 1) (m, n + 1) t ∘ₗ
            (pseudoMetric 3 1).unipotentGauge (τ (m, n + 1)) t =
          (pseudoMetric 3 1).unipotentGauge (τ (m + 1, n + 1)) t ∘ₗ
            discreteConn (pseudoMetric 3 1) FPlus.F FPlus.edgeLabel (m + 1, n + 1) (m, n + 1) t) ∧
    (∀ m n : ℤ, IsElemQuad D m n →
      ∀ t : ℝ, t ≠ FPlus.edgeLabel (m, n) (m, n + 1) →
        discreteConn (pseudoMetric 3 1) FNeg.F FNeg.edgeLabel (m, n + 1) (m, n) t ∘ₗ
            (pseudoMetric 3 1).unipotentGauge (τ (m, n)) t =
          (pseudoMetric 3 1).unipotentGauge (τ (m, n + 1)) t ∘ₗ
            discreteConn (pseudoMetric 3 1) FPlus.F FPlus.edgeLabel (m, n + 1) (m, n) t ∧
        discreteConn (pseudoMetric 3 1) FNeg.F FNeg.edgeLabel (m + 1, n + 1) (m + 1, n) t ∘ₗ
            (pseudoMetric 3 1).unipotentGauge (τ (m + 1, n)) t =
          (pseudoMetric 3 1).unipotentGauge (τ (m + 1, n + 1)) t ∘ₗ
            discreteConn (pseudoMetric 3 1) FPlus.F FPlus.edgeLabel (m + 1, n + 1) (m + 1, n) t)

/-- Symmetry of discrete `Ω`-surfaces `(FPlus, FNeg) ↦ (FNeg, FPlus)` by negating `τ`. -/
theorem IsDiscreteOmegaSurface.symm {D : Set (ℤ × ℤ)}
    {FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D}
    (h : IsDiscreteOmegaSurface FPlus FNeg) :
    IsDiscreteOmegaSurface FNeg FPlus := by
  rcases h with ⟨hlab, hne, hortho, τ, hτ_mem, hhoriz, hvert⟩
  have hsq (v : ℤ × ℤ) (hv : v ∈ D) :
      (pseudoMetric 3 1).wedgeSkewEndo (τ v) ∘ₗ (pseudoMetric 3 1).wedgeSkewEndo (τ v) = 0 :=
    wedgeSkewEndo_sq_of_inWedgeTwoLines (pseudoMetric_isSymm 3 1) (FPlus.null_line v hv)
      (FNeg.null_line v hv) (hortho v hv) (hτ_mem v hv)
  refine ⟨hlab.symm, fun v hv ↦ (hne v hv).symm,
    fun v hv ↦ ((pseudoMetric_isSymm 3 1).eq _ _).trans (hortho v hv),
    fun v ↦ -τ v, fun v hv ↦ ?_, fun m n hq t ht ↦ ?_, fun m n hq t ht ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp (hτ_mem v hv) with ⟨c, hc⟩
    rw [inWedgeTwoLines_iff, Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    have hanti : ExteriorAlgebra.ι ℝ (FPlus.F v).rep * ExteriorAlgebra.ι ℝ (FNeg.F v).rep =
        -(ExteriorAlgebra.ι ℝ (FNeg.F v).rep * ExteriorAlgebra.ι ℝ (FPlus.F v).rep) := by
      have hs := ExteriorAlgebra.ι_sq_zero (R := ℝ) ((FPlus.F v).rep + (FNeg.F v).rep)
      simp only [map_add, add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hs
      exact eq_neg_of_add_eq_zero_right hs
    dsimp only
    rw [← hc, hanti, smul_neg, neg_neg]
  · have hq' := (isElemQuad_def D m n).mp hq
    have ht' : t ≠ FPlus.edgeLabel (m, n) (m + 1, n) := by rwa [hlab]
    rcases hhoriz m n hq t ht' with ⟨h1, h2⟩
    simp only [discreteConn_def, hlab] at h1 h2 ⊢
    exact ⟨intertwine_symm (hsq _ hq'.1) (hsq _ hq'.2.1) h1,
      intertwine_symm (hsq _ hq'.2.2.2) (hsq _ hq'.2.2.1) h2⟩
  · have hq' := (isElemQuad_def D m n).mp hq
    have ht' : t ≠ FPlus.edgeLabel (m, n) (m, n + 1) := by rwa [hlab]
    rcases hvert m n hq t ht' with ⟨h1, h2⟩
    simp only [discreteConn_def, hlab] at h1 h2 ⊢
    exact ⟨intertwine_symm (hsq _ hq'.1) (hsq _ hq'.2.2.2) h1,
      intertwine_symm (hsq _ hq'.2.1) (hsq _ hq'.2.2.1) h2⟩

end SurfaceApplications

section OmegaCubeAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem proj_eq_of_smul_reps {L₁ L₂ : Projectivization ℝ V} {a b : ℝ} (ha : a ≠ 0)
    (heq : a • L₁.rep = b • L₂.rep) : L₁ = L₂ := by
  rw [← L₁.mk_rep, ← L₂.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨a⁻¹ * b, by rw [mul_smul, ← heq, inv_smul_smul₀ ha]⟩

private theorem wedgeSkewEndo_inj_on_inWedgeTwoLines {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : ∀ v : V, (∀ y : V, B v y = 0) → v = 0)
    {L₁ L₂ : Projectivization ℝ V} (hne : L₁ ≠ L₂) {τ₁ τ₂ : ExteriorAlgebra ℝ V}
    (h₁ : InWedgeTwoLines L₁ L₂ τ₁) (h₂ : InWedgeTwoLines L₁ L₂ τ₂)
    (heq : B.wedgeSkewEndo τ₁ = B.wedgeSkewEndo τ₂) : τ₁ = τ₂ := by
  rcases Submodule.mem_span_singleton.mp h₁ with ⟨c₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp h₂ with ⟨c₂, rfl⟩
  by_cases hc : c₁ = c₂
  · rw [hc]
  · exfalso
    have hy : ∃ y : V, B L₁.rep y ≠ 0 := by
      by_contra h
      exact L₁.rep_ne_zero (hnd L₁.rep fun y ↦ Classical.byContradiction fun hne' ↦ h ⟨y, hne'⟩)
    rcases hy with ⟨y, hy⟩
    have hhy : B y L₁.rep ≠ 0 := fun h0 ↦ hy ((hB.eq _ _).trans h0)
    have hfun := LinearMap.congr_fun heq y
    simp only [map_smul, LinearMap.smul_apply, B.wedgeSkewEndo_ι_mul_ι] at hfun
    have hdiff : (c₁ - c₂) • (B y L₁.rep • L₂.rep - B y L₂.rep • L₁.rep) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hfun
    exact hne.symm (proj_eq_of_smul_reps hhy
      (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hc))))

private def omegaCubeTau (B : LinearMap.BilinForm ℝ V)
    (Lp_i Lp_j Lp_l Ln_j : Projectivization ℝ V) (m₁ m₂ : ℝ) : ExteriorAlgebra ℝ V :=
  let v := B.lorentzBoost Lp_i Lp_j (1 - m₂ / m₁) Lp_l.rep
  (m₂ * B v Lp_j.rep * B v Ln_j.rep)⁻¹ •
    (ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ
      (B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ Lp_j.rep * ExteriorAlgebra.ι ℝ Ln_j.rep) v))

private theorem omegaCube_half {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {Lp_i Lp_j Lp_l Lp_k Ln_i Ln_j Ln_l Ln_k : Projectivization ℝ V}
    {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁₂ : m₁ ≠ m₂)
    (hnp_i : B.IsNullLine Lp_i) (hnp_j : B.IsNullLine Lp_j)
    (hnp_l : B.IsNullLine Lp_l) (hnp_k : B.IsNullLine Lp_k)
    (hnn_i : B.IsNullLine Ln_i) (hnn_j : B.IsNullLine Ln_j) (hnn_l : B.IsNullLine Ln_l)
    (hno_p_ij : B.NotOrthoLines Lp_i Lp_j) (hno_p_il : B.NotOrthoLines Lp_i Lp_l)
    (hno_p_jk : B.NotOrthoLines Lp_j Lp_k) (hno_n_il : B.NotOrthoLines Ln_i Ln_l)
    (hno_n_jk : B.NotOrthoLines Ln_j Ln_k) (hne_j : Lp_j ≠ Ln_j)
    (hor_i : B Lp_i.rep Ln_i.rep = 0) (hor_j : B Lp_j.rep Ln_j.rep = 0)
    (hor_l : B Lp_l.rep Ln_l.rep = 0)
    (hperm_p : B.lorentzBoost Lp_i Lp_j (1 - m₂ / m₁) Lp_l.rep ∈ Lp_k.submodule)
    (hperm_n : B.lorentzBoost Ln_i Ln_j (1 - m₂ / m₁) Ln_l.rep ∈ Ln_k.submodule)
    {τ_i τ_j τ_l : ExteriorAlgebra ℝ V}
    (hτi_mem : InWedgeTwoLines Lp_i Ln_i τ_i) (hτj_mem : InWedgeTwoLines Lp_j Ln_j τ_j)
    (hτl_mem : InWedgeTwoLines Lp_l Ln_l τ_l) (hτj_ne : τ_j ≠ 0)
    (hint_ij : ∀ t : ℝ, t ≠ m₁ →
      B.lorentzBoost Ln_i Ln_j (1 - t / m₁) ∘ₗ B.unipotentGauge τ_i t =
        B.unipotentGauge τ_j t ∘ₗ B.lorentzBoost Lp_i Lp_j (1 - t / m₁))
    (hint_il : ∀ t : ℝ, t ≠ m₂ →
      B.lorentzBoost Ln_i Ln_l (1 - t / m₂) ∘ₗ B.unipotentGauge τ_i t =
        B.unipotentGauge τ_l t ∘ₗ B.lorentzBoost Lp_i Lp_l (1 - t / m₂)) :
    let τ_k := omegaCubeTau B Lp_i Lp_j Lp_l Ln_j m₁ m₂
    InWedgeTwoLines Lp_k Ln_k τ_k ∧ τ_k ≠ 0 ∧
      ∀ t : ℝ, t ≠ m₂ →
        B.lorentzBoost Ln_j Ln_k (1 - t / m₂) ∘ₗ B.unipotentGauge τ_j t =
          B.unipotentGauge τ_k t ∘ₗ B.lorentzBoost Lp_j Lp_k (1 - t / m₂) := by
  have ht₁_ne0 : |m₂| + 1 ≠ 0 := ne_of_gt (by linarith [abs_nonneg m₂])
  have ht₁_ne : |m₂| + 1 ≠ m₂ := ne_of_gt (by linarith [le_abs_self m₂])
  have hsq_τi := wedgeSkewEndo_sq_of_inWedgeTwoLines hB hnp_i hnn_i hor_i hτi_mem
  have hmem_il : B.unipotentGauge τ_i m₂ Lp_l.rep ∈ Ln_l.submodule :=
    (intertwine_implies_lift_mem hB hnn_i hnp_l hnn_l hno_p_il hno_n_il hor_l hm₂ ht₁_ne0 ht₁_ne
      hsq_τi hτl_mem (hint_il (|m₂| + 1) ht₁_ne) (rep_mem_line Lp_l) Lp_l.rep_ne_zero).2
  set lam₁₂ : ℝ := 1 - m₂ / m₁
  have hlam₁₂ : lam₁₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hm₁₂.symm ((div_eq_one_iff_eq hm₁).mp h.symm)
  set v : V := B.lorentzBoost Lp_i Lp_j lam₁₂ Lp_l.rep
  have hv_ne : v ≠ 0 := fun h0 ↦ Lp_l.rep_ne_zero <| by
    have hid := LinearMap.congr_fun
      (B.lorentzBoost_comp hB hnp_i hnp_j hno_p_ij (inv_ne_zero hlam₁₂) hlam₁₂) Lp_l.rep
    simp only [LinearMap.comp_apply, inv_mul_cancel₀ hlam₁₂, B.lorentzBoost_one,
      LinearMap.id_apply] at hid
    change B.lorentzBoost Lp_i Lp_j lam₁₂⁻¹ v = Lp_l.rep at hid
    rw [h0, map_zero] at hid; exact hid.symm
  have hmem_jk : B.unipotentGauge τ_j m₂ v ∈ Ln_k.submodule := by
    have heval := LinearMap.congr_fun (hint_ij m₂ hm₁₂.symm) Lp_l.rep
    simp only [LinearMap.comp_apply] at heval; rw [← heval]
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hmem_il
    rcases hmem_il with ⟨a, ha⟩; rw [← ha, map_smul]; exact Ln_k.submodule.smul_mem a hperm_n
  have hsq_τj := wedgeSkewEndo_sq_of_inWedgeTwoLines hB hnp_j hnn_j hor_j hτj_mem
  have hU_ne : B.unipotentGauge τ_j m₂ v ≠ 0 := fun h0 ↦ hv_ne <| by
    have hid := LinearMap.congr_fun (B.unipotentGauge_comp hsq_τj (-m₂) m₂) v
    simp only [LinearMap.comp_apply, neg_add_cancel, B.unipotentGauge_zero,
      LinearMap.id_apply, h0, map_zero] at hid
    exact hid.symm
  rcases Submodule.mem_span_singleton.mp hτj_mem with ⟨c₀, hc₀⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hτj_ne (by rw [← hc₀, h0, zero_smul])
  have hU_fix : B.unipotentGauge τ_j m₂ Ln_j.rep = Ln_j.rep := by
    rw [B.unipotentGauge_apply, ← hc₀, map_smul, LinearMap.smul_apply, B.wedgeSkewEndo_ι_mul_ι,
      (hB.eq _ _).trans hor_j, isNullLine_apply hnn_j (rep_mem_line Ln_j)]; simp
  have hB_nj_v : B Ln_j.rep v ≠ 0 := by
    have hiso := B.unipotentGauge_isometry hB hsq_τj m₂ Ln_j.rep v
    rw [hU_fix] at hiso; rw [← hiso]
    exact (B.notOrthoLines_iff_of_mem (rep_mem_line Ln_j) Ln_j.rep_ne_zero hmem_jk hU_ne).mp
      hno_n_jk
  have hno_nj_pk : B.NotOrthoLines Ln_j Lp_k :=
    (B.notOrthoLines_iff_of_mem (rep_mem_line Ln_j) Ln_j.rep_ne_zero hperm_p hv_ne).mpr hB_nj_v
  have hint_jk := permiso_intertwine_of_lift hB hne_j hnp_j hnn_j hnp_k
    (rep_mem_line Lp_j) Lp_j.rep_ne_zero (rep_mem_line Ln_j) Ln_j.rep_ne_zero
    hperm_p hv_ne hor_j hno_p_jk hno_nj_pk hm₂ hτj_mem hτj_ne hmem_jk
  have hB_pj_v : B Lp_j.rep v ≠ 0 :=
    (B.notOrthoLines_iff_of_mem (rep_mem_line Lp_j) Lp_j.rep_ne_zero hperm_p hv_ne).mp hno_p_jk
  have hB_v_pj : B v Lp_j.rep ≠ 0 := fun h0 ↦ hB_pj_v ((hB.eq _ _).trans h0)
  have hB_v_nj : B v Ln_j.rep ≠ 0 := fun h0 ↦ hB_nj_v ((hB.eq _ _).trans h0)
  set w : V := B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ Lp_j.rep * ExteriorAlgebra.ι ℝ Ln_j.rep) v
  have hmem_k : InWedgeTwoLines Lp_k Ln_k (omegaCubeTau B Lp_i Lp_j Lp_l Ln_j m₁ m₂) := by
    have hU_exp : B.unipotentGauge τ_j m₂ v = v + (m₂ * c₀) • w := by
      rw [B.unipotentGauge_apply, ← hc₀, map_smul, LinearMap.smul_apply, smul_smul]
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hmem_jk hperm_p
    rcases hmem_jk with ⟨β, hβ⟩; rcases hperm_p with ⟨α, hα⟩; rw [hU_exp] at hβ
    have hmul := congrArg (fun z ↦ ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ z) hβ
    simp only [map_smul, map_add, mul_add, Algebra.mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
      zero_add] at hmul
    have hvw : ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w =
        ((m₂ * c₀)⁻¹ * β * α) • (ExteriorAlgebra.ι ℝ Lp_k.rep * ExteriorAlgebra.ι ℝ Ln_k.rep) := by
      rw [← inv_smul_smul₀ (mul_ne_zero hm₂ hc₀_ne) (ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w),
        ← hmul, ← hα, map_smul, Algebra.smul_mul_assoc, smul_smul, smul_smul]
    rw [inWedgeTwoLines_iff, Submodule.mem_span_singleton]
    refine ⟨(m₂ * B v Lp_j.rep * B v Ln_j.rep)⁻¹ * ((m₂ * c₀)⁻¹ * β * α), ?_⟩
    simp only [omegaCubeTau, lam₁₂, v, w, hvw, smul_smul]
  have hτk_ne : omegaCubeTau B Lp_i Lp_j Lp_l Ln_j m₁ m₂ ≠ 0 := fun h0 ↦ by
    have heval := congrArg (fun ξ ↦ B.wedgeSkewEndo ξ Lp_j.rep) h0
    simp only [omegaCubeTau, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply] at heval
    change _ • B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w) Lp_j.rep = 0 at heval
    have hB_pj_w : B Lp_j.rep w = 0 := by
      simp only [w, B.wedgeSkewEndo_ι_mul_ι, map_sub, map_smul, smul_eq_mul, hor_j,
        isNullLine_apply hnp_j (rep_mem_line Lp_j), mul_zero, sub_self]
    rw [B.wedgeSkewEndo_ι_mul_ι, hB_pj_w, zero_smul, sub_zero, smul_smul] at heval
    have hcoeff : (m₂ * B v Lp_j.rep * B v Ln_j.rep)⁻¹ * B Lp_j.rep v ≠ 0 :=
      mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero hm₂ hB_v_pj) hB_v_nj)) hB_pj_v
    have hw0 : w = 0 := (smul_eq_zero.mp heval).resolve_left hcoeff
    simp only [w, B.wedgeSkewEndo_ι_mul_ι, sub_eq_zero] at hw0
    exact hne_j.symm (proj_eq_of_smul_reps hB_v_pj hw0)
  exact ⟨hmem_k, hτk_ne, hint_jk⟩

private theorem omegaCube_spec {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : ∀ v : V, (∀ y : V, B v y = 0) → v = 0)
    {Lp_i Lp_j Lp_l Lp_k Ln_i Ln_j Ln_l Ln_k : Projectivization ℝ V}
    {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁₂ : m₁ ≠ m₂)
    (hnp_i : B.IsNullLine Lp_i) (hnp_j : B.IsNullLine Lp_j)
    (hnp_l : B.IsNullLine Lp_l) (hnp_k : B.IsNullLine Lp_k)
    (hnn_i : B.IsNullLine Ln_i) (hnn_j : B.IsNullLine Ln_j) (hnn_l : B.IsNullLine Ln_l)
    (hno_p_ij : B.NotOrthoLines Lp_i Lp_j) (hno_p_il : B.NotOrthoLines Lp_i Lp_l)
    (hno_p_jk : B.NotOrthoLines Lp_j Lp_k) (hno_p_lk : B.NotOrthoLines Lp_l Lp_k)
    (hno_n_ij : B.NotOrthoLines Ln_i Ln_j) (hno_n_il : B.NotOrthoLines Ln_i Ln_l)
    (hno_n_jk : B.NotOrthoLines Ln_j Ln_k) (hno_n_lk : B.NotOrthoLines Ln_l Ln_k)
    (hne_j : Lp_j ≠ Ln_j) (hne_l : Lp_l ≠ Ln_l) (hne_k : Lp_k ≠ Ln_k)
    (hor_i : B Lp_i.rep Ln_i.rep = 0) (hor_j : B Lp_j.rep Ln_j.rep = 0)
    (hor_l : B Lp_l.rep Ln_l.rep = 0)
    (hperm_p : B.lorentzBoost Lp_i Lp_j (1 - m₂ / m₁) Lp_l.rep ∈ Lp_k.submodule)
    (hperm_p_symm : B.lorentzBoost Lp_i Lp_l (1 - m₁ / m₂) Lp_j.rep ∈ Lp_k.submodule)
    (hperm_n : B.lorentzBoost Ln_i Ln_j (1 - m₂ / m₁) Ln_l.rep ∈ Ln_k.submodule)
    (hperm_n_symm : B.lorentzBoost Ln_i Ln_l (1 - m₁ / m₂) Ln_j.rep ∈ Ln_k.submodule)
    (hflat_p : ∀ t : ℝ, t ≠ m₁ → t ≠ m₂ →
      B.lorentzBoost Lp_j Lp_k (1 - t / m₂) ∘ₗ B.lorentzBoost Lp_i Lp_j (1 - t / m₁) =
        B.lorentzBoost Lp_l Lp_k (1 - t / m₁) ∘ₗ B.lorentzBoost Lp_i Lp_l (1 - t / m₂))
    (hflat_n : ∀ t : ℝ, t ≠ m₁ → t ≠ m₂ →
      B.lorentzBoost Ln_j Ln_k (1 - t / m₂) ∘ₗ B.lorentzBoost Ln_i Ln_j (1 - t / m₁) =
        B.lorentzBoost Ln_l Ln_k (1 - t / m₁) ∘ₗ B.lorentzBoost Ln_i Ln_l (1 - t / m₂))
    {τ_i τ_j τ_l : ExteriorAlgebra ℝ V}
    (hτi_mem : InWedgeTwoLines Lp_i Ln_i τ_i) (hτj_mem : InWedgeTwoLines Lp_j Ln_j τ_j)
    (hτl_mem : InWedgeTwoLines Lp_l Ln_l τ_l) (hτj_ne : τ_j ≠ 0) (hτl_ne : τ_l ≠ 0)
    (hint_ij : ∀ t : ℝ, t ≠ m₁ →
      B.lorentzBoost Ln_i Ln_j (1 - t / m₁) ∘ₗ B.unipotentGauge τ_i t =
        B.unipotentGauge τ_j t ∘ₗ B.lorentzBoost Lp_i Lp_j (1 - t / m₁))
    (hint_il : ∀ t : ℝ, t ≠ m₂ →
      B.lorentzBoost Ln_i Ln_l (1 - t / m₂) ∘ₗ B.unipotentGauge τ_i t =
        B.unipotentGauge τ_l t ∘ₗ B.lorentzBoost Lp_i Lp_l (1 - t / m₂)) :
    let τ_k := omegaCubeTau B Lp_i Lp_j Lp_l Ln_j m₁ m₂
    InWedgeTwoLines Lp_k Ln_k τ_k ∧ τ_k ≠ 0 ∧
      (∀ t : ℝ, t ≠ m₂ →
        B.lorentzBoost Ln_j Ln_k (1 - t / m₂) ∘ₗ B.unipotentGauge τ_j t =
          B.unipotentGauge τ_k t ∘ₗ B.lorentzBoost Lp_j Lp_k (1 - t / m₂)) ∧
      (∀ t : ℝ, t ≠ m₁ →
        B.lorentzBoost Ln_l Ln_k (1 - t / m₁) ∘ₗ B.unipotentGauge τ_l t =
          B.unipotentGauge τ_k t ∘ₗ B.lorentzBoost Lp_l Lp_k (1 - t / m₁)) := by
  obtain ⟨hmem_k, hne_k_tau, hint_jk⟩ :=
    omegaCube_half hB hm₁ hm₂ hm₁₂ hnp_i hnp_j hnp_l hnp_k hnn_i hnn_j hnn_l
      hno_p_ij hno_p_il hno_p_jk hno_n_il hno_n_jk hne_j hor_i hor_j hor_l
      hperm_p hperm_n hτi_mem hτj_mem hτl_mem hτj_ne hint_ij hint_il
  obtain ⟨hmem_k', _, hint_lk'⟩ :=
    omegaCube_half hB hm₂ hm₁ hm₁₂.symm hnp_i hnp_l hnp_j hnp_k hnn_i hnn_l hnn_j
      hno_p_il hno_p_ij hno_p_lk hno_n_ij hno_n_lk hne_l hor_i hor_l hor_j
      hperm_p_symm hperm_n_symm hτi_mem hτl_mem hτj_mem hτl_ne hint_il hint_ij
  set τ_k := omegaCubeTau B Lp_i Lp_j Lp_l Ln_j m₁ m₂
  set τ_k' := omegaCubeTau B Lp_i Lp_l Lp_j Ln_l m₂ m₁
  set t₀ : ℝ := |m₁| + |m₂| + 1
  have ht₀_ne0 : t₀ ≠ 0 := ne_of_gt (by linarith [abs_nonneg m₁, abs_nonneg m₂])
  have ht₀_m₁ : t₀ ≠ m₁ := ne_of_gt (by linarith [le_abs_self m₁, abs_nonneg m₂])
  have ht₀_m₂ : t₀ ≠ m₂ := ne_of_gt (by linarith [abs_nonneg m₁, le_abs_self m₂])
  set lam₁ : ℝ := 1 - t₀ / m₁; set lam₂ : ℝ := 1 - t₀ / m₂
  have hlam₁ : lam₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ ht₀_m₁ ((div_eq_one_iff_eq hm₁).mp h.symm)
  have hlam₂ : lam₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ ht₀_m₂ ((div_eq_one_iff_eq hm₂).mp h.symm)
  have hcomp : B.unipotentGauge τ_k t₀ ∘ₗ
      (B.lorentzBoost Lp_j Lp_k lam₂ ∘ₗ B.lorentzBoost Lp_i Lp_j lam₁) =
    B.unipotentGauge τ_k' t₀ ∘ₗ
      (B.lorentzBoost Lp_j Lp_k lam₂ ∘ₗ B.lorentzBoost Lp_i Lp_j lam₁) := by
    rw [← LinearMap.comp_assoc, ← hint_jk t₀ ht₀_m₂, LinearMap.comp_assoc, ← hint_ij t₀ ht₀_m₁,
      ← LinearMap.comp_assoc, hflat_n t₀ ht₀_m₁ ht₀_m₂, LinearMap.comp_assoc, hint_il t₀ ht₀_m₂,
      ← LinearMap.comp_assoc, hint_lk' t₀ ht₀_m₁, LinearMap.comp_assoc, ← hflat_p t₀ ht₀_m₁ ht₀_m₂]
  have hinv_comp : (B.lorentzBoost Lp_j Lp_k lam₂ ∘ₗ B.lorentzBoost Lp_i Lp_j lam₁) ∘ₗ
      (B.lorentzBoost Lp_i Lp_j lam₁⁻¹ ∘ₗ B.lorentzBoost Lp_j Lp_k lam₂⁻¹) = LinearMap.id := by
    ext y; simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [← LinearMap.comp_apply (B.lorentzBoost Lp_i Lp_j lam₁),
      B.lorentzBoost_comp hB hnp_i hnp_j hno_p_ij hlam₁ (inv_ne_zero hlam₁),
      mul_inv_cancel₀ hlam₁, B.lorentzBoost_one, LinearMap.id_apply, ← LinearMap.comp_apply,
      B.lorentzBoost_comp hB hnp_j hnp_k hno_p_jk hlam₂ (inv_ne_zero hlam₂),
      mul_inv_cancel₀ hlam₂, B.lorentzBoost_one, LinearMap.id_apply]
  have hU_eq : B.unipotentGauge τ_k t₀ = B.unipotentGauge τ_k' t₀ := by
    have h := congrArg (· ∘ₗ
      (B.lorentzBoost Lp_i Lp_j lam₁⁻¹ ∘ₗ B.lorentzBoost Lp_j Lp_k lam₂⁻¹)) hcomp
    simpa only [LinearMap.comp_assoc, hinv_comp, LinearMap.comp_id] using h
  have hskew_eq : B.wedgeSkewEndo τ_k = B.wedgeSkewEndo τ_k' := by
    ext y; have hy := LinearMap.congr_fun hU_eq y
    simp only [B.unipotentGauge_apply, add_right_inj] at hy
    exact smul_right_injective V ht₀_ne0 hy
  have hτ_eq : τ_k = τ_k' :=
    wedgeSkewEndo_inj_on_inWedgeTwoLines hB hnd hne_k hmem_k hmem_k' hskew_eq
  exact ⟨hmem_k, hne_k_tau, hint_jk, by rwa [hτ_eq]⟩

end OmegaCubeAlgebra

section OmegaBianchiApplications

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- An `ℕ²`-indexed lattice of smooth `Ω`-surfaces `(plus.S m n, neg.S m n)` built from paired
`DarbouxBianchiLattice`s with shared spectral parameters and boundary Lie–Darboux chains along
row `n = 0` and column `m = 0`; interior bivectors and intertwining are derived by 3D Bianchi
cube permutability. -/
structure OmegaBianchiLattice (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] where
  /-- `+`-sheet Darboux–Bianchi lattice (flatness derived via `bianchiFourPoint_holonomy`). -/
  plus : DarbouxBianchiLattice (pseudoMetric_isSymm 3 1) I M
  /-- `-`-sheet Darboux–Bianchi lattice (flatness derived via `bianchiFourPoint_holonomy`). -/
  neg : DarbouxBianchiLattice (pseudoMetric_isSymm 3 1) I M
  /-- Shared horizontal spectral parameters `mHoriz`. -/
  mHoriz_eq : neg.mHoriz = plus.mHoriz
  /-- Shared vertical spectral parameters `mVert`. -/
  mVert_eq : neg.mVert = plus.mVert
  /-- Smooth `Ω`-surface structure at every lattice vertex `(m, n)`. -/
  omega : ∀ m n : ℕ, IsSmoothOmegaSurface (plus.S m n) (neg.S m n)
  /-- Boundary isotropic Darboux bivectors along row `n = 0`. -/
  τRow : ℕ → M → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1)
  /-- Boundary `0`-forms along row `n = 0`. -/
  τRowForm : ℕ → SmoothForm I M (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0
  /-- Boundary isotropic Darboux bivectors along column `m = 0`. -/
  τCol : ℕ → M → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1)
  /-- Boundary `0`-forms along column `m = 0`. -/
  τColForm : ℕ → SmoothForm I M (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0
  /-- Origin compatibility `τRow 0 = τCol 0`. -/
  τ_origin_eq : τRow 0 = τCol 0
  /-- Non-vanishing of boundary row bivectors. -/
  τRow_ne : ∀ (m : ℕ) (x : M), τRow m x ≠ 0
  /-- Non-vanishing of boundary column bivectors. -/
  τCol_ne : ∀ (n : ℕ) (x : M), τCol n x ≠ 0
  /-- Horizontal Lie–Darboux transformations along the boundary row `n = 0`. -/
  ld_row : ∀ m : ℕ,
    IsLieDarbouxTransformWith (plus.S m 0) (neg.S m 0)
      (plus.S (m + 1) 0) (neg.S (m + 1) 0) (plus.mHoriz m)
      (τRow m) (τRowForm m) (τRow (m + 1)) (τRowForm (m + 1))
  /-- Vertical Lie–Darboux transformations along the boundary column `m = 0`. -/
  ld_col : ∀ n : ℕ,
    IsLieDarbouxTransformWith (plus.S 0 n) (neg.S 0 n)
      (plus.S 0 (n + 1)) (neg.S 0 (n + 1)) (plus.mVert n)
      (τCol n) (τColForm n) (τCol (n + 1)) (τColForm (n + 1))

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Plus enveloping isothermic sphere congruences `f^+_{m, n}` of an `OmegaBianchiLattice`. -/
@[expose] def OmegaBianchiLattice.SPlus (L : OmegaBianchiLattice I M) (m n : ℕ) :
    SmoothIsothermicSurface (pseudoMetric 3 1) I M := L.plus.S m n

/-- Minus enveloping isothermic sphere congruences `f^-_{m, n}` of an `OmegaBianchiLattice`. -/
@[expose] def OmegaBianchiLattice.SNeg (L : OmegaBianchiLattice I M) (m n : ℕ) :
    SmoothIsothermicSurface (pseudoMetric 3 1) I M := L.neg.S m n

/-- Horizontal spectral parameters `m_{m, m+1}` of an `OmegaBianchiLattice`. -/
@[expose] def OmegaBianchiLattice.mHoriz (L : OmegaBianchiLattice I M) (m : ℕ) : ℝ :=
  L.plus.mHoriz m

/-- Vertical spectral parameters `m_{n, n+1}` of an `OmegaBianchiLattice`. -/
@[expose] def OmegaBianchiLattice.mVert (L : OmegaBianchiLattice I M) (n : ℕ) : ℝ :=
  L.plus.mVert n

/-- Underlying `DarbouxBianchiLattice` of the plus sphere congruences `L.SPlus`. -/
@[expose] def OmegaBianchiLattice.toDarbouxLatticePlus (L : OmegaBianchiLattice I M) :
    DarbouxBianchiLattice (pseudoMetric_isSymm 3 1) I M := L.plus

/-- Underlying `DarbouxBianchiLattice` of the minus sphere congruences `L.SNeg`. -/
@[expose] def OmegaBianchiLattice.toDarbouxLatticeNeg (L : OmegaBianchiLattice I M) :
    DarbouxBianchiLattice (pseudoMetric_isSymm 3 1) I M := L.neg

/-- Sampled plus discrete isothermic sphere congruence `F^+(m, n) := f^+_{m, n}(x)`. -/
@[expose] def OmegaBianchiLattice.samplePlus (L : OmegaBianchiLattice I M) (x : M) :
    DiscreteIsothermicSurface (pseudoMetric 3 1) natQuadGrid := L.plus.sampleSurface x

/-- Sampled minus discrete isothermic sphere congruence `F^-(m, n) := f^-_{m, n}(x)`. -/
@[expose] def OmegaBianchiLattice.sampleNeg (L : OmegaBianchiLattice I M) (x : M) :
    DiscreteIsothermicSurface (pseudoMetric 3 1) natQuadGrid := L.neg.sampleSurface x

/-- Symmetry of `OmegaBianchiLattice` swapping plus and minus congruences while negating `τ`. -/
def OmegaBianchiLattice.symm (L : OmegaBianchiLattice I M) : OmegaBianchiLattice I M where
  plus := L.neg; neg := L.plus
  mHoriz_eq := L.mHoriz_eq.symm; mVert_eq := L.mVert_eq.symm
  omega m n := (L.omega m n).symm
  τRow m x := -L.τRow m x; τRowForm m := -L.τRowForm m
  τCol n x := -L.τCol n x; τColForm n := -L.τColForm n
  τ_origin_eq := by funext x; rw [L.τ_origin_eq]
  τRow_ne m x := neg_ne_zero.mpr (L.τRow_ne m x)
  τCol_ne n x := neg_ne_zero.mpr (L.τCol_ne n x)
  ld_row m := by rw [L.mHoriz_eq]; exact (L.ld_row m).symm
  ld_col n := by rw [L.mVert_eq]; exact (L.ld_col n).symm

private structure OmegaRowData (L : OmegaBianchiLattice I M) (x : M) (n : ℕ) where
  τ : ℕ → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1)
  τ_zero : τ 0 = L.τCol n x
  τ_mem : ∀ m : ℕ, InWedgeTwoLines ((L.plus.S m n).f x) ((L.neg.S m n).f x) (τ m)
  τ_ne : ∀ m : ℕ, τ m ≠ 0
  intertwine_horiz : ∀ (m : ℕ) (t : ℝ), t ≠ L.plus.mHoriz m →
    (pseudoMetric 3 1).lorentzBoost ((L.neg.S m n).f x) ((L.neg.S (m + 1) n).f x)
        (1 - t / L.plus.mHoriz m) ∘ₗ (pseudoMetric 3 1).unipotentGauge (τ m) t =
      (pseudoMetric 3 1).unipotentGauge (τ (m + 1)) t ∘ₗ
        (pseudoMetric 3 1).lorentzBoost ((L.plus.S m n).f x) ((L.plus.S (m + 1) n).f x)
          (1 - t / L.plus.mHoriz m)

private structure OmegaCellData (L : OmegaBianchiLattice I M) (x : M) {n : ℕ}
    (prev : OmegaRowData L x n) (m : ℕ) where
  τ : ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1)
  τ_mem : InWedgeTwoLines ((L.plus.S m (n + 1)).f x) ((L.neg.S m (n + 1)).f x) τ
  τ_ne : τ ≠ 0
  intertwine_vert : ∀ t : ℝ, t ≠ L.plus.mVert n →
    (pseudoMetric 3 1).lorentzBoost ((L.neg.S m n).f x) ((L.neg.S m (n + 1)).f x)
        (1 - t / L.plus.mVert n) ∘ₗ (pseudoMetric 3 1).unipotentGauge (prev.τ m) t =
      (pseudoMetric 3 1).unipotentGauge τ t ∘ₗ
        (pseudoMetric 3 1).lorentzBoost ((L.plus.S m n).f x) ((L.plus.S m (n + 1)).f x)
          (1 - t / L.plus.mVert n)

private theorem omegaLattice_cube_step (L : OmegaBianchiLattice I M) (x : M) {n : ℕ}
    (prev : OmegaRowData L x n) (m : ℕ) (left : OmegaCellData L x prev m) :
    let τ_k := omegaCubeTau (pseudoMetric 3 1) ((L.plus.S m n).f x) ((L.plus.S (m + 1) n).f x)
      ((L.plus.S m (n + 1)).f x) ((L.neg.S (m + 1) n).f x) (L.plus.mHoriz m) (L.plus.mVert n)
    InWedgeTwoLines ((L.plus.S (m + 1) (n + 1)).f x) ((L.neg.S (m + 1) (n + 1)).f x) τ_k ∧
      τ_k ≠ 0 ∧
      (∀ t : ℝ, t ≠ L.plus.mVert n →
        (pseudoMetric 3 1).lorentzBoost ((L.neg.S (m + 1) n).f x)
            ((L.neg.S (m + 1) (n + 1)).f x) (1 - t / L.plus.mVert n) ∘ₗ
          (pseudoMetric 3 1).unipotentGauge (prev.τ (m + 1)) t =
        (pseudoMetric 3 1).unipotentGauge τ_k t ∘ₗ
          (pseudoMetric 3 1).lorentzBoost ((L.plus.S (m + 1) n).f x)
            ((L.plus.S (m + 1) (n + 1)).f x) (1 - t / L.plus.mVert n)) ∧
      (∀ t : ℝ, t ≠ L.plus.mHoriz m →
        (pseudoMetric 3 1).lorentzBoost ((L.neg.S m (n + 1)).f x)
            ((L.neg.S (m + 1) (n + 1)).f x) (1 - t / L.plus.mHoriz m) ∘ₗ
          (pseudoMetric 3 1).unipotentGauge left.τ t =
        (pseudoMetric 3 1).unipotentGauge τ_k t ∘ₗ
          (pseudoMetric 3 1).lorentzBoost ((L.plus.S m (n + 1)).f x)
            ((L.plus.S (m + 1) (n + 1)).f x) (1 - t / L.plus.mHoriz m)) := by
  have hmH : L.neg.mHoriz m = L.plus.mHoriz m := congrFun L.mHoriz_eq m
  have hmV : L.neg.mVert n = L.plus.mVert n := congrFun L.mVert_eq n
  exact omegaCube_spec (pseudoMetric_isSymm 3 1) (pseudoMetric_nondegenerate 3 1)
    (L.plus.darboux_horiz m n).μ_ne_zero (L.plus.darboux_vert m n).μ_ne_zero (L.plus.m_ne m n)
    ((L.plus.S m n).null_line x) ((L.plus.S (m + 1) n).null_line x)
    ((L.plus.S m (n + 1)).null_line x) ((L.plus.S (m + 1) (n + 1)).null_line x)
    ((L.neg.S m n).null_line x) ((L.neg.S (m + 1) n).null_line x)
    ((L.neg.S m (n + 1)).null_line x)
    ((L.plus.darboux_horiz m n).not_ortho x) ((L.plus.darboux_vert m n).not_ortho x)
    ((L.plus.darboux_vert (m + 1) n).not_ortho x) ((L.plus.darboux_horiz m (n + 1)).not_ortho x)
    ((L.neg.darboux_horiz m n).not_ortho x) ((L.neg.darboux_vert m n).not_ortho x)
    ((L.neg.darboux_vert (m + 1) n).not_ortho x) ((L.neg.darboux_horiz m (n + 1)).not_ortho x)
    ((L.omega (m + 1) n).iso.ne_congruence x) ((L.omega m (n + 1)).iso.ne_congruence x)
    ((L.omega (m + 1) (n + 1)).iso.ne_congruence x)
    ((L.omega m n).iso.ortho_congruence x) ((L.omega (m + 1) n).iso.ortho_congruence x)
    ((L.omega m (n + 1)).iso.ortho_congruence x)
    (L.plus.perm_k m n x) (L.plus.perm_k_symm m n x)
    (by rw [← hmH, ← hmV]; exact L.neg.perm_k m n x)
    (by rw [← hmH, ← hmV]; exact L.neg.perm_k_symm m n x)
    (L.plus.bianchi_flat m n x)
    (fun t ht₁ ht₂ ↦ by
      rw [← hmH] at ht₁ ⊢; rw [← hmV] at ht₂ ⊢; exact L.neg.bianchi_flat m n x t ht₁ ht₂)
    (prev.τ_mem m) (prev.τ_mem (m + 1)) left.τ_mem (prev.τ_ne (m + 1)) left.τ_ne
    (prev.intertwine_horiz m) left.intertwine_vert

private def buildOmegaCell (L : OmegaBianchiLattice I M) (x : M) {n : ℕ}
    (prev : OmegaRowData L x n) : ∀ m : ℕ, OmegaCellData L x prev m
  | 0 =>
    { τ := L.τCol (n + 1) x, τ_mem := (L.ld_col n).isoHat.tau_mem x, τ_ne := L.τCol_ne (n + 1) x
      intertwine_vert := fun t ht ↦ by rw [prev.τ_zero]; exact (L.ld_col n).intertwine x t ht }
  | m + 1 =>
    let left := buildOmegaCell L x prev m
    let hspec := omegaLattice_cube_step L x prev m left
    { τ := omegaCubeTau (pseudoMetric 3 1) ((L.plus.S m n).f x) ((L.plus.S (m + 1) n).f x)
        ((L.plus.S m (n + 1)).f x) ((L.neg.S (m + 1) n).f x) (L.plus.mHoriz m) (L.plus.mVert n)
      τ_mem := hspec.1, τ_ne := hspec.2.1, intertwine_vert := hspec.2.2.1 }

private def buildOmegaRow (L : OmegaBianchiLattice I M) (x : M) :
    ∀ n : ℕ, OmegaRowData L x n
  | 0 =>
    { τ := fun m ↦ L.τRow m x, τ_zero := congrFun L.τ_origin_eq x
      τ_mem := fun m ↦ (L.ld_row m).iso.tau_mem x, τ_ne := fun m ↦ L.τRow_ne m x
      intertwine_horiz := fun m t ht ↦ (L.ld_row m).intertwine x t ht }
  | n + 1 =>
    let prev := buildOmegaRow L x n
    let cell := buildOmegaCell L x prev
    { τ := fun m ↦ (cell m).τ, τ_zero := rfl
      τ_mem := fun m ↦ (cell m).τ_mem, τ_ne := fun m ↦ (cell m).τ_ne
      intertwine_horiz := fun m t ht ↦
        (omegaLattice_cube_step L x prev m (cell m)).2.2.2 t ht }

/-- Inductively constructed interior isotropic Darboux bivectors `τ_{m, n}(x)` on all vertices
`(m, n) ∈ ℕ × ℕ` of an `OmegaBianchiLattice`, derived from boundary chains `(τRow, τCol)` via
3D Bianchi cube permutability. -/
def OmegaBianchiLattice.tau (L : OmegaBianchiLattice I M) (m n : ℕ) (x : M) :
    ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1) := (buildOmegaRow L x n).τ m

theorem OmegaBianchiLattice.tau_mem (L : OmegaBianchiLattice I M) (m n : ℕ) (x : M) :
    InWedgeTwoLines ((L.SPlus m n).f x) ((L.SNeg m n).f x) (L.tau m n x) :=
  (buildOmegaRow L x n).τ_mem m

theorem OmegaBianchiLattice.tau_ne (L : OmegaBianchiLattice I M) (m n : ℕ) (x : M) :
    L.tau m n x ≠ 0 := (buildOmegaRow L x n).τ_ne m

theorem OmegaBianchiLattice.tau_intertwine_horiz (L : OmegaBianchiLattice I M) (m n : ℕ)
    (x : M) (t : ℝ) (ht : t ≠ L.mHoriz m) :
    (pseudoMetric 3 1).lorentzBoost ((L.SNeg m n).f x) ((L.SNeg (m + 1) n).f x)
        (1 - t / L.mHoriz m) ∘ₗ (pseudoMetric 3 1).unipotentGauge (L.tau m n x) t =
      (pseudoMetric 3 1).unipotentGauge (L.tau (m + 1) n x) t ∘ₗ
        (pseudoMetric 3 1).lorentzBoost ((L.SPlus m n).f x) ((L.SPlus (m + 1) n).f x)
          (1 - t / L.mHoriz m) :=
  (buildOmegaRow L x n).intertwine_horiz m t ht

theorem OmegaBianchiLattice.tau_intertwine_vert (L : OmegaBianchiLattice I M) (m n : ℕ)
    (x : M) (t : ℝ) (ht : t ≠ L.mVert n) :
    (pseudoMetric 3 1).lorentzBoost ((L.SNeg m n).f x) ((L.SNeg m (n + 1)).f x)
        (1 - t / L.mVert n) ∘ₗ (pseudoMetric 3 1).unipotentGauge (L.tau m n x) t =
      (pseudoMetric 3 1).unipotentGauge (L.tau m (n + 1) x) t ∘ₗ
        (pseudoMetric 3 1).lorentzBoost ((L.SPlus m n).f x) ((L.SPlus m (n + 1)).f x)
          (1 - t / L.mVert n) :=
  (buildOmegaCell L x (buildOmegaRow L x n) m).intertwine_vert t ht

/-- **Theorem 3.2**: Discrete `Ω`-surfaces are obtained as Bianchi quadrilaterals / lattices
of Lie–Darboux transformations. -/
theorem discreteOmega_from_lieDarboux_lattice
    (L : OmegaBianchiLattice I M) (x : M) :
    IsDiscreteOmegaSurface (L.samplePlus x) (L.sampleNeg x) := by
  have hlab : (L.samplePlus x).edgeLabel = (L.sampleNeg x).edgeLabel := by
    funext q r
    simp only [OmegaBianchiLattice.samplePlus, OmegaBianchiLattice.sampleNeg,
      DarbouxBianchiLattice.sampleSurface_edgeLabel, L.mHoriz_eq, L.mVert_eq]
  refine ⟨hlab,
    fun v _ ↦ (L.omega v.1.toNat v.2.toNat).iso.ne_congruence x,
    fun v _ ↦ (L.omega v.1.toNat v.2.toNat).iso.ortho_congruence x,
    fun v ↦ L.tau v.1.toNat v.2.toNat x,
    fun v _ ↦ L.tau_mem v.1.toNat v.2.toNat x,
    fun m n hq t ht ↦ ?_, fun m n hq t ht ↦ ?_⟩
  · rcases (mem_natQuadGrid (m, n)).mp ((isElemQuad_def natQuadGrid m n).mp hq).1 with ⟨hm, hn⟩
    have hm1 : (m + 1).toNat = m.toNat + 1 := by omega
    have hn1 : (n + 1).toNat = n.toNat + 1 := by omega
    have hlab_h (k : ℤ) : (L.samplePlus x).edgeLabel (m, k) (m + 1, k) = L.mHoriz m.toNat := by
      simp [OmegaBianchiLattice.samplePlus, OmegaBianchiLattice.mHoriz,
        DarbouxBianchiLattice.sampleSurface_edgeLabel]
    rw [hlab_h n] at ht
    simp only [discreteConn_def]
    rw [← hlab, hlab_h n, hlab_h (n + 1)]
    simp only [OmegaBianchiLattice.samplePlus, OmegaBianchiLattice.sampleNeg,
      DarbouxBianchiLattice.sampleSurface_F, hm1, hn1]
    exact ⟨L.tau_intertwine_horiz m.toNat n.toNat x t ht,
      L.tau_intertwine_horiz m.toNat (n.toNat + 1) x t ht⟩
  · rcases (mem_natQuadGrid (m, n)).mp ((isElemQuad_def natQuadGrid m n).mp hq).1 with ⟨hm, hn⟩
    have hm1 : (m + 1).toNat = m.toNat + 1 := by omega
    have hn1 : (n + 1).toNat = n.toNat + 1 := by omega
    have hlab_v (k : ℤ) : (L.samplePlus x).edgeLabel (k, n) (k, n + 1) = L.mVert n.toNat := by
      simp [OmegaBianchiLattice.samplePlus, OmegaBianchiLattice.mVert,
        DarbouxBianchiLattice.sampleSurface_edgeLabel]
    rw [hlab_v m] at ht
    simp only [discreteConn_def]
    rw [← hlab, hlab_v m, hlab_v (m + 1)]
    simp only [OmegaBianchiLattice.samplePlus, OmegaBianchiLattice.sampleNeg,
      DarbouxBianchiLattice.sampleSurface_F, hm1, hn1]
    exact ⟨L.tau_intertwine_vert m.toNat n.toNat x t ht,
      L.tau_intertwine_vert (m.toNat + 1) n.toNat x t ht⟩

/-- **Corollary 3.3**: Discrete `Ω`-surfaces enveloped by discrete special isothermic sphere
congruences of type `d` are obtained as Bianchi quadrilaterals / lattices of Bäcklund-type
Lie–Darboux transformations. -/
theorem discreteSpecialOmega_from_backlundLieDarboux_lattice
    (L : OmegaBianchiLattice I M) {d : ℕ}
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus d) (x : M) :
    IsDiscreteOmegaSurface (L.samplePlus x) (L.sampleNeg x) ∧
      IsDiscreteSpecialIsothermic (pseudoMetric 3 1) natQuadGrid (L.samplePlus x) d :=
  ⟨discreteOmega_from_lieDarboux_lattice L x, bdPlus.discreteSpecialIsothermic x⟩

end OmegaBianchiApplications

end Papers.arxiv_2603_21870
