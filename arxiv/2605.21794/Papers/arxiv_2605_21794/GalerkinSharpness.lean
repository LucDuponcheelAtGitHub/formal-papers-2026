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

public import Papers.arxiv_2605_21794.DipoleConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Single-Source/Multi-Particle $L^2$ Convergence and Best-Approximation Sharpness

This module establishes the combined single-source and multi-particle $L^2$ convergence theorems
and the arbitrary-degree best-approximation sharpness lower bound from Section 6 of
`arXiv:2605.21794v1` (`numerical-analysis.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_21794.singleSource_cg_l2_error_le`,
  `Papers.arxiv_2605_21794.singleSource_cg_Lp2_error_le`,
  `Papers.arxiv_2605_21794.multiParticle_cg_l2_error_le`: $O(h^{1/2})$ single-source
  (both in `l2NormOnZeroL` and Mathlib's `MeasureTheory.Lp ℝ 2` norm) and multi-particle $L^2$
  convergence bounds for every polynomial degree $k \ge 1$.
- `Papers.arxiv_2605_21794.dipole_best_approx_lower_bound`,
  `Papers.arxiv_2605_21794.singleSource_cg_l2_sharp_lower_bound`,
  `Papers.arxiv_2605_21794.singleSource_cg_no_higher_rate`: best-approximation sharpness lower
  bound across all $v_h \in V_h^{(k)}$ for every degree $k \ge 1$ on $\rho$-quasi-uniform
  meshes and proof that no exponent $\alpha > 1/2$ holds uniformly as $h \to 0$.
- `Papers.arxiv_2605_21794.exists_nondegenerate_cgConvergence_benchmark`: non-degenerate uniform
  mesh benchmark with strictly positive $L^2$ error checking joint hypothesis consistency.

## Source correspondence

- `numerical-analysis.tex`, Section 6:
  `\label{thm:strongL2}`, `\label{rem:multi-particle}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_21794

open Filter MeasureTheory Set
open scoped ENNReal NNReal Polynomial Topology

/-- **Single-source $L^2$ convergence theorem**:
for any polynomial degree $k \ge 1$ and $L > 0$, there exists $C > 0$ depending only on $k$ and $L$
(independent of mesh size $h$, node count $N$, particle position $Q$, and source weights
$\psi^{\ast}, p^{\ast}$) such that for every periodic mesh $M$ on $[0, L]$ and every non-nodal
$Q \in [0, L)$,
$$\|\varphi - \varphi_h\|_{L^2(0, L)} \le C\, h^{1/2}\, (|\psi^{\ast}| + |p^{\ast}|).$$ -/
theorem singleSource_cg_l2_error_le (k : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ C > 0, ∀ {N : ℕ} (M : PeriodicMesh L N), 1 ≤ k →
      ∀ {Q : ℝ} (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (ψStar pStar : ℝ),
      l2NormOnZeroL L (fun q ↦
        exactSingleSourcePotential L Q ψStar pStar q -
          cgSingleSourceApprox M k Q hQ hnode ψStar pStar q) ≤
        C * M.meshSize ^ (1 / 2 : ℝ) * (|ψStar| + |pStar|) := by
  obtain ⟨C_D, hCD_pos, hCD⟩ := dipole_l2_error_le k
  refine ⟨max (Real.sqrt 2 * L) C_D, by positivity,
    fun {N} M hk {Q} hQ hnode ψStar pStar ↦ ?_⟩
  let φM := monopolePotential L Q ψStar
  let φD := dipolePotential L Q pStar
  let uhM := cgMonopoleApprox M k Q ψStar
  let uhD := cgDipoleApprox M k Q hQ hnode pStar
  have hφM_cont : Continuous φM := continuous_monopolePotential hL Q ψStar
  have huhM_cont : Continuous uhM :=
    (mem_periodicLagrangeSpace_iff.mp
      (mem_periodicCGSpace_iff.mp (cgMonopoleApprox_mem M k Q ψStar)).1).1
  have huhD_cont : Continuous uhD :=
    (mem_periodicLagrangeSpace_iff.mp
      (mem_periodicCGSpace_iff.mp (cgDipoleApprox_mem M k Q hQ hnode pStar)).1).1
  have hM_m2 : MemLp (fun q ↦ φM q - uhM q) 2 (volume.restrict (Ioc 0 L)) := by
    have h1 : MemLp φM 2 (volume.restrict (Ioc 0 L)) := memLp_two_monopolePotential hL Q ψStar
    have h2 : MemLp uhM 2 (volume.restrict (Ioc 0 L)) :=
      memLp_of_mem_periodicLagrangeSpace M k
        (mem_periodicCGSpace_iff.mp (cgMonopoleApprox_mem M k Q ψStar)).1 2
    exact h1.sub h2
  have hD_m2 : MemLp (fun q ↦ φD q - uhD q) 2 (volume.restrict (Ioc 0 L)) := by
    have h1 : MemLp φD 2 (volume.restrict (Ioc 0 L)) := memLp_two_dipolePotential hL Q pStar
    have h2 : MemLp uhD 2 (volume.restrict (Ioc 0 L)) :=
      memLp_of_mem_periodicLagrangeSpace M k
        (mem_periodicCGSpace_iff.mp (cgDipoleApprox_mem M k Q hQ hnode pStar)).1 2
    exact h1.sub h2
  have hM_sq : IntervalIntegrable (fun q ↦ (φM q - uhM q) ^ 2) volume 0 L :=
    ((hφM_cont.sub huhM_cont).pow 2).intervalIntegrable 0 L
  have hD_sq : IntervalIntegrable (fun q ↦ (φD q - uhD q) ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hD_m2.integrable_sq
  have hMD : IntervalIntegrable (fun q ↦ (φM q - uhM q) * (φD q - uhD q)) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hM_m2.integrable_mul hD_m2
  have hsplit : (fun q ↦ exactSingleSourcePotential L Q ψStar pStar q -
        cgSingleSourceApprox M k Q hQ hnode ψStar pStar q) =
      fun q ↦ (φM q - uhM q) + (φD q - uhD q) := by
    ext q
    rw [exactSingleSourcePotential_def, cgSingleSourceApprox_eq_add]
    simp only [Pi.add_apply]
    ring
  rw [hsplit]
  have htri := l2NormOnZeroL_add_le hL hM_sq hD_sq hMD
  change l2NormOnZeroL L (fun q ↦ (φM q - uhM q) + (φD q - uhD q)) ≤
      l2NormOnZeroL L (fun q ↦ φM q - uhM q) + l2NormOnZeroL L (fun q ↦ φD q - uhD q) at htri
  have hmon := monopole_l2_error_le M hk hQ ψStar
  have hdip := hCD M hk hQ hnode pStar
  have hrpow_M : M.meshSize ^ (3 / 2 : ℝ) ≤ L * M.meshSize ^ (1 / 2 : ℝ) := by
    have hadd : M.meshSize ^ (3 / 2 : ℝ) = M.meshSize * M.meshSize ^ (1 / 2 : ℝ) := by
      calc M.meshSize ^ (3 / 2 : ℝ)
          = M.meshSize ^ ((1 : ℝ) + 1 / 2) := by norm_num
        _ = M.meshSize ^ (1 : ℝ) * M.meshSize ^ (1 / 2 : ℝ) := Real.rpow_add M.meshSize_pos _ _
        _ = M.meshSize * M.meshSize ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
    rw [hadd]
    exact mul_le_mul_of_nonneg_right M.meshSize_le_L (Real.rpow_nonneg M.meshSize_pos.le _)
  have hmon_bd : l2NormOnZeroL L (fun q ↦ φM q - uhM q) ≤
      max (Real.sqrt 2 * L) C_D * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| := by
    calc l2NormOnZeroL L (fun q ↦ φM q - uhM q)
        ≤ Real.sqrt 2 * M.meshSize ^ (3 / 2 : ℝ) * |ψStar| := hmon
      _ ≤ Real.sqrt 2 * (L * M.meshSize ^ (1 / 2 : ℝ)) * |ψStar| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_M (Real.sqrt_nonneg _)) (abs_nonneg _)
      _ = (Real.sqrt 2 * L) * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| := by ring
      _ ≤ max (Real.sqrt 2 * L) C_D * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg M.meshSize_pos.le _))
            (abs_nonneg _)
  have hdip_bd : l2NormOnZeroL L (fun q ↦ φD q - uhD q) ≤
      max (Real.sqrt 2 * L) C_D * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
    calc l2NormOnZeroL L (fun q ↦ φD q - uhD q)
        ≤ C_D * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := hdip
      _ ≤ max (Real.sqrt 2 * L) C_D * M.meshSize ^ (1 / 2 : ℝ) * |pStar| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg M.meshSize_pos.le _))
            (abs_nonneg _)
  calc l2NormOnZeroL L (fun q ↦ (φM q - uhM q) + (φD q - uhD q))
      ≤ l2NormOnZeroL L (fun q ↦ φM q - uhM q) + l2NormOnZeroL L (fun q ↦ φD q - uhD q) := htri
    _ ≤ max (Real.sqrt 2 * L) C_D * M.meshSize ^ (1 / 2 : ℝ) * |ψStar| +
        max (Real.sqrt 2 * L) C_D * M.meshSize ^ (1 / 2 : ℝ) * |pStar| :=
          add_le_add hmon_bd hdip_bd
    _ = max (Real.sqrt 2 * L) C_D * M.meshSize ^ (1 / 2 : ℝ) * (|ψStar| + |pStar|) := by ring

/-- **Single-source $L^2$ convergence theorem in Mathlib's `MeasureTheory.Lp` space**:
for any degree $k \ge 1$ and $L > 0$, there exists $C > 0$ such that for every periodic mesh $M$
on $[0, L]$ and non-nodal $Q \in [0, L)$, the `Lp ℝ 2` distance between
`exactSingleSourcePotential` and `cgSingleSourceApprox` on `(0, L]` is bounded by
$C\, h^{1/2}\, (|\psi^{\ast}| + |p^{\ast}|)$. -/
theorem singleSource_cg_Lp2_error_le (k : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ C > 0, ∀ {N : ℕ} (M : PeriodicMesh L N), 1 ≤ k →
      ∀ {Q : ℝ} (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q) (ψStar pStar : ℝ),
      ‖(memLp_two_exactSingleSourcePotential hL Q ψStar pStar).toLp
          (exactSingleSourcePotential L Q ψStar pStar) -
        (memLp_of_mem_periodicLagrangeSpace M k
          (mem_periodicCGSpace_iff.mp
            (cgSingleSourceApprox_mem M k Q hQ hnode ψStar pStar)).1 2).toLp
          (cgSingleSourceApprox M k Q hQ hnode ψStar pStar)‖ ≤
        C * M.meshSize ^ (1 / 2 : ℝ) * (|ψStar| + |pStar|) := by
  obtain ⟨C, hC_pos, hC⟩ := singleSource_cg_l2_error_le k L hL
  refine ⟨C, hC_pos, fun {N} M hk {Q} hQ hnode ψStar pStar ↦ ?_⟩
  let f := exactSingleSourcePotential L Q ψStar pStar
  let fh := cgSingleSourceApprox M k Q hQ hnode ψStar pStar
  have hf : MemLp f 2 (volume.restrict (Ioc 0 L)) :=
    memLp_two_exactSingleSourcePotential hL Q ψStar pStar
  have hfh : MemLp fh 2 (volume.restrict (Ioc 0 L)) :=
    memLp_of_mem_periodicLagrangeSpace M k
      (mem_periodicCGSpace_iff.mp (cgSingleSourceApprox_mem M k Q hQ hnode ψStar pStar)).1 2
  let d : Lp ℝ 2 (volume.restrict (Ioc 0 L)) := (hf.sub hfh).toLp (f - fh)
  have hd_eq : hf.toLp f - hfh.toLp fh = d := (MemLp.toLp_sub hf hfh).symm
  have hnorm_eq : ‖d‖ = l2NormOnZeroL L (f - fh) := by
    have hsq : ‖d‖ ^ 2 = (l2NormOnZeroL L (f - fh)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq d, L2.inner_def, l2NormOnZeroL_sq hL,
        intervalIntegral.integral_of_le hL.le]
      refine integral_congr_ae ?_
      filter_upwards [(hf.sub hfh).coeFn_toLp] with q hq
      simp only [d, hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
    have hnn1 : 0 ≤ ‖d‖ := norm_nonneg _
    have hnn2 : 0 ≤ l2NormOnZeroL L (f - fh) := l2NormOnZeroL_nonneg L _
    nlinarith [hsq]
  rw [hd_eq, hnorm_eq]
  exact hC M hk hQ hnode ψStar pStar

/-- **Multi-particle $L^2$ convergence estimate**:
for any degree $k \ge 1$ and $L > 0$, there exists $C > 0$ depending only on $k$ and $L$ such that
for any $N_p$ non-nodal particles $Q_a \in [0, L)$,
$$\|\varphi - \varphi_h\|_{L^2(0, L)} \le
  C\, h^{1/2} \sum_{a=1}^{N_p} \bigl(|\psi_a^{\ast}| + |p_a^{\ast}|\bigr).$$ -/
theorem multiParticle_cg_l2_error_le (k : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ C > 0, ∀ {N : ℕ} (M : PeriodicMesh L N), 1 ≤ k → ∀ {N_p : ℕ}
      (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
      (ψStar pStar : Fin N_p → ℝ),
      l2NormOnZeroL L (fun q ↦
        exactMultiParticlePotential L N_p Q ψStar pStar q -
          cgMultiParticleApprox M k Q hQ hnode ψStar pStar q) ≤
        C * M.meshSize ^ (1 / 2 : ℝ) * ∑ a : Fin N_p, (|ψStar a| + |pStar a|) := by
  obtain ⟨C, hC_pos, hC⟩ := singleSource_cg_l2_error_le k L hL
  refine ⟨C, hC_pos, fun {N} M hk {N_p} Q hQ hnode ψStar pStar ↦ ?_⟩
  let err : Fin N_p → ℝ → ℝ := fun a q ↦
    exactSingleSourcePotential L (Q a) (ψStar a) (pStar a) q -
      cgSingleSourceApprox M k (Q a) (hQ a) (hnode a) (ψStar a) (pStar a) q
  have hmem_err : ∀ a : Fin N_p, MemLp (err a) 2 (volume.restrict (Ioc 0 L)) := fun a ↦ by
    have h1 := memLp_two_exactSingleSourcePotential hL (Q a) (ψStar a) (pStar a)
    have h2 := memLp_of_mem_periodicLagrangeSpace M k
      (mem_periodicCGSpace_iff.mp
        (cgSingleSourceApprox_mem M k (Q a) (hQ a) (hnode a) (ψStar a) (pStar a))).1 2
    exact h1.sub h2
  have hsq : ∀ a : Fin N_p, IntervalIntegrable (fun q ↦ (err a q) ^ 2) volume 0 L := fun a ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact (hmem_err a).integrable_sq
  have hprod : ∀ a b : Fin N_p, IntervalIntegrable (fun q ↦ err a q * err b q) volume 0 L :=
    fun a b ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
      exact (hmem_err a).integrable_mul (hmem_err b)
  have heq : (fun q ↦ exactMultiParticlePotential L N_p Q ψStar pStar q -
        cgMultiParticleApprox M k Q hQ hnode ψStar pStar q) =
      ∑ a : Fin N_p, err a := by
    ext q
    rw [exactMultiParticlePotential_def, cgMultiParticleApprox_eq_sum, Finset.sum_apply,
      ← Finset.sum_sub_distrib]
  rw [heq]
  have hsum_le := l2NormOnZeroL_sum_le hL err hsq hprod
  calc l2NormOnZeroL L (∑ a : Fin N_p, err a)
      ≤ ∑ a : Fin N_p, l2NormOnZeroL L (err a) := hsum_le
    _ ≤ ∑ a : Fin N_p, C * M.meshSize ^ (1 / 2 : ℝ) * (|ψStar a| + |pStar a|) :=
        Finset.sum_le_sum fun a _ ↦ hC M hk (hQ a) (hnode a) (ψStar a) (pStar a)
    _ = C * M.meshSize ^ (1 / 2 : ℝ) * ∑ a : Fin N_p, (|ψStar a| + |pStar a|) := by
        rw [← Finset.mul_sum]

/-! ### Sharpness lower bound for arbitrary $v_h \in V_h^{(k)}$ ($k \ge 1$) -/

/-- **Best-approximation sharpness lower bound for the dipole potential**:
for every polynomial degree $k$ and quasi-uniformity parameter $\rho > 0$, there exists a constant
$c > 0$ (depending only on $k$ and $\rho$) such that for every $\rho$-quasi-uniform periodic mesh
$M$, every non-nodal $Q \in [0, L)$, every $p^{\ast} \in \mathbb{R}$, and every
$v_h \in V_h^{(k)}$,
$$\|\varphi_D - v_h\|_{L^2(0, L)} \ge c\, h^{1/2}\, |p^{\ast}|.$$ -/
theorem dipole_best_approx_lower_bound (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c > 0, ∀ {L : ℝ} {N : ℕ} (M : PeriodicMesh L N),
      M.IsQuasiUniform ρ → ∀ {Q : ℝ}, Q ∈ Ico 0 L → ¬ M.IsMeshNode Q →
      ∀ (pStar : ℝ) {v_h : ℝ → ℝ}, v_h ∈ periodicCGSpace M k →
      c * M.meshSize ^ (1 / 2 : ℝ) * |pStar| ≤
        l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q) := by
  obtain ⟨B, hB_pos, hB⟩ := exists_poly_sup_le_half_l2_on_Icc (max k 1)
  refine ⟨Real.sqrt ρ / (2 * B), by positivity,
    fun {L} {N} M hqu {Q} hQ hnode pStar {v_h} hv_h ↦ ?_⟩
  by_cases hp0 : pStar = 0
  · simp [hp0, l2NormOnZeroL_nonneg]
  let iQ := M.elemOf hQ hnode
  have hQ_oo : Q ∈ M.elemIoo iQ := M.mem_elemIoo_elemOf hQ hnode
  rw [M.elemIoo_def] at hQ_oo
  let qL := M.nodes iQ.castSucc
  let qR := M.nodes iQ.succ
  have hqLR : qL < qR := M.nodes_castSucc_lt_succ iQ
  have hlag : v_h ∈ periodicLagrangeSpace M k := (mem_periodicCGSpace_iff.mp hv_h).1
  let p := elemPoly M k v_h hlag iQ
  have hp_deg : p ∈ Polynomial.degreeLE ℝ (max k 1) :=
    Polynomial.degreeLE_mono (Nat.cast_le.mpr (le_max_left k 1))
      (elemPoly_mem_degreeLE M k v_h hlag iQ)
  have hvh_m2 : MemLp (fun q ↦ dipolePotential L Q pStar q - v_h q) 2
      (volume.restrict (Ioc 0 L)) :=
    (memLp_two_dipolePotential M.pos_L Q pStar).sub
      (memLp_of_mem_periodicLagrangeSpace M k hlag 2)
  have hsq_global : IntervalIntegrable
      (fun q ↦ (dipolePotential L Q pStar q - v_h q) ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.pos_L.le]
    exact hvh_m2.integrable_sq
  have hsub_int_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ L →
      (∫ q in a..b, (dipolePotential L Q pStar q - v_h q) ^ 2) ≤
        ∫ q in (0 : ℝ)..L, (dipolePotential L Q pStar q - v_h q) ^ 2 := fun ha hab hb ↦
    intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_global
  have hqu_elem : ∀ j : Fin N, ρ * M.meshSize ≤ M.elemLen j := hqu.2
  have hlower_from_poly : ∀ (j : Fin N) (a b : ℝ) (hab : a ≤ b)
      (ha : M.nodes j.castSucc ≤ a) (hb : b ≤ M.nodes j.succ)
      (P : Polynomial ℝ) (_hP_deg : P ∈ Polynomial.degreeLE ℝ (max k 1))
      (hP_half : ∀ q ∈ Ioo a b, (dipolePotential L Q pStar q - v_h q) ^ 2 = (P.eval q) ^ 2)
      (h_half_bd : (|pStar| / 2) ≤ B * (M.elemLen j) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∫ q in a..b, (P.eval q) ^ 2)),
      Real.sqrt ρ / (2 * B) * M.meshSize ^ (1 / 2 : ℝ) * |pStar| ≤
        l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q) := by
    intro j a b hab ha hb P _hP_deg hP_half h_half_bd
    have hint_P : (∫ q in a..b, (P.eval q) ^ 2) =
        ∫ q in a..b, (dipolePotential L Q pStar q - v_h q) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne2 : ∀ᵐ q ∂volume, q ≠ b := by simp [ae_iff]
      filter_upwards [hne2] with q hq2 hq_mem
      rw [uIoc_of_le hab] at hq_mem
      exact (hP_half q ⟨hq_mem.1, lt_of_le_of_ne hq_mem.2 hq2⟩).symm
    have ha0 : 0 ≤ a := le_trans (M.nodes_nonneg j.castSucc) ha
    have hbL : b ≤ L := le_trans hb (M.nodes_le_L j.succ)
    have hle_tot : (∫ q in a..b, (P.eval q) ^ 2) ≤
        ∫ q in (0 : ℝ)..L, (dipolePotential L Q pStar q - v_h q) ^ 2 := by
      rw [hint_P]; exact hsub_int_le ha0 hab hbL
    have hsqrt_le : Real.sqrt (∫ q in a..b, (P.eval q) ^ 2) ≤
        l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q) := by
      rw [l2NormOnZeroL_def]; exact Real.sqrt_le_sqrt hle_tot
    have hpos_j := M.elemLen_pos j
    have h1 : |pStar| / 2 ≤ B * (M.elemLen j) ^ (-(1 / 2 : ℝ)) *
        l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q) :=
      h_half_bd.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
    have hmul_pos : 0 < M.elemLen j ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos_j _
    have h2 : M.elemLen j ^ (1 / 2 : ℝ) * (|pStar| / 2) ≤
        M.elemLen j ^ (1 / 2 : ℝ) * (B * (M.elemLen j) ^ (-(1 / 2 : ℝ)) *
          l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q)) :=
      mul_le_mul_of_nonneg_left h1 hmul_pos.le
    have hrpow_id : M.elemLen j ^ (1 / 2 : ℝ) * M.elemLen j ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hpos_j]; norm_num
    have hRHS_eq : M.elemLen j ^ (1 / 2 : ℝ) * (B * (M.elemLen j) ^ (-(1 / 2 : ℝ)) *
        l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q)) =
        B * l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q) := by
      calc M.elemLen j ^ (1 / 2 : ℝ) * (B * (M.elemLen j) ^ (-(1 / 2 : ℝ)) *
            l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q))
          = B * (M.elemLen j ^ (1 / 2 : ℝ) * M.elemLen j ^ (-(1 / 2 : ℝ))) *
              l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q) := by ring
        _ = B * l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q) := by
            rw [hrpow_id, mul_one]
    rw [hRHS_eq] at h2
    have hmesh_j : Real.sqrt ρ * M.meshSize ^ (1 / 2 : ℝ) ≤ M.elemLen j ^ (1 / 2 : ℝ) := by
      have hmul_sq := Real.sqrt_le_sqrt (hqu_elem j)
      rw [Real.sqrt_mul hρ.le, Real.sqrt_eq_rpow M.meshSize,
        Real.sqrt_eq_rpow (M.elemLen j)] at hmul_sq
      exact hmul_sq
    calc Real.sqrt ρ / (2 * B) * M.meshSize ^ (1 / 2 : ℝ) * |pStar|
        = (1 / B) * ((Real.sqrt ρ * M.meshSize ^ (1 / 2 : ℝ)) * (|pStar| / 2)) := by ring
      _ ≤ (1 / B) * (M.elemLen j ^ (1 / 2 : ℝ) * (|pStar| / 2)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmesh_j (by positivity)) (by positivity)
      _ ≤ (1 / B) * (B * l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = l2NormOnZeroL L (fun q ↦ dipolePotential L Q pStar q - v_h q) := by
          field_simp [hB_pos.ne']
  let φLeftPoly : Polynomial ℝ :=
    Polynomial.C pStar * (Polynomial.C (1 / L) * (Polynomial.X - Polynomial.C Q) +
      Polynomial.C (1 / 2 : ℝ))
  let φRightPoly : Polynomial ℝ :=
    Polynomial.C pStar * (Polynomial.C (1 / L) * (Polynomial.X - Polynomial.C Q) -
      Polynomial.C (1 / 2 : ℝ))
  have hdeg1_left : φLeftPoly ∈ Polynomial.degreeLE ℝ (max k 1) := by
    refine Polynomial.degreeLE_mono (Nat.cast_le.mpr (le_max_right k 1)) ?_
    rw [Polynomial.mem_degreeLE]
    dsimp only [φLeftPoly]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    rw [Polynomial.degree_C hp0, zero_add]
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
    refine (Polynomial.degree_mul_le _ _).trans ?_
    calc Polynomial.degree (Polynomial.C (1 / L)) +
          Polynomial.degree (Polynomial.X - Polynomial.C Q)
        ≤ 0 + 1 := add_le_add Polynomial.degree_C_le
          ((Polynomial.degree_sub_le _ _).trans
            (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide))))
      _ = 1 := zero_add 1
  have hdeg1_right : φRightPoly ∈ Polynomial.degreeLE ℝ (max k 1) := by
    refine Polynomial.degreeLE_mono (Nat.cast_le.mpr (le_max_right k 1)) ?_
    rw [Polynomial.mem_degreeLE]
    dsimp only [φRightPoly]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    rw [Polynomial.degree_C hp0, zero_add]
    refine (Polynomial.degree_sub_le _ _).trans
      (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
    refine (Polynomial.degree_mul_le _ _).trans ?_
    calc Polynomial.degree (Polynomial.C (1 / L)) +
          Polynomial.degree (Polynomial.X - Polynomial.C Q)
        ≤ 0 + 1 := add_le_add Polynomial.degree_C_le
          ((Polynomial.degree_sub_le _ _).trans
            (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide))))
      _ = 1 := zero_add 1
  have hdiff_LR : ∀ x : ℝ, φLeftPoly.eval x - φRightPoly.eval x = pStar := fun x ↦ by
    simp only [φLeftPoly, φRightPoly, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hφR_L_eq_φL_0 : φRightPoly.eval L = φLeftPoly.eval 0 := by
    simp only [φLeftPoly, φRightPoly, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [M.pos_L.ne']
    ring
  have hφ_left_eq : ∀ q : ℝ, Q - L < q → q < Q →
      dipolePotential L Q pStar q = φLeftPoly.eval q := fun q hq1 hq2 ↦ by
    have hqL : q + L ∈ Ioo Q (Q + L) := ⟨by linarith, by linarith⟩
    have hper := (periodic_dipolePotential L Q pStar q).symm
    rw [hper, dipolePotential_eq_on_Ioo M.pos_L hqL]
    simp only [φLeftPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    field_simp [M.pos_L.ne']
    ring
  have hφ_right_eq : ∀ q : ℝ, Q < q → q < Q + L →
      dipolePotential L Q pStar q = φRightPoly.eval q := fun q hq1 hq2 ↦ by
    rw [dipolePotential_eq_on_Ioo M.pos_L ⟨hq1, hq2⟩]
    simp only [φRightPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [M.pos_L.ne']
  let m : ℝ := (qL + qR) / 2
  rcases le_total Q m with hQm | hmQ
  · by_cases hA1 : |pStar| / 2 ≤ |p.eval qL - φLeftPoly.eval qL|
    · by_cases hiQ0 : iQ.1 = 0
      · by_cases hN1 : N = 1
        · have hqL0 : qL = 0 := by
            have h0 : iQ.castSucc = 0 := Fin.ext hiQ0
            dsimp [qL]; rw [h0, M.nodes_zero]
          have hqRL : qR = L := by
            have hs : iQ.succ = Fin.last N := Fin.ext (by simp [hiQ0, hN1])
            dsimp [qR]; rw [hs, M.nodes_last]
          have hp_LR : p.eval qR = p.eval qL := by
            have hper : v_h L = v_h 0 := by
              simpa using (mem_periodicLagrangeSpace_iff.mp hlag).2.1 0
            have hmem0 : qL ∈ M.elemIcc iQ := by
              rw [M.elemIcc_def]; exact ⟨le_rfl, hqLR.le⟩
            have hmemL : qR ∈ M.elemIcc iQ := by
              rw [M.elemIcc_def]; exact ⟨hqLR.le, le_rfl⟩
            rw [eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hmemL,
              eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hmem0, hqRL, hqL0, hper]
          let PR := p - φRightPoly
          have hPR_deg : PR ∈ Polynomial.degreeLE ℝ (max k 1) :=
            Submodule.sub_mem _ hp_deg hdeg1_right
          have hPR_val : |pStar| / 2 ≤ |PR.eval qR| := by
            have h1 : PR.eval qR = p.eval qL - φLeftPoly.eval qL := by
              rw [Polynomial.eval_sub, hp_LR, hqRL, hφR_L_eq_φL_0, hqL0]
            rwa [h1]
          have hbd := (hB hqLR hPR_deg qR ⟨hqLR.le, le_rfl⟩).2
          rw [← M.elemLen_def iQ] at hbd
          have hbd2 : |pStar| / 2 ≤ B * (M.elemLen iQ) ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (∫ q in m..qR, (PR.eval q) ^ 2) :=
            hPR_val.trans (by simpa [m] using hbd)
          have hP_half : ∀ q ∈ Ioo m qR,
              (dipolePotential L Q pStar q - v_h q) ^ 2 = (PR.eval q) ^ 2 := by
            intro q hq
            have hm_gt : qL ≤ m := by dsimp [m]; linarith
            have hq_e : q ∈ M.elemIcc iQ := by
              rw [M.elemIcc_def]; exact ⟨le_trans hm_gt hq.1.le, hq.2.le⟩
            have hvq : v_h q = p.eval q :=
              (eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hq_e).symm
            have hq_gt : Q < q := lt_of_le_of_lt hQm hq.1
            have hq_lt : q < Q + L := by
              have hqL2 : q < L := lt_of_lt_of_le hq.2 (M.nodes_le_L iQ.succ)
              linarith [hQ.1]
            rw [hφ_right_eq q hq_gt hq_lt, hvq, Polynomial.eval_sub]
            ring_nf
          exact hlower_from_poly iQ m qR (by dsimp [m]; linarith) (by dsimp [m]; linarith) le_rfl
            PR hPR_deg hP_half hbd2
        · have hN : 2 ≤ N := by have := M.one_le_N; omega
          let iL : Fin N := ⟨N - 1, Nat.sub_lt M.one_le_N zero_lt_one⟩
          have hiL_succ : M.nodes iL.succ = L := by
            have hs : iL.succ = Fin.last N := by ext; simp [iL]; omega
            rw [hs, M.nodes_last]
          have hqL0 : qL = 0 := by
            have h0 : iQ.castSucc = 0 := Fin.ext hiQ0
            dsimp [qL]; rw [h0, M.nodes_zero]
          have hvL_eq : v_h L = p.eval qL := by
            have hper : v_h L = v_h 0 := by
              simpa using (mem_periodicLagrangeSpace_iff.mp hlag).2.1 0
            have hmem0 : qL ∈ M.elemIcc iQ := by
              rw [M.elemIcc_def]; exact ⟨le_rfl, hqLR.le⟩
            rw [hper, ← hqL0, eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hmem0]
          let pL := elemPoly M k v_h hlag iL
          let PL := pL - φRightPoly
          have hPL_deg : PL ∈ Polynomial.degreeLE ℝ (max k 1) :=
            Submodule.sub_mem _
              (Polynomial.degreeLE_mono (Nat.cast_le.mpr (le_max_left k 1))
                (elemPoly_mem_degreeLE M k v_h hlag iL)) hdeg1_right
          have hpL_L : pL.eval L = p.eval qL := by
            have hmemR : L ∈ M.elemIcc iL := by
              rw [M.elemIcc_def, hiL_succ]
              exact ⟨(hiL_succ ▸ M.nodes_castSucc_lt_succ iL).le, le_rfl⟩
            rw [eval_elemPoly_eq_on_elemIcc M k v_h hlag iL hmemR, hvL_eq]
          have hPL_val : |pStar| / 2 ≤ |PL.eval L| := by
            have h1 : PL.eval L = p.eval qL - φLeftPoly.eval qL := by
              rw [Polynomial.eval_sub, hpL_L, hφR_L_eq_φL_0, hqL0]
            rwa [h1]
          have hQ_lt_cast : Q < M.nodes iL.castSucc := by
            have h1 : (1 : ℕ) ≤ iL.castSucc.1 := by simp [iL]; omega
            have h2 : qR ≤ M.nodes iL.castSucc := by
              have hs : iQ.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hiQ0])
              dsimp [qR]; rw [hs]
              exact M.strictMono_nodes.monotone (Fin.mk_le_mk.mpr h1)
            linarith [hQ_oo.2]
          have hP_half : ∀ q ∈ Ioo (M.nodes iL.castSucc) ((M.nodes iL.castSucc + L) / 2),
              (dipolePotential L Q pStar q - v_h q) ^ 2 = (PL.eval q) ^ 2 := by
            intro q hq
            have hq_e : q ∈ M.elemIcc iL := by
              rw [M.elemIcc_def, hiL_succ]
              exact ⟨hq.1.le, by linarith [(hiL_succ ▸ M.nodes_castSucc_lt_succ iL).le, hq.2]⟩
            have hvq : v_h q = pL.eval q :=
              (eval_elemPoly_eq_on_elemIcc M k v_h hlag iL hq_e).symm
            have hq_gt_Q : Q < q := lt_trans hQ_lt_cast hq.1
            have hq_lt_QL : q < Q + L := by
              have hlt := hiL_succ ▸ M.nodes_castSucc_lt_succ iL
              linarith [hq.2, hQ.1]
            rw [hφ_right_eq q hq_gt_Q hq_lt_QL, hvq, Polynomial.eval_sub]
            ring_nf
          have hltL := hiL_succ ▸ M.nodes_castSucc_lt_succ iL
          have hbd := (hB hltL hPL_deg L ⟨hltL.le, le_rfl⟩).1
          have hbd_len : |PL.eval L| ≤ B * (M.elemLen iL) ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (∫ s in M.nodes iL.castSucc..(M.nodes iL.castSucc + L) / 2,
                (PL.eval s) ^ 2) := by
            simpa [M.elemLen_def iL, hiL_succ] using hbd
          exact hlower_from_poly iL (M.nodes iL.castSucc) ((M.nodes iL.castSucc + L) / 2)
            (by linarith) le_rfl (by rw [hiL_succ]; linarith) PL hPL_deg
            hP_half (hPL_val.trans hbd_len)
      · let iL : Fin N := ⟨iQ.1 - 1, by omega⟩
        have hiL_succ : M.nodes iL.succ = qL := by
          have hs : iL.succ = iQ.castSucc := Fin.ext (by simp [iL]; omega)
          dsimp [qL]; rw [hs]
        let pL := elemPoly M k v_h hlag iL
        let PL := pL - φLeftPoly
        have hPL_deg : PL ∈ Polynomial.degreeLE ℝ (max k 1) :=
          Submodule.sub_mem _
            (Polynomial.degreeLE_mono (Nat.cast_le.mpr (le_max_left k 1))
              (elemPoly_mem_degreeLE M k v_h hlag iL)) hdeg1_left
        have hpL_qL : pL.eval qL = p.eval qL := by
          have hmemR : qL ∈ M.elemIcc iL := by
            rw [M.elemIcc_def, hiL_succ]
            exact ⟨(hiL_succ ▸ M.nodes_castSucc_lt_succ iL).le, le_rfl⟩
          have hmemL : qL ∈ M.elemIcc iQ := by
            rw [M.elemIcc_def]; exact ⟨le_rfl, hqLR.le⟩
          rw [eval_elemPoly_eq_on_elemIcc M k v_h hlag iL hmemR,
            eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hmemL]
        have hPL_val : |pStar| / 2 ≤ |PL.eval qL| := by
          have h1 : PL.eval qL = p.eval qL - φLeftPoly.eval qL := by
            rw [Polynomial.eval_sub, hpL_qL]
          rwa [h1]
        have hP_half : ∀ q ∈ Ioo (M.nodes iL.castSucc) ((M.nodes iL.castSucc + qL) / 2),
            (dipolePotential L Q pStar q - v_h q) ^ 2 = (PL.eval q) ^ 2 := by
          intro q hq
          have hltL := hiL_succ ▸ M.nodes_castSucc_lt_succ iL
          have hq_e : q ∈ M.elemIcc iL := by
            rw [M.elemIcc_def, hiL_succ]; exact ⟨hq.1.le, by linarith [hq.2]⟩
          have hvq : v_h q = pL.eval q :=
            (eval_elemPoly_eq_on_elemIcc M k v_h hlag iL hq_e).symm
          have hq_gt : Q - L < q := by
            have h0 : 0 ≤ M.nodes iL.castSucc := M.nodes_nonneg iL.castSucc
            linarith [hQ.2, hq.1]
          have hq_lt : q < Q := by linarith [hq.2, hQ_oo.1]
          rw [hφ_left_eq q hq_gt hq_lt, hvq, Polynomial.eval_sub]
          ring_nf
        have hltL := hiL_succ ▸ M.nodes_castSucc_lt_succ iL
        have hbd := (hB hltL hPL_deg qL ⟨hltL.le, le_rfl⟩).1
        rw [← hiL_succ, ← M.elemLen_def iL] at hbd
        exact hlower_from_poly iL (M.nodes iL.castSucc) ((M.nodes iL.castSucc + qL) / 2)
          (by linarith) le_rfl (by rw [hiL_succ]; linarith) PL hPL_deg hP_half
          (hPL_val.trans (by simpa [hiL_succ] using hbd))
    · have hA2 : |pStar| / 2 ≤ |p.eval qL - φRightPoly.eval qL| := by
        have htri : |pStar| ≤
            |p.eval qL - φLeftPoly.eval qL| + |p.eval qL - φRightPoly.eval qL| := by
          have hEq : pStar =
              (φLeftPoly.eval qL - p.eval qL) + (p.eval qL - φRightPoly.eval qL) := by
            linarith [hdiff_LR qL]
          calc |pStar|
              = |(φLeftPoly.eval qL - p.eval qL) + (p.eval qL - φRightPoly.eval qL)| := by
                  rw [hEq]
            _ ≤ |φLeftPoly.eval qL - p.eval qL| + |p.eval qL - φRightPoly.eval qL| :=
                  abs_add_le _ _
            _ = |p.eval qL - φLeftPoly.eval qL| + |p.eval qL - φRightPoly.eval qL| := by
                  rw [abs_sub_comm]
        linarith
      let PR := p - φRightPoly
      have hPR_deg : PR ∈ Polynomial.degreeLE ℝ (max k 1) :=
        Submodule.sub_mem _ hp_deg hdeg1_right
      have hPR_val : |pStar| / 2 ≤ |PR.eval qL| := by
        rwa [Polynomial.eval_sub]
      have hbd := (hB hqLR hPR_deg qL ⟨le_rfl, hqLR.le⟩).2
      rw [← M.elemLen_def iQ] at hbd
      have hbd2 : |pStar| / 2 ≤ B * (M.elemLen iQ) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∫ q in m..qR, (PR.eval q) ^ 2) :=
        hPR_val.trans (by simpa [m] using hbd)
      have hP_half : ∀ q ∈ Ioo m qR,
          (dipolePotential L Q pStar q - v_h q) ^ 2 = (PR.eval q) ^ 2 := by
        intro q hq
        have hm_gt : qL ≤ m := by dsimp [m]; linarith
        have hq_e : q ∈ M.elemIcc iQ := by
          rw [M.elemIcc_def]; exact ⟨le_trans hm_gt hq.1.le, hq.2.le⟩
        have hvq : v_h q = p.eval q := (eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hq_e).symm
        have hq_gt : Q < q := lt_of_le_of_lt hQm hq.1
        have hq_lt : q < Q + L := by
          have hqL2 : q < L := lt_of_lt_of_le hq.2 (M.nodes_le_L iQ.succ)
          linarith [hQ.1]
        rw [hφ_right_eq q hq_gt hq_lt, hvq, Polynomial.eval_sub]
        ring_nf
      exact hlower_from_poly iQ m qR (by dsimp [m]; linarith) (by dsimp [m]; linarith) le_rfl
        PR hPR_deg hP_half hbd2
  · by_cases hB1 : |pStar| / 2 ≤ |p.eval qR - φRightPoly.eval qR|
    · by_cases hiRN : iQ.1 + 1 = N
      · by_cases hN1 : N = 1
        · have hiQ0 : iQ.1 = 0 := by omega
          have hqL0 : qL = 0 := by
            have h0 : iQ.castSucc = 0 := Fin.ext hiQ0
            dsimp [qL]; rw [h0, M.nodes_zero]
          have hqRL : qR = L := by
            have hs : iQ.succ = Fin.last N := Fin.ext hiRN
            dsimp [qR]; rw [hs, M.nodes_last]
          have hp_0L : p.eval qL = p.eval qR := by
            have hper : v_h L = v_h 0 := by
              simpa using (mem_periodicLagrangeSpace_iff.mp hlag).2.1 0
            have hmem0 : qL ∈ M.elemIcc iQ := by
              rw [M.elemIcc_def]; exact ⟨le_rfl, hqLR.le⟩
            have hmemL : qR ∈ M.elemIcc iQ := by
              rw [M.elemIcc_def]; exact ⟨hqLR.le, le_rfl⟩
            rw [eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hmem0,
              eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hmemL, hqL0, hqRL, hper]
          let PL := p - φLeftPoly
          have hPL_deg : PL ∈ Polynomial.degreeLE ℝ (max k 1) :=
            Submodule.sub_mem _ hp_deg hdeg1_left
          have hPL_val : |pStar| / 2 ≤ |PL.eval qL| := by
            have h1 : PL.eval qL = p.eval qR - φRightPoly.eval qR := by
              rw [Polynomial.eval_sub, hp_0L, hqL0, ← hφR_L_eq_φL_0, hqRL]
            rwa [h1]
          have hbd := (hB hqLR hPL_deg qL ⟨le_rfl, hqLR.le⟩).1
          rw [← M.elemLen_def iQ] at hbd
          have hbd2 : |pStar| / 2 ≤ B * (M.elemLen iQ) ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (∫ q in qL..m, (PL.eval q) ^ 2) :=
            hPL_val.trans (by simpa [m] using hbd)
          have hP_half : ∀ q ∈ Ioo qL m,
              (dipolePotential L Q pStar q - v_h q) ^ 2 = (PL.eval q) ^ 2 := by
            intro q hq
            have hm_lt : m ≤ qR := by dsimp [m]; linarith
            have hq_e : q ∈ M.elemIcc iQ := by
              rw [M.elemIcc_def]; exact ⟨hq.1.le, le_trans hq.2.le hm_lt⟩
            have hvq : v_h q = p.eval q :=
              (eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hq_e).symm
            have hq_gt : Q - L < q := by
              have h0 : 0 ≤ qL := M.nodes_nonneg iQ.castSucc
              linarith [hQ.2, hq.1]
            have hq_lt : q < Q := lt_of_lt_of_le hq.2 hmQ
            rw [hφ_left_eq q hq_gt hq_lt, hvq, Polynomial.eval_sub]
            ring_nf
          exact hlower_from_poly iQ qL m (by dsimp [m]; linarith) le_rfl (by dsimp [m]; linarith)
            PL hPL_deg hP_half hbd2
        · have hN : 2 ≤ N := by have := M.one_le_N; omega
          let iR : Fin N := ⟨0, M.one_le_N⟩
          have hiR_cast : M.nodes iR.castSucc = 0 := by
            have h0 : iR.castSucc = 0 := rfl
            rw [h0, M.nodes_zero]
          have hqRL : qR = L := by
            have hs : iQ.succ = Fin.last N := Fin.ext hiRN
            dsimp [qR]; rw [hs, M.nodes_last]
          have hv0_eq : v_h 0 = p.eval qR := by
            have hper : v_h L = v_h 0 := by
              simpa using (mem_periodicLagrangeSpace_iff.mp hlag).2.1 0
            have hmemL : qR ∈ M.elemIcc iQ := by
              rw [M.elemIcc_def]; exact ⟨hqLR.le, le_rfl⟩
            rw [← hper, ← hqRL, eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hmemL]
          let pR := elemPoly M k v_h hlag iR
          let PR := pR - φLeftPoly
          have hPR_deg : PR ∈ Polynomial.degreeLE ℝ (max k 1) :=
            Submodule.sub_mem _
              (Polynomial.degreeLE_mono (Nat.cast_le.mpr (le_max_left k 1))
                (elemPoly_mem_degreeLE M k v_h hlag iR)) hdeg1_left
          have hpR_0 : pR.eval 0 = p.eval qR := by
            have hmem0 : (0 : ℝ) ∈ M.elemIcc iR := by
              rw [M.elemIcc_def, hiR_cast]
              exact ⟨le_rfl, (hiR_cast ▸ M.nodes_castSucc_lt_succ iR).le⟩
            rw [eval_elemPoly_eq_on_elemIcc M k v_h hlag iR hmem0, hv0_eq]
          have hPR_val : |pStar| / 2 ≤ |PR.eval 0| := by
            have h1 : PR.eval 0 = p.eval qR - φRightPoly.eval qR := by
              rw [Polynomial.eval_sub, hpR_0, ← hφR_L_eq_φL_0, hqRL]
            rwa [h1]
          have hsucc_lt_Q : M.nodes iR.succ ≤ qL := by
            have h1 : iR.succ.1 ≤ iQ.castSucc.1 := by simp [iR]; omega
            exact M.strictMono_nodes.monotone (Fin.mk_le_mk.mpr h1)
          have hP_half : ∀ q ∈ Ioo ((0 + M.nodes iR.succ) / 2) (M.nodes iR.succ),
              (dipolePotential L Q pStar q - v_h q) ^ 2 = (PR.eval q) ^ 2 := by
            intro q hq
            have hlt0 := hiR_cast ▸ M.nodes_castSucc_lt_succ iR
            have hq_e : q ∈ M.elemIcc iR := by
              rw [M.elemIcc_def, hiR_cast]; exact ⟨by linarith [hq.1], hq.2.le⟩
            have hvq : v_h q = pR.eval q :=
              (eval_elemPoly_eq_on_elemIcc M k v_h hlag iR hq_e).symm
            have hq_gt : Q - L < q := by linarith [hq.1, hlt0, hQ.2]
            have hq_lt : q < Q := by linarith [hq.2, hsucc_lt_Q, hQ_oo.1]
            rw [hφ_left_eq q hq_gt hq_lt, hvq, Polynomial.eval_sub]
            ring_nf
          have hlt0 := hiR_cast ▸ M.nodes_castSucc_lt_succ iR
          have hbd := (hB hlt0 hPR_deg 0 ⟨le_rfl, hlt0.le⟩).2
          rw [← hiR_cast, ← M.elemLen_def iR] at hbd
          exact hlower_from_poly iR ((0 + M.nodes iR.succ) / 2) (M.nodes iR.succ)
            (by linarith) (by rw [hiR_cast]; linarith) le_rfl PR hPR_deg hP_half
            (hPR_val.trans (by simpa [hiR_cast] using hbd))
      · let iR : Fin N := ⟨iQ.1 + 1, by omega⟩
        have hiR_cast : M.nodes iR.castSucc = qR := by
          have hs : iR.castSucc = iQ.succ := Fin.ext rfl
          dsimp [qR]; rw [hs]
        let pR := elemPoly M k v_h hlag iR
        let PR := pR - φRightPoly
        have hPR_deg : PR ∈ Polynomial.degreeLE ℝ (max k 1) :=
          Submodule.sub_mem _
            (Polynomial.degreeLE_mono (Nat.cast_le.mpr (le_max_left k 1))
              (elemPoly_mem_degreeLE M k v_h hlag iR)) hdeg1_right
        have hpR_qR : pR.eval qR = p.eval qR := by
          have hmemL : qR ∈ M.elemIcc iR := by
            rw [M.elemIcc_def, hiR_cast]
            exact ⟨le_rfl, (hiR_cast ▸ M.nodes_castSucc_lt_succ iR).le⟩
          have hmemR : qR ∈ M.elemIcc iQ := by
            rw [M.elemIcc_def]; exact ⟨hqLR.le, le_rfl⟩
          rw [eval_elemPoly_eq_on_elemIcc M k v_h hlag iR hmemL,
            eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hmemR]
        have hPR_val : |pStar| / 2 ≤ |PR.eval qR| := by
          have h1 : PR.eval qR = p.eval qR - φRightPoly.eval qR := by
            rw [Polynomial.eval_sub, hpR_qR]
          rwa [h1]
        have hP_half : ∀ q ∈ Ioo ((qR + M.nodes iR.succ) / 2) (M.nodes iR.succ),
            (dipolePotential L Q pStar q - v_h q) ^ 2 = (PR.eval q) ^ 2 := by
          intro q hq
          have hltR := hiR_cast ▸ M.nodes_castSucc_lt_succ iR
          have hq_e : q ∈ M.elemIcc iR := by
            rw [M.elemIcc_def, hiR_cast]; exact ⟨by linarith [hq.1], hq.2.le⟩
          have hvq : v_h q = pR.eval q :=
            (eval_elemPoly_eq_on_elemIcc M k v_h hlag iR hq_e).symm
          have hq_gt : Q < q := by linarith [hq.1, hltR, hQ_oo.2]
          have hq_lt : q < Q + L := by
            have hleL := M.nodes_le_L iR.succ
            linarith [hq.2, hQ.1]
          rw [hφ_right_eq q hq_gt hq_lt, hvq, Polynomial.eval_sub]
          ring_nf
        have hltR := hiR_cast ▸ M.nodes_castSucc_lt_succ iR
        have hbd := (hB hltR hPR_deg qR ⟨le_rfl, hltR.le⟩).2
        rw [← hiR_cast, ← M.elemLen_def iR] at hbd
        exact hlower_from_poly iR ((qR + M.nodes iR.succ) / 2) (M.nodes iR.succ)
          (by linarith) (by rw [hiR_cast]; linarith) le_rfl PR hPR_deg hP_half
          (hPR_val.trans (by simpa [hiR_cast] using hbd))
    · have hB2 : |pStar| / 2 ≤ |p.eval qR - φLeftPoly.eval qR| := by
        have htri : |pStar| ≤
            |p.eval qR - φRightPoly.eval qR| + |p.eval qR - φLeftPoly.eval qR| := by
          have hEq : pStar =
              (φLeftPoly.eval qR - p.eval qR) + (p.eval qR - φRightPoly.eval qR) := by
            linarith [hdiff_LR qR]
          calc |pStar|
              = |(φLeftPoly.eval qR - p.eval qR) + (p.eval qR - φRightPoly.eval qR)| := by
                  rw [hEq]
            _ ≤ |φLeftPoly.eval qR - p.eval qR| + |p.eval qR - φRightPoly.eval qR| :=
                  abs_add_le _ _
            _ = |p.eval qR - φRightPoly.eval qR| + |p.eval qR - φLeftPoly.eval qR| := by
                  rw [abs_sub_comm, add_comm]
        linarith
      let PL := p - φLeftPoly
      have hPL_deg : PL ∈ Polynomial.degreeLE ℝ (max k 1) :=
        Submodule.sub_mem _ hp_deg hdeg1_left
      have hPL_val : |pStar| / 2 ≤ |PL.eval qR| := by
        rwa [Polynomial.eval_sub]
      have hbd := (hB hqLR hPL_deg qR ⟨hqLR.le, le_rfl⟩).1
      rw [← M.elemLen_def iQ] at hbd
      have hbd2 : |pStar| / 2 ≤ B * (M.elemLen iQ) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∫ q in qL..m, (PL.eval q) ^ 2) :=
        hPL_val.trans (by simpa [m] using hbd)
      have hP_half : ∀ q ∈ Ioo qL m,
          (dipolePotential L Q pStar q - v_h q) ^ 2 = (PL.eval q) ^ 2 := by
        intro q hq
        have hm_lt : m ≤ qR := by dsimp [m]; linarith
        have hq_e : q ∈ M.elemIcc iQ := by
          rw [M.elemIcc_def]; exact ⟨hq.1.le, le_trans hq.2.le hm_lt⟩
        have hvq : v_h q = p.eval q := (eval_elemPoly_eq_on_elemIcc M k v_h hlag iQ hq_e).symm
        have hq_gt : Q - L < q := by
          have h0 : 0 ≤ qL := M.nodes_nonneg iQ.castSucc
          linarith [hQ.2, hq.1]
        have hq_lt : q < Q := lt_of_lt_of_le hq.2 hmQ
        rw [hφ_left_eq q hq_gt hq_lt, hvq, Polynomial.eval_sub]
        ring_nf
      exact hlower_from_poly iQ qL m (by dsimp [m]; linarith) le_rfl (by dsimp [m]; linarith)
        PL hPL_deg hP_half hbd2

/-- **Single-source sharpness lower bound**:
when $p^{\ast} \ne 0$, no CG approximation $v_h \in V_h^{(k)}$ of any degree $k \ge 1$ can beat
the $h^{1/2}$ convergence rate on any $\rho$-quasi-uniform periodic mesh. -/
theorem singleSource_cg_l2_sharp_lower_bound (k : ℕ) (L : ℝ) (hL : 0 < L) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c > 0, ∀ {N : ℕ} (M : PeriodicMesh L N), 1 ≤ k → M.IsQuasiUniform ρ →
      ∀ {Q : ℝ}, Q ∈ Ico 0 L → ¬ M.IsMeshNode Q → ∀ (ψStar pStar : ℝ) {v_h : ℝ → ℝ},
      v_h ∈ periodicCGSpace M k →
      c * M.meshSize ^ (1 / 2 : ℝ) * |pStar| - Real.sqrt 2 * M.meshSize ^ (3 / 2 : ℝ) * |ψStar| ≤
        l2NormOnZeroL L (fun q ↦ exactSingleSourcePotential L Q ψStar pStar q - v_h q) := by
  obtain ⟨c, hc_pos, hc⟩ := dipole_best_approx_lower_bound k ρ hρ
  refine ⟨c, hc_pos, fun {N} M hk hqu {Q} hQ hnode ψStar pStar {v_h} hv_h ↦ ?_⟩
  let φM := monopolePotential L Q ψStar
  let φD := dipolePotential L Q pStar
  let uhM := cgMonopoleApprox M k Q ψStar
  let w := fun q ↦ v_h q - uhM q
  have hw_mem : w ∈ periodicCGSpace M k :=
    Submodule.sub_mem _ hv_h (cgMonopoleApprox_mem M k Q ψStar)
  have hlow := hc M hqu hQ hnode pStar hw_mem
  have hmon := monopole_l2_error_le M hk hQ ψStar
  have hφ_m2 : MemLp (fun q ↦ exactSingleSourcePotential L Q ψStar pStar q - v_h q) 2
      (volume.restrict (Ioc 0 L)) :=
    (memLp_two_exactSingleSourcePotential hL Q ψStar pStar).sub
      (memLp_of_mem_periodicLagrangeSpace M k (mem_periodicCGSpace_iff.mp hv_h).1 2)
  have hM_m2 : MemLp (fun q ↦ φM q - uhM q) 2 (volume.restrict (Ioc 0 L)) :=
    (memLp_two_monopolePotential hL Q ψStar).sub
      (memLp_of_mem_periodicLagrangeSpace M k
        (mem_periodicCGSpace_iff.mp (cgMonopoleApprox_mem M k Q ψStar)).1 2)
  have h1_sq : IntervalIntegrable
      (fun q ↦ (exactSingleSourcePotential L Q ψStar pStar q - v_h q) ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hφ_m2.integrable_sq
  have h2_sq : IntervalIntegrable (fun q ↦ (φM q - uhM q) ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hM_m2.integrable_sq
  have h12 : IntervalIntegrable
      (fun q ↦ (exactSingleSourcePotential L Q ψStar pStar q - v_h q) * (φM q - uhM q))
      volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hφ_m2.integrable_mul hM_m2
  have hsub_eq : (fun q ↦ φD q - w q) =
      fun q ↦ (exactSingleSourcePotential L Q ψStar pStar q - v_h q) - (φM q - uhM q) := by
    ext q
    rw [exactSingleSourcePotential_def]
    dsimp [φM, φD, w]
    ring
  have htri := l2NormOnZeroL_sub_le hL h1_sq h2_sq h12
  change l2NormOnZeroL L (fun q ↦ (exactSingleSourcePotential L Q ψStar pStar q - v_h q) -
      (φM q - uhM q)) ≤
    l2NormOnZeroL L (fun q ↦ exactSingleSourcePotential L Q ψStar pStar q - v_h q) +
      l2NormOnZeroL L (fun q ↦ φM q - uhM q) at htri
  rw [← hsub_eq] at htri
  change c * M.meshSize ^ (1 / 2 : ℝ) * |pStar| ≤
      l2NormOnZeroL L (fun q ↦ φD q - w q) at hlow
  change l2NormOnZeroL L (fun q ↦ φM q - uhM q) ≤
      Real.sqrt 2 * M.meshSize ^ (3 / 2 : ℝ) * |ψStar| at hmon
  linarith [htri, hlow, hmon]

/-- **Sharpness of the $h^{1/2}$ exponent across all polynomial degrees $k \ge 1$**:
for any $k \ge 1$, $L > 0$, $p^{\ast} \ne 0$, $\psi^{\ast} \in \mathbb{R}$, $\alpha > 1/2$, and
$C > 0$, there exists $N \ge 1$, a $1$-quasi-uniform mesh $M$ on $[0, L]$, and a non-nodal
particle position $Q \in [0, L)$ at which the $L^2$ error strictly exceeds
$C\, h^{\alpha}\, (|\psi^{\ast}| + |p^{\ast}|)$. -/
theorem singleSource_cg_no_higher_rate (k : ℕ) (hk : 1 ≤ k) (L : ℝ) (hL : 0 < L)
    (ψStar pStar : ℝ) (hpStar : pStar ≠ 0) (α : ℝ) (hα : 1 / 2 < α) (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (M : PeriodicMesh L N) (Q : ℝ) (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q),
      1 ≤ N ∧ M.IsQuasiUniform 1 ∧
      C * M.meshSize ^ α * (|ψStar| + |pStar|) <
        l2NormOnZeroL L (fun q ↦
          exactSingleSourcePotential L Q ψStar pStar q -
            cgSingleSourceApprox M k Q hQ hnode ψStar pStar q) := by
  obtain ⟨c, hc_pos, hc⟩ := singleSource_cg_l2_sharp_lower_bound k L hL 1 zero_lt_one
  have hp_pos : 0 < |pStar| := abs_pos.mpr hpStar
  have hsum_pos : 0 < |ψStar| + |pStar| := by linarith [abs_nonneg ψStar]
  let β : ℝ := α - 1 / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  let K₁ : ℝ := C * (|ψStar| + |pStar|)
  have hK₁_pos : 0 < K₁ := mul_pos hC hsum_pos
  let K₂ : ℝ := Real.sqrt 2 * (|ψStar| + |pStar|)
  have hK₂_pos : 0 < K₂ := by positivity
  let r₁ : ℝ := (c * |pStar|) / (2 * K₁)
  have hr₁_pos : 0 < r₁ := by positivity
  let r₂ : ℝ := (c * |pStar|) / (2 * K₂)
  have hr₂_pos : 0 < r₂ := by positivity
  let B₁ : ℝ := L / r₁ ^ (1 / β)
  let B₂ : ℝ := L / r₂
  let N : ℕ := max 2 (max (⌊B₁⌋₊ + 1) (⌊B₂⌋₊ + 1))
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNB₁ : B₁ < (N : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one B₁)
    (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have hNB₂ : B₂ < (N : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one B₂)
    (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  let M := uniformPeriodicMesh L N hL hN1
  let Q : ℝ := L / (2 * (N : ℝ))
  have h1_lt_2N : (1 : ℝ) < 2 * (N : ℝ) := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hQ : Q ∈ Ico 0 L := ⟨by positivity, div_lt_self hL h1_lt_2N⟩
  have hnode : ¬ M.IsMeshNode Q := by
    rw [M.isMeshNode_def]
    rintro ⟨j, hj⟩
    rw [uniformPeriodicMesh_nodes] at hj
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hL_ne : L ≠ 0 := hL.ne'
    have hj_eq : (2 : ℝ) * (j : ℝ) = 1 := by
      dsimp [Q] at hj
      field_simp at hj
      linarith
    have hj_nat : 2 * (j : ℕ) = 1 := by exact_mod_cast hj_eq
    omega
  refine ⟨N, M, Q, hQ, hnode, hN1, isQuasiUniform_uniformPeriodicMesh L N hL hN1, ?_⟩
  have hh_eq : M.meshSize = L / (N : ℝ) := uniformPeriodicMesh_meshSize L N hL hN1
  have hh_pos : 0 < M.meshSize := M.meshSize_pos
  have hh_lt_r₁ : M.meshSize < r₁ ^ (1 / β) := by
    rw [hh_eq, div_lt_iff₀ hN_pos]
    have hr₁_pow_pos : 0 < r₁ ^ (1 / β) := Real.rpow_pos_of_pos hr₁_pos _
    have hmul := mul_lt_mul_of_pos_right hNB₁ hr₁_pow_pos
    rwa [div_mul_cancel₀ _ hr₁_pow_pos.ne', mul_comm] at hmul
  have hhβ_lt : M.meshSize ^ β < r₁ := by
    have hpow := Real.rpow_lt_rpow hh_pos.le hh_lt_r₁ hβ_pos
    rw [← Real.rpow_mul hr₁_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hterm₁ : K₁ * M.meshSize ^ β < c * |pStar| / 2 := by
    have hmul := mul_lt_mul_of_pos_left hhβ_lt hK₁_pos
    have hr₁_simp : K₁ * r₁ = c * |pStar| / 2 := by
      dsimp [r₁]; field_simp [hK₁_pos.ne']
    rwa [hr₁_simp] at hmul
  have hh_lt_r₂ : M.meshSize < r₂ := by
    rw [hh_eq, div_lt_iff₀ hN_pos]
    have hmul := mul_lt_mul_of_pos_right hNB₂ hr₂_pos
    rwa [div_mul_cancel₀ _ hr₂_pos.ne', mul_comm] at hmul
  have hterm₂ : Real.sqrt 2 * |ψStar| * M.meshSize < c * |pStar| / 2 := by
    have hle_K₂ : Real.sqrt 2 * |ψStar| ≤ K₂ := by
      dsimp [K₂]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg pStar]) (Real.sqrt_nonneg _)
    have h1 : Real.sqrt 2 * |ψStar| * M.meshSize ≤ K₂ * M.meshSize :=
      mul_le_mul_of_nonneg_right hle_K₂ hh_pos.le
    have h2 : K₂ * M.meshSize < c * |pStar| / 2 := by
      have hmul := mul_lt_mul_of_pos_left hh_lt_r₂ hK₂_pos
      have hr₂_simp : K₂ * r₂ = c * |pStar| / 2 := by
        dsimp [r₂]; field_simp [hK₂_pos.ne']
      rwa [hr₂_simp] at hmul
    exact lt_of_le_of_lt h1 h2
  have hsum_lt :
      M.meshSize ^ (1 / 2 : ℝ) * (K₁ * M.meshSize ^ β + Real.sqrt 2 * |ψStar| * M.meshSize) <
        M.meshSize ^ (1 / 2 : ℝ) * (c * |pStar|) :=
    mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos hh_pos _)
  have hrpow_α : M.meshSize ^ (1 / 2 : ℝ) * M.meshSize ^ β = M.meshSize ^ α := by
    rw [← Real.rpow_add hh_pos]
    congr 1; dsimp [β]; ring
  have hrpow_32 : M.meshSize ^ (1 / 2 : ℝ) * M.meshSize = M.meshSize ^ (3 / 2 : ℝ) := by
    calc M.meshSize ^ (1 / 2 : ℝ) * M.meshSize
        = M.meshSize ^ (1 / 2 : ℝ) * M.meshSize ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = M.meshSize ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add hh_pos _ _).symm
      _ = M.meshSize ^ (3 / 2 : ℝ) := by norm_num
  have hlhs_lt :
      C * M.meshSize ^ α * (|ψStar| + |pStar|) <
        c * M.meshSize ^ (1 / 2 : ℝ) * |pStar| -
          Real.sqrt 2 * M.meshSize ^ (3 / 2 : ℝ) * |ψStar| := by
    have hexp :
        M.meshSize ^ (1 / 2 : ℝ) * (K₁ * M.meshSize ^ β + Real.sqrt 2 * |ψStar| * M.meshSize) =
          C * M.meshSize ^ α * (|ψStar| + |pStar|) +
            Real.sqrt 2 * M.meshSize ^ (3 / 2 : ℝ) * |ψStar| := by
      calc M.meshSize ^ (1 / 2 : ℝ) * (K₁ * M.meshSize ^ β + Real.sqrt 2 * |ψStar| * M.meshSize)
          = K₁ * (M.meshSize ^ (1 / 2 : ℝ) * M.meshSize ^ β) +
              Real.sqrt 2 * (M.meshSize ^ (1 / 2 : ℝ) * M.meshSize) * |ψStar| := by ring
        _ = C * M.meshSize ^ α * (|ψStar| + |pStar|) +
              Real.sqrt 2 * M.meshSize ^ (3 / 2 : ℝ) * |ψStar| := by
            rw [hrpow_α, hrpow_32]; dsimp [K₁]; ring
    linarith [hsum_lt, hexp]
  have hlow := hc M hk (isQuasiUniform_uniformPeriodicMesh L N hL hN1) hQ hnode ψStar pStar
    (cgSingleSourceApprox_mem M k Q hQ hnode ψStar pStar)
  exact lt_of_lt_of_le hlhs_lt hlow

/-- Non-vacuity benchmark: there exists a $1$-quasi-uniform periodic mesh on $[0, 1]$ with
$N \ge 2$ elements, degree $k = 2$, non-nodal particle position $Q \in [0, 1)$, and nonzero
monopole and dipole weights $\psi^{\ast} = p^{\ast} = 1$ with strictly positive $L^2$ error. -/
theorem exists_nondegenerate_cgConvergence_benchmark :
    ∃ (L : ℝ) (N k : ℕ) (M : PeriodicMesh L N) (Q ψStar pStar : ℝ)
      (hQ : Q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode Q),
      0 < L ∧ 1 ≤ k ∧ 1 ≤ N ∧ M.IsQuasiUniform 1 ∧ pStar ≠ 0 ∧ ψStar ≠ 0 ∧
      0 < l2NormOnZeroL L (fun q ↦
        exactSingleSourcePotential L Q ψStar pStar q -
          cgSingleSourceApprox M k Q hQ hnode ψStar pStar q) := by
  obtain ⟨N, M, Q, hQ, hnode, hN1, hqu, hlt⟩ :=
    singleSource_cg_no_higher_rate 2 (by norm_num) 1 zero_lt_one 1 1 one_ne_zero 1
      (by norm_num) 1 zero_lt_one
  refine ⟨1, N, 2, M, Q, 1, 1, hQ, hnode, zero_lt_one, by norm_num, hN1, hqu,
    one_ne_zero, one_ne_zero, ?_⟩
  have hpos : 0 < 1 * M.meshSize ^ (1 : ℝ) * (|(1 : ℝ)| + |(1 : ℝ)|) := by
    have hh := M.meshSize_pos
    positivity
  exact lt_trans hpos hlt

end Papers.arxiv_2605_21794
