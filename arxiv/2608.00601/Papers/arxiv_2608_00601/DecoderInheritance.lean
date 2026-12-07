module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanxiang Lyu, "Symplectic Barnes-Wall GKP
   Codes: Deterministic $O(N \log^2 N)$ Decoding and Logarithmic Rate Scaling", arXiv:2608.00601
   (v1), https://arxiv.org/abs/2608.00601v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2608_00601.CodeDistance

import PaperLib.Computability.Complexity.AsymptoticCostBound

/-!
# Bounded-Distance Decoder Inheritance on the Symplectic Dual Lattice

This module formalizes Theorem 4 (`sbw_gkp_arxiv_merged.tex`, Supplemental Material Appendix B,
lines 627–652) of `arXiv:2608.00601v1`:

1. **Composite Symplectic Dual Decoder (Eq. (S9), line 630)**:
   - Given a primal decoder $D_{\mathrm{BW}} : \mathbb{C}^{2^{m-1}} \to \mathbb{C}^{2^{m-1}}$ for
     the Barnes-Wall lattice $\Lambda_{\mathrm{BW}, m}$, the composite symplectic dual decoder is
     $$D_{\mathrm{SBW}^\perp} :=
       \Omega_{2^m} \circ \Phi^{-1} \circ (c_m Q_m) \circ D_{\mathrm{BW}} \circ
         \left(\frac{1}{c_m} Q_m^\dagger\right) \circ \Phi \circ \Omega_{2^m}^T
       = \Psi_m \circ D_{\mathrm{BW}} \circ \Psi_m^{-1}.$$
2. **Step-by-Step Distance Transformation Chain (Eqs. (S10)–(S14), lines 638–645)**:
   - Canonical `EuclideanSpace` distance bridges (`realDist_eq_dist_toLp`,
     `complexDist_eq_dist_toLp`, `complexDist_triangle`) and pointwise/infimum (`sInf`) distance
     identities:
     $$\begin{aligned}
     \inf_{\lambda \in \Lambda_{\mathrm{SBW}}^\perp} \|\tau - \lambda\|_{\mathbb{R}}
     &= \inf_{u \in \Lambda_{\mathrm{SBW}}^*} \|\tau - \Omega u\|_{\mathbb{R}} \\
     &= \inf_{u \in \Lambda_{\mathrm{SBW}}^*} \|\Omega^T \tau - u\|_{\mathbb{R}} \\
     &= \inf_{v \in \Lambda_{\mathrm{BW}}^*} \|\Phi(\Omega^T \tau) - v\|_{\mathbb{C}} \\
     &= \inf_{x \in \Lambda_{\mathrm{BW}}} \|\Phi(\Omega^T \tau) - c_m Q_m x\|_{\mathbb{C}} \\
     &= c_m \inf_{x \in \Lambda_{\mathrm{BW}}}
       \left\|\frac{1}{c_m} Q_m^\dagger \Phi(\Omega^T \tau) - x\right\|_{\mathbb{C}}.
     \end{aligned}$$
3. **Closest-Vector (CVP) and Bounded-Distance Decoding (BDD) Inheritance**:
   - Exact CVP optimality preservation between $\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$ at
     $\tilde{\tau} = \Psi_m^{-1}(\tau)$ and $\Lambda_{\mathrm{SBW}, m}^\perp$ at $\tau$.
   - Scaled Euclidean BDD radius inheritance: a primal BDD decoder with Euclidean radius
     $\rho_{\mathrm{BW}}$ yields a dual BDD decoder with Euclidean radius
     $\rho_{\mathrm{SBW}^\perp} = c_m \rho_{\mathrm{BW}} = 2^{-(m-1)/2} \rho_{\mathrm{BW}}$.
   - Exact invariance of the normalized BDD decoding radius
     $\bar{\rho} = \rho_{\mathrm{BW}} / \mu(\Lambda_{\mathrm{BW}, m}) =
     \rho_{\mathrm{SBW}^\perp} / \Delta_m$ (in particular $\bar{\rho} = 1/2 = \Delta_m / 2$,
     matching line 326 and Fig. 3(b)), together with a non-vacuity witness
     (`exists_isPrimalBDD_half_primalMinDist`) and direct refutations showing that for $m \ge 2$
     no dual decoder can achieve unscaled radius $> 1/2$ (`not_isDualBDD_of_half_lt`,
     `not_isDualBDD_unscaled_half_primal_minDist`, `not_theorem_decoder_unscaled`).
4. **Sparse Linear Stages and Asymptotic $O(N \log^2 N)$ Runtime Transfer (lines 651–652)**:
   - Explicit 1-sparse / mode-wise coordinate formulas for all six linear maps ($\Omega^T$, $\Phi$,
     $\frac{1}{c_m} Q_m^\dagger$, $c_m Q_m$, $\Phi^{-1}$, $\Omega$), a 7-stage pipeline
     `evalSBWDecoderPipeline` equal to `sbwDualDecoder`, and $O(N \log^2 N)$ complexity transfer
     both in explicit bound form (`sbwDualDecoderPipelineCost_le_nlogSq`,
     `sbwDualDecoderTime_le_nlogSq`) and via `Cslib.CostIsBigO`
     (`costIsBigO_sbwDualDecoderPipelineCost`).

## Main declarations

- `Papers.arxiv_2608_00601.sbwDualDecoder`,
  `Papers.arxiv_2608_00601.sbwDualDecoder_eq_dualForwardTransform_comp`,
  `Papers.arxiv_2608_00601.sbwDualDecoder_mem_sbwSympDualLattice`: composite dual decoder.
- `Papers.arxiv_2608_00601.realDist`, `Papers.arxiv_2608_00601.complexDist`,
  `Papers.arxiv_2608_00601.realDist_eq_dist_toLp`,
  `Papers.arxiv_2608_00601.complexDist_eq_dist_toLp`,
  `Papers.arxiv_2608_00601.complexDist_triangle`,
  `Papers.arxiv_2608_00601.realDist_sub_dualForwardTransform`,
  `Papers.arxiv_2608_00601.sInf_realDist_sbwSympDualLattice_eq_sp1`,
  `Papers.arxiv_2608_00601.sInf_realDist_sbwDualLattice_eq_sp2`,
  `Papers.arxiv_2608_00601.sInf_realDist_sbwDualLattice_eq_sp3`,
  `Papers.arxiv_2608_00601.sInf_complexDist_barnesWallDualLattice_eq_sp4`,
  `Papers.arxiv_2608_00601.sInf_complexDist_barnesWallComplexLattice_eq_sp5`,
  `Papers.arxiv_2608_00601.sInf_realDist_sbwSympDualLattice_chain`: canonical `EuclideanSpace`
  distance bridges and Eqs. (S10)–(S14).
- `Papers.arxiv_2608_00601.IsClosestRealLatticeVector`,
  `Papers.arxiv_2608_00601.IsClosestComplexLatticeVector`,
  `Papers.arxiv_2608_00601.isClosestRealLatticeVector_sbwSympDualLattice_iff`,
  `Papers.arxiv_2608_00601.sbwDualDecoder_isClosestRealLatticeVector`: CVP optimality transfer.
- `Papers.arxiv_2608_00601.IsPrimalBDD`, `Papers.arxiv_2608_00601.IsDualBDD`,
  `Papers.arxiv_2608_00601.sub_mem_barnesWallComplexLattice`,
  `Papers.arxiv_2608_00601.exists_isPrimalBDD_half_primalMinDist`,
  `Papers.arxiv_2608_00601.sbwDualDecoder_isDualBDD_scaled`,
  `Papers.arxiv_2608_00601.sbwDualDecoder_isDualBDD_normalized`,
  `Papers.arxiv_2608_00601.sbwDualDecoder_isDualBDD_half`,
  `Papers.arxiv_2608_00601.not_isDualBDD_of_half_lt`,
  `Papers.arxiv_2608_00601.not_isDualBDD_unscaled_half_primal_minDist`,
  `Papers.arxiv_2608_00601.not_theorem_decoder_unscaled`: Theorem 4 BDD inheritance,
  non-vacuity witness, and unscaled radius refutation.
- `Papers.arxiv_2608_00601.sympFormReal_mulVec_apply`,
  `Papers.arxiv_2608_00601.transpose_sympFormReal_mulVec_apply`,
  `Papers.arxiv_2608_00601.phiInv_apply_zero`, `Papers.arxiv_2608_00601.phiInv_apply_one`,
  `Papers.arxiv_2608_00601.barnesWallDualPerm_mulVec_apply`,
  `Papers.arxiv_2608_00601.scaled_dualUnitaryVec_apply`,
  `Papers.arxiv_2608_00601.inv_scaled_dualUnitaryAdjVec_apply`,
  `Papers.arxiv_2608_00601.evalSBWDecoderPipeline_eq_sbwDualDecoder`,
  `Papers.arxiv_2608_00601.sbwDualDecoderPipelineCost`,
  `Papers.arxiv_2608_00601.sbwDualDecoderPipelineCost_le_nlogSq`,
  `Papers.arxiv_2608_00601.costIsBigO_sbwDualDecoderPipelineCost`,
  `Papers.arxiv_2608_00601.sbwDualDecoderTime`,
  `Papers.arxiv_2608_00601.sbwDualDecoderTime_le_nlogSq`: $O(N \log^2 N)$ complexity transfer.

## Source correspondence

Corresponds to `sbw_gkp_arxiv_merged.tex` (`arXiv:2608.00601v1`),
Supplemental Material Appendix B (Theorem 4, lines 627–652):
- Composite decoder Eq. (S9) (line 630): `sbwDualDecoder`,
  `sbwDualDecoder_eq_dualForwardTransform_comp`.
- Distance transformation chain Eqs. (S10)–(S14) (lines 638–645): `realDist_eq_dist_toLp`,
  `complexDist_eq_dist_toLp`, `complexDist_triangle`, `sInf_realDist_sbwSympDualLattice_eq_sp1`,
  `sInf_realDist_sbwDualLattice_eq_sp2`, `sInf_realDist_sbwDualLattice_eq_sp3`,
  `sInf_complexDist_barnesWallDualLattice_eq_sp4`,
  `sInf_complexDist_barnesWallComplexLattice_eq_sp5`, `sInf_realDist_sbwSympDualLattice_chain`.
- CVP and BDD decoder inheritance (lines 628–633, 647–652):
  `isClosestRealLatticeVector_sbwSympDualLattice_iff`, `sub_mem_barnesWallComplexLattice`,
  `exists_isPrimalBDD_half_primalMinDist`, `sbwDualDecoder_isDualBDD_scaled`,
  `sbwDualDecoder_isDualBDD_normalized`, `sbwDualDecoder_isDualBDD_half`,
  `not_isDualBDD_of_half_lt`, `not_isDualBDD_unscaled_half_primal_minDist`,
  `not_theorem_decoder_unscaled`, `evalSBWDecoderPipeline_eq_sbwDualDecoder`,
  `costIsBigO_sbwDualDecoderPipelineCost`, `sbwDualDecoderTime_le_nlogSq`.

## Formalization notes

In Theorem 4 (lines 632 and 649), the prose states that if $D_{\mathrm{BW}}$ has decoding radius
$\rho$, then $D_{\mathrm{SBW}^\perp}$ has "the same decoding radius $\rho$" because Eqs.
(S10)–(S14) are "strictly distance-preserving". As Equation (S14) (line 643) explicitly shows, the
transformation scales Euclidean distances by $c_m = 2^{-(m-1)/2}$:
$$\|\tau - \Psi_m(x)\|_{\mathbb{R}} =
  c_m \left\|\frac{1}{c_m} Q_m^\dagger \Phi(\Omega_{2^m}^T \tau) - x\right\|_{\mathbb{C}}.$$
Consequently, an unscaled Euclidean decoding radius $\rho_{\mathrm{BW}}$ on $\Lambda_{\mathrm{BW}}$
translates to Euclidean radius $\rho_{\mathrm{SBW}^\perp} = c_m \rho_{\mathrm{BW}}$ on
$\Lambda_{\mathrm{SBW}}^\perp$ (`sbwDualDecoder_isDualBDD_scaled`), while the **normalized**
decoding radius $\bar{\rho} = \rho / \mu(\Lambda)$ (relative to the lattice minimum distance
$\mu(\Lambda_{\mathrm{BW}}) = 2^{(m-1)/2}$ vs. $\Delta_m = 1$, as plotted in Fig. 3(b) and used in
the main text at line 326, $\rho = \Delta / 2 = 1/2$) is strictly invariant
(`sbwDualDecoder_isDualBDD_normalized`). For $m \ge 2$, a primal half-distance BDD decoder
exists (`exists_isPrimalBDD_half_primalMinDist`), while its unscaled primal half-distance radius
$\rho_{\mathrm{BW}} = 2^{(m-1)/2} / 2 > 1/2 = \Delta_m / 2$ exceeds half the dual minimum distance,
so no single-valued dual decoder—and in particular not `sbwDualDecoder`—can satisfy unscaled BDD at
radius $\rho_{\mathrm{BW}}$ (`not_isDualBDD_of_half_lt`,
`not_isDualBDD_unscaled_half_primal_minDist`, `not_theorem_decoder_unscaled`).

For the asymptotic complexity claim (lines 632, 651–652), we prove 1-sparse coordinate formulas for
all six linear maps in `sbwDualDecoder`, connect them to a 7-stage oracle pipeline
`evalSBWDecoderPipeline` equal to `sbwDualDecoder`, and establish both finite-$N$ operation-count
bounds and `Cslib.CostIsBigO` complexity transfer relative to an oracle operation count `t_BW` for
the unspecified primal decoder $D_{\mathrm{BW}}$.
-/

public section

namespace Papers.arxiv_2608_00601

open Matrix Complex
open scoped ComplexConjugate

/-! ## 1. Composite Symplectic Dual Decoder $D_{\mathrm{SBW}^\perp}$ -/

/-- The composite symplectic dual decoder $D_{\mathrm{SBW}^\perp}$ at recursion depth $n = m - 1$
(Theorem 4, Eq. (S9), line 630):
$$D_{\mathrm{SBW}^\perp}(\tau) :=
  \Omega_{2^m}\!\left(\Phi^{-1}\!\left(c_m Q_m\!\left(
    D_{\mathrm{BW}}\!\left(\frac{1}{c_m} Q_m^\dagger\!\left(\Phi(\Omega_{2^m}^T \tau)\right)\right)
  \right)\right)\right).$$ -/
noncomputable def sbwDualDecoder (n : ℕ)
    (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)) (τ : PhaseIdx n → ℝ) : PhaseIdx n → ℝ :=
  sympFormReal n *ᵥ
    phiInv n
      ((dualScaleFactor n : ℂ) •
        dualUnitaryVec n
          (D_BW
            (((dualScaleFactor n)⁻¹ : ℂ) •
              dualUnitaryAdjVec n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ)))))

/-- Definitional unfolding of `sbwDualDecoder`. -/
theorem sbwDualDecoder_def (n : ℕ)
    (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)) (τ : PhaseIdx n → ℝ) :
    sbwDualDecoder n D_BW τ =
      sympFormReal n *ᵥ
        phiInv n
          ((dualScaleFactor n : ℂ) •
            dualUnitaryVec n
              (D_BW
                (((dualScaleFactor n)⁻¹ : ℂ) •
                  dualUnitaryAdjVec n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ))))) := by rfl

/-- Factorization of `sbwDualDecoder` in terms of `dualForwardTransform` ($\Psi_m$) and
`dualInverseTransform` ($\Psi_m^{-1}$):
$$D_{\mathrm{SBW}^\perp}(\tau) = \Psi_m(D_{\mathrm{BW}}(\Psi_m^{-1}(\tau))).$$ -/
theorem sbwDualDecoder_eq_dualForwardTransform_comp (n : ℕ)
    (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)) (τ : PhaseIdx n → ℝ) :
    sbwDualDecoder n D_BW τ =
      dualForwardTransform n (D_BW (dualInverseTransform n τ)) := by
  rw [sbwDualDecoder_def, dualForwardTransform_def, dualInverseTransform_def]

/-- If the primal decoder $D_{\mathrm{BW}}$ maps every target vector into the complex Barnes-Wall
lattice $\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$, then $D_{\mathrm{SBW}^\perp}$ maps every target
vector into the symplectic dual lattice $\Lambda_{\mathrm{SBW}, m}^\perp$. -/
theorem sbwDualDecoder_mem_sbwSympDualLattice (n : ℕ)
    {D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)}
    (hD : ∀ w : ModeIdx n → ℂ, D_BW w ∈ barnesWallComplexLattice n)
    (τ : PhaseIdx n → ℝ) :
    sbwDualDecoder n D_BW τ ∈ sbwSympDualLattice n := by
  rw [sbwDualDecoder_eq_dualForwardTransform_comp,
    sbwSympDualLattice_eq_image_dualForwardTransform]
  exact ⟨D_BW (dualInverseTransform n τ), hD _, rfl⟩

/-! ## 2. Step-by-Step Distance Transformation Chain (Eqs. (S10)–(S14)) -/

/-- Nonnegativity of `realNormSq`. -/
theorem realNormSq_nonneg (n : ℕ) (x : PhaseIdx n → ℝ) : 0 ≤ realNormSq n x := by
  rw [realNormSq_def]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

/-- Nonnegativity of `complexNormSq`. -/
theorem complexNormSq_nonneg (n : ℕ) (u : ModeIdx n → ℂ) : 0 ≤ complexNormSq n u := by
  rw [complexNormSq_def]
  exact Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (u j)

/-- Euclidean distance $\|\mathbf{x} - \mathbf{y}\|_{\mathbb{R}}$ on $\mathbb{R}^{2^m}$. -/
noncomputable def realDist (n : ℕ) (x y : PhaseIdx n → ℝ) : ℝ :=
  Real.sqrt (realNormSq n (x - y))

/-- Definitional unfolding of `realDist`. -/
theorem realDist_def (n : ℕ) (x y : PhaseIdx n → ℝ) :
    realDist n x y = Real.sqrt (realNormSq n (x - y)) := by rfl

/-- Euclidean distance $\|\mathbf{u} - \mathbf{v}\|_{\mathbb{C}}$ on $\mathbb{C}^{2^{m-1}}$. -/
noncomputable def complexDist (n : ℕ) (u v : ModeIdx n → ℂ) : ℝ :=
  Real.sqrt (complexNormSq n (u - v))

/-- Definitional unfolding of `complexDist`. -/
theorem complexDist_def (n : ℕ) (u v : ModeIdx n → ℂ) :
    complexDist n u v = Real.sqrt (complexNormSq n (u - v)) := by rfl

/-- Nonnegativity of `realDist`. -/
theorem realDist_nonneg (n : ℕ) (x y : PhaseIdx n → ℝ) : 0 ≤ realDist n x y :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `complexDist`. -/
theorem complexDist_nonneg (n : ℕ) (u v : ModeIdx n → ℂ) : 0 ≤ complexDist n u v :=
  Real.sqrt_nonneg _

/-- Vanishing of `realDist n x x`. -/
@[simp]
theorem realDist_self (n : ℕ) (x : PhaseIdx n → ℝ) : realDist n x x = 0 := by
  simp [realDist_def, realNormSq_def]

/-- Vanishing of `complexDist n u u`. -/
@[simp]
theorem complexDist_self (n : ℕ) (u : ModeIdx n → ℂ) : complexDist n u u = 0 := by
  simp [complexDist_def, complexNormSq_def]

/-- Symmetry of `realDist`: $\|\mathbf{x} - \mathbf{y}\|_{\mathbb{R}} =
\|\mathbf{y} - \mathbf{x}\|_{\mathbb{R}}$. -/
theorem realDist_comm (n : ℕ) (x y : PhaseIdx n → ℝ) :
    realDist n x y = realDist n y x := by
  rw [realDist_def, realDist_def]
  congr 1
  simp only [realNormSq_def, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `realNormSq n x = 0` if and only if `x = 0`. -/
@[simp]
theorem realNormSq_eq_zero_iff (n : ℕ) (x : PhaseIdx n → ℝ) :
    realNormSq n x = 0 ↔ x = 0 := by
  rw [realNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
  simp [funext_iff]

/-- `realDist n x y = 0` if and only if `x = y`. -/
@[simp]
theorem realDist_eq_zero_iff (n : ℕ) (x y : PhaseIdx n → ℝ) :
    realDist n x y = 0 ↔ x = y := by
  rw [realDist_def, Real.sqrt_eq_zero (realNormSq_nonneg n (x - y)),
    realNormSq_eq_zero_iff, sub_eq_zero]

/-- Canonical `EuclideanSpace` distance bridge for `realDist`:
`realDist n x y` equals the metric distance between `WithLp.toLp 2 x` and `WithLp.toLp 2 y`
in `EuclideanSpace ℝ (PhaseIdx n)`. -/
theorem realDist_eq_dist_toLp (n : ℕ) (x y : PhaseIdx n → ℝ) :
    realDist n x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [realDist_def, EuclideanSpace.dist_eq, realNormSq_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Real.dist_eq, sq_abs, Pi.sub_apply]

/-- Canonical `EuclideanSpace` distance bridge for `complexDist`:
`complexDist n u v` equals the metric distance between `WithLp.toLp 2 u` and `WithLp.toLp 2 v`
in `EuclideanSpace ℂ (ModeIdx n)`. -/
theorem complexDist_eq_dist_toLp (n : ℕ) (u v : ModeIdx n → ℂ) :
    complexDist n u v = dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [complexDist_def, EuclideanSpace.dist_eq, complexNormSq_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Complex.dist_eq, Complex.sq_norm, Pi.sub_apply]

/-- Triangle inequality for `complexDist`, inherited from `EuclideanSpace ℂ (ModeIdx n)`. -/
theorem complexDist_triangle (n : ℕ) (u v w : ModeIdx n → ℂ) :
    complexDist n u w ≤ complexDist n u v + complexDist n v w := by
  rw [complexDist_eq_dist_toLp, complexDist_eq_dist_toLp, complexDist_eq_dist_toLp]
  exact dist_triangle (WithLp.toLp 2 u) (WithLp.toLp 2 v) (WithLp.toLp 2 w)

/-- Subtraction preservation of `phiMap`. -/
theorem phiMap_sub (n : ℕ) (x y : PhaseIdx n → ℝ) :
    phiMap n (x - y) = phiMap n x - phiMap n y := by
  rw [← phiLinearEquiv_apply, ← phiLinearEquiv_apply, ← phiLinearEquiv_apply]
  exact (phiLinearEquiv n).map_sub x y

/-- Pointwise Step (S11) (line 640):
$\|\tau - \Omega_{2^m} u\|_{\mathbb{R}} = \|\Omega_{2^m}^T \tau - u\|_{\mathbb{R}}$ via
$\Omega_{2^m}^T \Omega_{2^m} = I_{2^m}$. -/
theorem realDist_sympFormReal_mulVec (n : ℕ) (τ u : PhaseIdx n → ℝ) :
    realDist n τ (sympFormReal n *ᵥ u) =
      realDist n ((sympFormReal n)ᵀ *ᵥ τ) u := by
  rw [realDist_def, realDist_def, ← realNormSq_transpose_sympFormReal_mulVec n
    (τ - sympFormReal n *ᵥ u), mulVec_sub, mulVec_mulVec,
    transpose_sympFormReal_mul_self, one_mulVec]

/-- Pointwise Step (S12) (line 641):
$\|a - b\|_{\mathbb{R}} = \|\Phi(a) - \Phi(b)\|_{\mathbb{C}}$ via the isometry of $\Phi$
(Lemma 1). -/
theorem realDist_eq_complexDist_phiMap (n : ℕ) (a b : PhaseIdx n → ℝ) :
    realDist n a b = complexDist n (phiMap n a) (phiMap n b) := by
  rw [realDist_def, complexDist_def, ← phiMap_sub, complexNormSq_phiMap_eq_realNormSq]

/-- Pointwise Step (S14) (line 643):
$$\|\tilde{v} - c_m Q_m x\|_{\mathbb{C}} =
  c_m \left\|\frac{1}{c_m} Q_m^\dagger \tilde{v} - x\right\|_{\mathbb{C}}$$
via the unitarity of $Q_m$ ($Q_m^\dagger Q_m = I_{2^{m-1}}$) and $c_m > 0$. -/
theorem complexDist_scaled_dualUnitaryVec (n : ℕ) (v x : ModeIdx n → ℂ) :
    complexDist n v ((dualScaleFactor n : ℂ) • dualUnitaryVec n x) =
      dualScaleFactor n *
        complexDist n (((dualScaleFactor n)⁻¹ : ℂ) • dualUnitaryAdjVec n v) x := by
  have hc_pos : 0 ≤ dualScaleFactor n := (dualScaleFactor_pos n).le
  have hc_cancel : (dualScaleFactor n : ℂ) * ((dualScaleFactor n)⁻¹ : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ (dualScaleFactor_ne_zero n)
  have hsmul_norm : ∀ (r : ℝ) (w : ModeIdx n → ℂ),
      complexNormSq n ((r : ℂ) • w) = r ^ 2 * complexNormSq n w := by
    intro r w
    simp [complexNormSq_def, Complex.normSq_ofReal, sq, Finset.mul_sum]
  have hrew : v - (dualScaleFactor n : ℂ) • dualUnitaryVec n x =
      (dualScaleFactor n : ℂ) •
        (dualUnitaryVec n
          ((((dualScaleFactor n)⁻¹ : ℂ) • dualUnitaryAdjVec n v) - x)) := by
    have hsub : ∀ a b : ModeIdx n → ℂ,
        dualUnitaryVec n (a - b) = dualUnitaryVec n a - dualUnitaryVec n b := by
      intro a b
      simp [dualUnitaryVec_def, mulVec_sub, smul_sub]
    have hsmul : ∀ (c : ℂ) (w : ModeIdx n → ℂ),
        dualUnitaryVec n (c • w) = c • dualUnitaryVec n w := by
      intro c w
      rw [dualUnitaryVec_def, dualUnitaryVec_def, mulVec_smul, smul_comm]
    rw [hsub, hsmul, dualUnitaryVec_dualUnitaryAdjVec, smul_sub, smul_smul,
      hc_cancel, one_smul]
  rw [complexDist_def, complexDist_def, hrew, hsmul_norm,
    complexNormSq_dualUnitaryVec, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos]

/-- **Combined Pointwise Distance Scaling Identity (Eqs. (S10)–(S14), lines 638–644)**:
for any target $\tau \in \mathbb{R}^{2^m}$ and primal vector $x \in \mathbb{C}^{2^{m-1}}$,
$$\|\tau - \Psi_m(x)\|_{\mathbb{R}} = c_m \|\Psi_m^{-1}(\tau) - x\|_{\mathbb{C}}.$$ -/
theorem realDist_sub_dualForwardTransform (n : ℕ)
    (τ : PhaseIdx n → ℝ) (x : ModeIdx n → ℂ) :
    realDist n τ (dualForwardTransform n x) =
      dualScaleFactor n * complexDist n (dualInverseTransform n τ) x := by
  rw [dualForwardTransform_def, realDist_sympFormReal_mulVec,
    realDist_eq_complexDist_phiMap, phiMap_phiInv,
    complexDist_scaled_dualUnitaryVec, dualInverseTransform_def]

/-- Step (S10) (line 639):
$$\inf_{\lambda \in \Lambda_{\mathrm{SBW}}^\perp} \|\tau - \lambda\|_{\mathbb{R}} =
  \inf_{u \in \Lambda_{\mathrm{SBW}}^*} \|\tau - \Omega_{2^m} u\|_{\mathbb{R}}.$$ -/
theorem sInf_realDist_sbwSympDualLattice_eq_sp1 (n : ℕ) (τ : PhaseIdx n → ℝ) :
    sInf ((fun lam ↦ realDist n τ lam) '' sbwSympDualLattice n) =
      sInf ((fun u ↦ realDist n τ (sympFormReal n *ᵥ u)) '' sbwDualLattice n) := by
  rw [sbwSympDualLattice_def, Set.image_image]

/-- Step (S11) (line 640):
$$\inf_{u \in \Lambda_{\mathrm{SBW}}^*} \|\tau - \Omega_{2^m} u\|_{\mathbb{R}} =
  \inf_{u \in \Lambda_{\mathrm{SBW}}^*} \|\Omega_{2^m}^T \tau - u\|_{\mathbb{R}}.$$ -/
theorem sInf_realDist_sbwDualLattice_eq_sp2 (n : ℕ) (τ : PhaseIdx n → ℝ) :
    sInf ((fun u ↦ realDist n τ (sympFormReal n *ᵥ u)) '' sbwDualLattice n) =
      sInf ((fun u ↦ realDist n ((sympFormReal n)ᵀ *ᵥ τ) u) '' sbwDualLattice n) := by
  congr 1
  ext r
  simp [realDist_sympFormReal_mulVec]

/-- Step (S12) (line 641):
$$\inf_{u \in \Lambda_{\mathrm{SBW}}^*} \|\Omega_{2^m}^T \tau - u\|_{\mathbb{R}} =
  \inf_{v \in \Lambda_{\mathrm{BW}}^*} \|\Phi(\Omega_{2^m}^T \tau) - v\|_{\mathbb{C}}.$$ -/
theorem sInf_realDist_sbwDualLattice_eq_sp3 (n : ℕ) (τ : PhaseIdx n → ℝ) :
    sInf ((fun u ↦ realDist n ((sympFormReal n)ᵀ *ᵥ τ) u) '' sbwDualLattice n) =
      sInf ((fun v ↦ complexDist n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ)) v) ''
        barnesWallDualLattice n) := by
  rw [← image_phiMap_sbwDualLattice_eq_barnesWallDualLattice, Set.image_image]
  congr 1
  ext r
  simp [realDist_eq_complexDist_phiMap]

/-- Step (S13) (line 642):
$$\inf_{v \in \Lambda_{\mathrm{BW}}^*} \|\Phi(\Omega_{2^m}^T \tau) - v\|_{\mathbb{C}} =
  \inf_{x \in \Lambda_{\mathrm{BW}}}
    \|\Phi(\Omega_{2^m}^T \tau) - c_m Q_m x\|_{\mathbb{C}}.$$ -/
theorem sInf_complexDist_barnesWallDualLattice_eq_sp4 (n : ℕ) (τ : PhaseIdx n → ℝ) :
    sInf ((fun v ↦ complexDist n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ)) v) ''
        barnesWallDualLattice n) =
      sInf ((fun x ↦ complexDist n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ))
          ((dualScaleFactor n : ℂ) • dualUnitaryVec n x)) ''
        barnesWallComplexLattice n) := by
  rw [barnesWallDualLattice_eq_scaled_unitary_image, Set.image_image]

/-- Step (S14) (line 643):
$$\inf_{x \in \Lambda_{\mathrm{BW}}}
    \|\Phi(\Omega_{2^m}^T \tau) - c_m Q_m x\|_{\mathbb{C}} =
  c_m \inf_{x \in \Lambda_{\mathrm{BW}}}
    \left\|\frac{1}{c_m} Q_m^\dagger \Phi(\Omega_{2^m}^T \tau) - x\right\|_{\mathbb{C}}.$$ -/
theorem sInf_complexDist_barnesWallComplexLattice_eq_sp5 (n : ℕ) (τ : PhaseIdx n → ℝ) :
    sInf ((fun x ↦ complexDist n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ))
          ((dualScaleFactor n : ℂ) • dualUnitaryVec n x)) ''
        barnesWallComplexLattice n) =
      dualScaleFactor n *
        sInf ((fun x ↦ complexDist n (dualInverseTransform n τ) x) ''
          barnesWallComplexLattice n) := by
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (dualScaleFactor_pos n).le,
    ← Set.image_smul, Set.image_image]
  congr 1
  refine Set.image_congr fun x _ ↦ ?_
  rw [dualInverseTransform_def, smul_eq_mul]
  exact complexDist_scaled_dualUnitaryVec n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ)) x

/-- **Complete Distance Infimum Chain (Theorem 4 proof, Eqs. (S10)–(S14), lines 638–644)**:
$$\inf_{\lambda \in \Lambda_{\mathrm{SBW}}^\perp} \|\tau - \lambda\|_{\mathbb{R}} =
  c_m \inf_{x \in \Lambda_{\mathrm{BW}}}
    \left\|\frac{1}{c_m} Q_m^\dagger \Phi(\Omega_{2^m}^T \tau) - x\right\|_{\mathbb{C}}.$$ -/
theorem sInf_realDist_sbwSympDualLattice_chain (n : ℕ) (τ : PhaseIdx n → ℝ) :
    sInf ((fun lam ↦ realDist n τ lam) '' sbwSympDualLattice n) =
      dualScaleFactor n *
        sInf ((fun x ↦ complexDist n (dualInverseTransform n τ) x) ''
          barnesWallComplexLattice n) := by
  rw [sInf_realDist_sbwSympDualLattice_eq_sp1,
    sInf_realDist_sbwDualLattice_eq_sp2,
    sInf_realDist_sbwDualLattice_eq_sp3,
    sInf_complexDist_barnesWallDualLattice_eq_sp4,
    sInf_complexDist_barnesWallComplexLattice_eq_sp5]

/-! ## 3. Closest-Vector (CVP) Optimality Inheritance -/

/-- Predicate asserting that $\hat{\lambda} \in L$ is a closest lattice vector in a real lattice
$L \subseteq \mathbb{R}^{2^m}$ to a target vector $\tau \in \mathbb{R}^{2^m}$
(Theorem 4 proof, line 636). -/
def IsClosestRealLatticeVector (n : ℕ) (L : Set (PhaseIdx n → ℝ))
    (τ lamHat : PhaseIdx n → ℝ) : Prop :=
  lamHat ∈ L ∧ ∀ lam ∈ L, realDist n τ lamHat ≤ realDist n τ lam

/-- Characterization of `IsClosestRealLatticeVector`. -/
theorem IsClosestRealLatticeVector_iff (n : ℕ) (L : Set (PhaseIdx n → ℝ))
    (τ lamHat : PhaseIdx n → ℝ) :
    IsClosestRealLatticeVector n L τ lamHat ↔
      lamHat ∈ L ∧ ∀ lam ∈ L, realDist n τ lamHat ≤ realDist n τ lam :=
  Iff.rfl

/-- Predicate asserting that $\hat{x} \in L$ is a closest lattice vector in a complex lattice
$L \subseteq \mathbb{C}^{2^{m-1}}$ to a target vector $\tilde{\tau} \in \mathbb{C}^{2^{m-1}}$
(Theorem 4 proof, line 647). -/
def IsClosestComplexLatticeVector (n : ℕ) (L : Set (ModeIdx n → ℂ))
    (τTilde xHat : ModeIdx n → ℂ) : Prop :=
  xHat ∈ L ∧ ∀ x ∈ L, complexDist n τTilde xHat ≤ complexDist n τTilde x

/-- Characterization of `IsClosestComplexLatticeVector`. -/
theorem IsClosestComplexLatticeVector_iff (n : ℕ) (L : Set (ModeIdx n → ℂ))
    (τTilde xHat : ModeIdx n → ℂ) :
    IsClosestComplexLatticeVector n L τTilde xHat ↔
      xHat ∈ L ∧ ∀ x ∈ L, complexDist n τTilde xHat ≤ complexDist n τTilde x :=
  Iff.rfl

/-- **CVP Optimality Equivalence (Theorem 4 proof, lines 636–649)**: for any target
$\tau \in \mathbb{R}^{2^m}$ and primal vector $\hat{x} \in \mathbb{C}^{2^{m-1}}$, the transformed
point $\hat{\lambda} = \Psi_m(\hat{x})$ minimizes Euclidean distance to $\tau$ over
$\Lambda_{\mathrm{SBW}, m}^\perp$ if and only if $\hat{x}$ minimizes Euclidean distance to
$\tilde{\tau} = \Psi_m^{-1}(\tau)$ over $\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$. -/
theorem isClosestRealLatticeVector_sbwSympDualLattice_iff (n : ℕ)
    (τ : PhaseIdx n → ℝ) (xHat : ModeIdx n → ℂ) :
    IsClosestRealLatticeVector n (sbwSympDualLattice n) τ (dualForwardTransform n xHat) ↔
      IsClosestComplexLatticeVector n (barnesWallComplexLattice n)
        (dualInverseTransform n τ) xHat := by
  have hle_iff : ∀ a b : ℝ,
      dualScaleFactor n * a ≤ dualScaleFactor n * b ↔ a ≤ b :=
    fun a b ↦ mul_le_mul_iff_right₀ (dualScaleFactor_pos n)
  have hmem_iff : dualForwardTransform n xHat ∈ sbwSympDualLattice n ↔
      xHat ∈ barnesWallComplexLattice n := by
    rw [sbwSympDualLattice_eq_image_dualForwardTransform]
    constructor
    · rintro ⟨x, hx, heq⟩
      have hx_eq : x = xHat := by
        have hinv := congrArg (dualInverseTransform n) heq
        rwa [dualInverseTransform_dualForwardTransform,
          dualInverseTransform_dualForwardTransform] at hinv
      exact hx_eq ▸ hx
    · intro hx
      exact ⟨xHat, hx, rfl⟩
  simp only [IsClosestRealLatticeVector_iff, IsClosestComplexLatticeVector_iff, hmem_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [sbwSympDualLattice_eq_image_dualForwardTransform]
  constructor
  · intro h x hx
    have h1 := h (dualForwardTransform n x) ⟨x, hx, rfl⟩
    rwa [realDist_sub_dualForwardTransform, realDist_sub_dualForwardTransform, hle_iff] at h1
  · rintro h _ ⟨x, hx, rfl⟩
    rw [realDist_sub_dualForwardTransform, realDist_sub_dualForwardTransform, hle_iff]
    exact h x hx

/-- If $D_{\mathrm{BW}}$ is an exact closest-vector (CVP) decoder for
$\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$, then $D_{\mathrm{SBW}^\perp}$ is an exact closest-vector
(CVP) decoder for $\Lambda_{\mathrm{SBW}, m}^\perp$ (Theorem 4 proof, lines 647–649). -/
theorem sbwDualDecoder_isClosestRealLatticeVector (n : ℕ)
    {D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)}
    (hCVP : ∀ τTilde : ModeIdx n → ℂ,
      IsClosestComplexLatticeVector n (barnesWallComplexLattice n) τTilde (D_BW τTilde))
    (τ : PhaseIdx n → ℝ) :
    IsClosestRealLatticeVector n (sbwSympDualLattice n) τ (sbwDualDecoder n D_BW τ) := by
  rw [sbwDualDecoder_eq_dualForwardTransform_comp,
    isClosestRealLatticeVector_sbwSympDualLattice_iff]
  exact hCVP (dualInverseTransform n τ)

/-! ## 4. Theorem 4: Bounded-Distance Decoding Inheritance and Radius Scaling -/

/-- Predicate asserting that $D_{\mathrm{BW}}$ is a bounded-distance decoder for the primal complex
Barnes-Wall lattice $\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$ with Euclidean decoding radius $\rho$:
whenever a target $\tilde{\tau} \in \mathbb{C}^{2^{m-1}}$ lies within distance $< \rho$ of a
lattice point $x \in \Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$, the decoder recovers
$D_{\mathrm{BW}}(\tilde{\tau}) = x$ (Theorem 4, line 628). -/
def IsPrimalBDD (n : ℕ) (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)) (ρ : ℝ) : Prop :=
  ∀ x ∈ barnesWallComplexLattice n, ∀ τTilde : ModeIdx n → ℂ,
    complexDist n τTilde x < ρ → D_BW τTilde = x

/-- Characterization of `IsPrimalBDD`. -/
theorem IsPrimalBDD_iff (n : ℕ) (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)) (ρ : ℝ) :
    IsPrimalBDD n D_BW ρ ↔
      ∀ x ∈ barnesWallComplexLattice n, ∀ τTilde : ModeIdx n → ℂ,
        complexDist n τTilde x < ρ → D_BW τTilde = x :=
  Iff.rfl

/-- Predicate asserting that $D_{\mathrm{dual}}$ is a bounded-distance decoder for the symplectic
dual lattice $\Lambda_{\mathrm{SBW}, m}^\perp$ with Euclidean decoding radius
$\rho_{\mathrm{dual}}$: whenever a target $\tau \in \mathbb{R}^{2^m}$ lies within distance
$< \rho_{\mathrm{dual}}$ of a dual lattice point $\lambda \in \Lambda_{\mathrm{SBW}, m}^\perp$, the
decoder recovers $D_{\mathrm{dual}}(\tau) = \lambda$ (Theorem 4,
line 632). -/
def IsDualBDD (n : ℕ) (D_dual : (PhaseIdx n → ℝ) → (PhaseIdx n → ℝ)) (ρ_dual : ℝ) : Prop :=
  ∀ lam ∈ sbwSympDualLattice n, ∀ τ : PhaseIdx n → ℝ,
    realDist n τ lam < ρ_dual → D_dual τ = lam

/-- Characterization of `IsDualBDD`. -/
theorem IsDualBDD_iff (n : ℕ) (D_dual : (PhaseIdx n → ℝ) → (PhaseIdx n → ℝ)) (ρ_dual : ℝ) :
    IsDualBDD n D_dual ρ_dual ↔
      ∀ lam ∈ sbwSympDualLattice n, ∀ τ : PhaseIdx n → ℝ,
        realDist n τ lam < ρ_dual → D_dual τ = lam :=
  Iff.rfl

/-- **Theorem 4 (Scaled Euclidean BDD Inheritance, Eqs. (S9)–(S14),
lines 627–650)**: if $D_{\mathrm{BW}}$ is a bounded-distance decoder for $\Lambda_{\mathrm{BW}, m}$
with Euclidean decoding radius $\rho$, then the composite decoder $D_{\mathrm{SBW}^\perp}$
(`sbwDualDecoder n D_BW`) is a bounded-distance decoder for the symplectic dual lattice
$\Lambda_{\mathrm{SBW}, m}^\perp$ with scaled Euclidean decoding radius
$c_m \rho = 2^{-(m-1)/2} \rho$. -/
theorem sbwDualDecoder_isDualBDD_scaled (n : ℕ)
    {D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)} {ρ : ℝ}
    (hBDD : IsPrimalBDD n D_BW ρ) :
    IsDualBDD n (sbwDualDecoder n D_BW) (dualScaleFactor n * ρ) := by
  intro lam hlam τ hdist
  rw [sbwSympDualLattice_eq_image_dualForwardTransform] at hlam
  rcases hlam with ⟨x, hx, rfl⟩
  rw [realDist_sub_dualForwardTransform,
    mul_lt_mul_iff_right₀ (dualScaleFactor_pos n)] at hdist
  rw [sbwDualDecoder_eq_dualForwardTransform_comp,
    hBDD x hx (dualInverseTransform n τ) hdist]

/-- At recursion level $m = 1$ ($n = 0$, $N = 1$ mode), the scaling factor is $c_1 = 1$, so the
unscaled Euclidean decoding radius $\rho$ is literally invariant between $D_{\mathrm{BW}}$ and
$D_{\mathrm{SBW}^\perp}$. -/
theorem sbwDualDecoder_isDualBDD_zero
    {D_BW : (ModeIdx 0 → ℂ) → (ModeIdx 0 → ℂ)} {ρ : ℝ}
    (hBDD : IsPrimalBDD 0 D_BW ρ) :
    IsDualBDD 0 (sbwDualDecoder 0 D_BW) ρ := by
  have h := sbwDualDecoder_isDualBDD_scaled 0 hBDD
  simpa [dualScaleFactor_def] using h

/-- Minimum Euclidean distance $\mu(\Lambda_{\mathrm{BW}, m}) = (\sqrt{2})^{m-1} = 2^{(m-1)/2}$ of
the primal Barnes-Wall lattice $\Lambda_{\mathrm{BW}, m}$ at recursion depth $n = m - 1$
(Remark 1, line 618). -/
noncomputable def primalMinDist (n : ℕ) : ℝ :=
  Real.sqrt 2 ^ n

/-- Definitional unfolding of `primalMinDist`. -/
theorem primalMinDist_def (n : ℕ) : primalMinDist n = Real.sqrt 2 ^ n := by rfl

/-- Exact reciprocal relationship $c_m \cdot \mu(\Lambda_{\mathrm{BW}, m}) = 1$ between the dual
scaling factor $c_m = 2^{-(m-1)/2}$ and the primal minimum distance
$\mu(\Lambda_{\mathrm{BW}, m}) = 2^{(m-1)/2}$ (Remark 1, Eq. (S8), line 622). -/
@[simp]
theorem dualScaleFactor_mul_primalMinDist (n : ℕ) :
    dualScaleFactor n * primalMinDist n = 1 := by
  rw [dualScaleFactor_def, primalMinDist_def, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero n (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')]

/-- **Theorem 4 (Normalized BDD Decoding Radius Invariance, line 632;
Fig. 3(b), line 371)**: if $D_{\mathrm{BW}}$ is a bounded-distance decoder for
$\Lambda_{\mathrm{BW}, m}$ with normalized decoding radius $\bar{\rho}$ (i.e., Euclidean radius
$\rho_{\mathrm{BW}} = \bar{\rho} \cdot \mu(\Lambda_{\mathrm{BW}, m})$), then
$D_{\mathrm{SBW}^\perp}$ is a bounded-distance decoder for $\Lambda_{\mathrm{SBW}, m}^\perp$ with
the **exact same** normalized (and Euclidean, since $\Delta_m = 1$) decoding radius $\bar{\rho}$. -/
theorem sbwDualDecoder_isDualBDD_normalized (n : ℕ)
    {D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)} {ρBar : ℝ}
    (hBDD : IsPrimalBDD n D_BW (ρBar * primalMinDist n)) :
    IsDualBDD n (sbwDualDecoder n D_BW) ρBar := by
  have h := sbwDualDecoder_isDualBDD_scaled n hBDD
  have hrad : dualScaleFactor n * (ρBar * primalMinDist n) = ρBar := by
    calc dualScaleFactor n * (ρBar * primalMinDist n)
        = ρBar * (dualScaleFactor n * primalMinDist n) := by ring
      _ = ρBar := by rw [dualScaleFactor_mul_primalMinDist, mul_one]
  rwa [hrad] at h

/-- The complex Barnes-Wall lattice $\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$ is closed under
subtraction. -/
theorem sub_mem_barnesWallComplexLattice {n : ℕ} {u v : ModeIdx n → ℂ}
    (hu : u ∈ barnesWallComplexLattice n) (hv : v ∈ barnesWallComplexLattice n) :
    u - v ∈ barnesWallComplexLattice n := by
  rw [barnesWallComplexLattice_def, Set.mem_ofPred_eq] at hu hv ⊢
  rcases hu with ⟨w₁, rfl⟩
  rcases hv with ⟨w₂, rfl⟩
  refine ⟨w₁ - w₂, ?_⟩
  have hcast : (fun j : ModeIdx n ↦ ((w₁ - w₂) j : ℂ)) =
      (fun j ↦ (w₁ j : ℂ)) - fun j ↦ (w₂ j : ℂ) := by
    funext j
    simp [Pi.sub_apply]
  rw [hcast, mulVec_sub]

/-- Unconditional non-vacuity witness for `IsPrimalBDD`: at every recursion level $m \ge 1$
($n = m - 1$), there exists a primal bounded-distance decoder $D_{\mathrm{BW}}$ for
$\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$ with Euclidean decoding radius
$\rho_{\mathrm{BW}} = \frac{1}{2} \mu(\Lambda_{\mathrm{BW}, m}) = (\sqrt{2})^n / 2$. -/
theorem exists_isPrimalBDD_half_primalMinDist (n : ℕ) :
    ∃ D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ),
      IsPrimalBDD n D_BW ((1 / 2 : ℝ) * primalMinDist n) := by
  classical
  let r : ℝ := (1 / 2 : ℝ) * primalMinDist n
  let D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ) := fun τTilde ↦
    if h : ∃ y ∈ barnesWallComplexLattice n, complexDist n τTilde y < r then
      Classical.choose h
    else 0
  refine ⟨D_BW, fun x hx τTilde hτ ↦ ?_⟩
  have hex : ∃ y ∈ barnesWallComplexLattice n, complexDist n τTilde y < r := ⟨x, hx, hτ⟩
  dsimp only [D_BW]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set y : ModeIdx n → ℂ := Classical.choose hex
  have hy_mem : y ∈ barnesWallComplexLattice n := (Classical.choose_spec hex).1
  have hy_dist : complexDist n τTilde y < r := (Classical.choose_spec hex).2
  have hy_comm : complexDist n y τTilde = complexDist n τTilde y := by
    rw [complexDist_eq_dist_toLp, complexDist_eq_dist_toLp, dist_comm]
  have hdist_yx : complexDist n y x < primalMinDist n := by
    have htri := complexDist_triangle n y τTilde x
    rw [hy_comm] at htri
    have hadd : r + r = primalMinDist n := by
      dsimp only [r]
      ring
    linarith
  have hnorm_lt : complexNormSq n (y - x) < (2 : ℝ) ^ n := by
    have hnonneg : 0 ≤ complexDist n y x := complexDist_nonneg n y x
    have hsq : complexDist n y x ^ 2 < primalMinDist n ^ 2 := by
      nlinarith
    have hcd : complexDist n y x ^ 2 = complexNormSq n (y - x) := by
      rw [complexDist_def, Real.sq_sqrt (complexNormSq_nonneg n (y - x))]
    have hpm : primalMinDist n ^ 2 = (2 : ℝ) ^ n := by
      rw [primalMinDist, ← pow_mul, pow_mul', Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hsub_zero : y - x = 0 := by
    by_contra hne
    have hge := two_pow_le_complexNormSq_of_mem_barnesWallComplexLattice n
      (sub_mem_barnesWallComplexLattice hy_mem hx) hne
    linarith
  exact sub_eq_zero.mp hsub_zero

/-- **Half-Distance BDD Inheritance ($\rho = \Delta / 2 = 1 / 2$, line 326, Fig. 3(b))**: if
$D_{\mathrm{BW}}$ decodes up to half the primal minimum distance
$\mu(\Lambda_{\mathrm{BW}, m}) / 2$, then $D_{\mathrm{SBW}^\perp}$ decodes up to half the constant
GKP code distance $\Delta_m / 2 = 1 / 2$ for every recursion level $m \ge 1$. -/
theorem sbwDualDecoder_isDualBDD_half (n : ℕ)
    {D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)}
    (hBDD : IsPrimalBDD n D_BW ((1 / 2 : ℝ) * primalMinDist n)) :
    IsDualBDD n (sbwDualDecoder n D_BW) (1 / 2) :=
  sbwDualDecoder_isDualBDD_normalized n hBDD

/-- **General Dual BDD Radius Ceiling ($\rho_{\mathrm{dual}} \le 1/2 = \Delta_m / 2$)**:
for every recursion depth $n \ge 0$ ($m \ge 1$), **no** single-valued dual decoder
$D_{\mathrm{dual}} : \mathbb{R}^{2^m} \to \mathbb{R}^{2^m}$ can satisfy `IsDualBDD n D_dual ρ`
for any radius $\rho > 1/2$, because Euclidean balls of radius $\rho$ centered at $0$ and at a
shortest nonzero vector $\lambda_0 \in \Lambda_{\mathrm{SBW}, m}^\perp$
($\|\lambda_0\|_{\mathbb{R}} = 1$) both contain the midpoint $\frac{1}{2}\lambda_0$. -/
theorem not_isDualBDD_of_half_lt (n : ℕ) (D_dual : (PhaseIdx n → ℝ) → (PhaseIdx n → ℝ))
    {ρ : ℝ} (hρ : (1 / 2 : ℝ) < ρ) :
    ¬ IsDualBDD n D_dual ρ := by
  intro hBDD
  obtain ⟨lam₀, hlam₀, hne₀, hnorm₀⟩ := exists_mem_sbwSympDualLattice_realNormSq_eq_one n
  have h0_mem : (0 : PhaseIdx n → ℝ) ∈ sbwSympDualLattice n := by
    rw [sbwSympDualLattice_eq_image_dualForwardTransform]
    refine ⟨0, ?_, dualForwardTransform_zero n⟩
    rw [barnesWallComplexLattice_def, Set.mem_ofPred_eq]
    refine ⟨0, ?_⟩
    funext j
    simp [mulVec, dotProduct]
  set τ : PhaseIdx n → ℝ := (1 / 2 : ℝ) • lam₀
  have hdist0 : realDist n τ 0 = 1 / 2 := by
    have hsmul : realNormSq n ((1 / 2 : ℝ) • lam₀) = (1 / 2 : ℝ) ^ 2 * realNormSq n lam₀ := by
      simp [realNormSq_def, mul_pow, ← Finset.mul_sum]
    rw [realDist_def, sub_zero, hsmul, hnorm₀, mul_one,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hdist1 : realDist n τ lam₀ = 1 / 2 := by
    have hsub : τ - lam₀ = (-1 / 2 : ℝ) • lam₀ := by
      funext i
      simp only [τ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hsmul : realNormSq n ((-1 / 2 : ℝ) • lam₀) = (-1 / 2 : ℝ) ^ 2 * realNormSq n lam₀ := by
      simp [realNormSq_def, mul_pow, ← Finset.mul_sum]
    have hsq : (-1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
    rw [realDist_def, hsub, hsmul, hnorm₀, mul_one, hsq,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hD0 : D_dual τ = 0 := hBDD 0 h0_mem τ (hdist0.trans_lt hρ)
  have hD1 : D_dual τ = lam₀ := hBDD lam₀ hlam₀ τ (hdist1.trans_lt hρ)
  exact hne₀ (hD1.symm.trans hD0)

/-- **Counterexample to Unscaled Radius Invariance for $m \ge 2$**:
for every recursion depth $n \ge 1$ ($m = n + 1 \ge 2$), the unscaled primal half-distance radius
$\rho_{\mathrm{BW}} = \frac{1}{2} \mu(\Lambda_{\mathrm{BW}, m}) = (\sqrt{2})^n / 2$ satisfies
$\rho_{\mathrm{BW}} > 1/2 = \Delta_m / 2$, and **no** single-valued dual decoder
$D_{\mathrm{dual}} : \mathbb{R}^{2^m} \to \mathbb{R}^{2^m}$ can be a bounded-distance decoder on
$\Lambda_{\mathrm{SBW}, m}^\perp$ with unscaled Euclidean radius $\rho_{\mathrm{BW}}$. -/
theorem not_isDualBDD_unscaled_half_primal_minDist {n : ℕ} (hn : 1 ≤ n)
    (D_dual : (PhaseIdx n → ℝ) → (PhaseIdx n → ℝ)) :
    ¬ IsDualBDD n D_dual ((1 / 2 : ℝ) * primalMinDist n) := by
  have hlt : (1 / 2 : ℝ) < (1 / 2 : ℝ) * primalMinDist n := by
    rw [primalMinDist]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpow : (1 : ℝ) < Real.sqrt 2 ^ n :=
      one_lt_pow₀ hsqrt2 (Nat.one_le_iff_ne_zero.mp hn)
    linarith
  exact not_isDualBDD_of_half_lt n D_dual hlt

/-- **Direct Refutation of Literal Unscaled Theorem 4 (line 632)**:
for every recursion depth $n \ge 1$ ($m \ge 2$), `exists_isPrimalBDD_half_primalMinDist` yields an
existential (noncomputable) primal BDD decoder $D_{\mathrm{BW}}$ with Euclidean radius
$\rho = \frac{1}{2} \mu(\Lambda_{\mathrm{BW}, m})$ satisfying `IsPrimalBDD n D_BW ρ`, yet the
composite dual decoder `sbwDualDecoder n D_BW` fails `IsDualBDD n (sbwDualDecoder n D_BW) ρ`.
More generally, `not_isDualBDD_unscaled_half_primal_minDist` and `not_isDualBDD_of_half_lt` apply
universally to every dual decoder (including `sbwDualDecoder n D_BW` for any $O(N \log^2 N)$-time
primal decoder such as Micciancio–Nicolosi) regardless of runtime. -/
theorem not_theorem_decoder_unscaled {n : ℕ} (hn : 1 ≤ n) :
    ∃ (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)) (ρ : ℝ),
      IsPrimalBDD n D_BW ρ ∧ ¬ IsDualBDD n (sbwDualDecoder n D_BW) ρ := by
  obtain ⟨D_BW, hBDD⟩ := exists_isPrimalBDD_half_primalMinDist n
  exact ⟨D_BW, (1 / 2 : ℝ) * primalMinDist n, hBDD,
    not_isDualBDD_unscaled_half_primal_minDist hn _⟩

/-- **Family Refutation of Literal Unscaled Theorem 4 (line 632)**:
using `exists_isPrimalBDD_half_primalMinDist`, there exists a family of (noncomputable) primal BDD
decoders $D_{\mathrm{BW}, k}$ with radii $\rho_k = \frac{1}{2} \mu(\Lambda_{\mathrm{BW}, k+1})$
such that `IsPrimalBDD k (D_BW k) (ρ k)` holds at every level $k \ge 0$, yet
`sbwDualDecoder n (D_BW n)` fails unscaled `IsDualBDD n (sbwDualDecoder n (D_BW n)) (ρ n)` at
every level $n \ge 1$ ($m \ge 2$). Independently of the primal decoder's algorithm or runtime,
`not_isDualBDD_unscaled_half_primal_minDist` and `not_isDualBDD_of_half_lt` apply universally to
every dual decoder (including `sbwDualDecoder n D_BW` for any $O(N \log^2 N)$-time primal decoder
such as Micciancio–Nicolosi). -/
theorem not_theorem_decoder_unscaled_family :
    ∃ (D_BW : ∀ k : ℕ, (ModeIdx k → ℂ) → (ModeIdx k → ℂ)) (ρ : ℕ → ℝ),
      (∀ k : ℕ, IsPrimalBDD k (D_BW k) (ρ k)) ∧
        ∀ n : ℕ, 1 ≤ n → ¬ IsDualBDD n (sbwDualDecoder n (D_BW n)) (ρ n) := by
  choose D_BW hBDD using exists_isPrimalBDD_half_primalMinDist
  exact ⟨D_BW, fun k ↦ (1 / 2 : ℝ) * primalMinDist k, hBDD,
    fun n hn ↦ not_isDualBDD_unscaled_half_primal_minDist hn _⟩

/-- Single-mode quadrature noise variance threshold $\sigma^2 < 1 / (8 N)$ corresponding to
total $2N$-dimensional error norm squared $2 N \sigma^2 < (1 / 2)^2 = (\Delta_m / 2)^2$
(line 326). -/
theorem noise_variance_threshold_iff {N : ℕ} (hN : 0 < N) (σ : ℝ) :
    2 * (N : ℝ) * σ ^ 2 < (1 / 2 : ℝ) ^ 2 ↔ σ ^ 2 < 1 / (8 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (N : ℝ))]
  constructor <;> intro h <;> linarith

/-! ## 5. Sparse Linear Stages and Asymptotic $O(N \log^2 N)$ Runtime Transfer -/

private lemma sum_elim_comp_inl_inr {α β γ : Type*} (f : α ⊕ β → γ) :
    Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
  funext x
  rcases x with x | x <;> rfl

/-- Partner quadrature index within the same mode: swaps $q_j \leftrightarrow p_j$ in `PhaseIdx n`
(used to exhibit the 1-sparse coordinate evaluation of $\Omega_{2^m}$ and $\Omega_{2^m}^T$). -/
def sympSwapIdx : (n : ℕ) → PhaseIdx n → PhaseIdx n
  | 0 => fun i ↦ 1 - i
  | n + 1 => Sum.elim (Sum.inl ∘ sympSwapIdx n) (Sum.inr ∘ sympSwapIdx n)

/-- Sign coefficient (`+1` on $q_j$, `-1` on $p_j$) in the 1-sparse action of $\Omega_{2^m}$. -/
def sympSign : (n : ℕ) → PhaseIdx n → ℝ
  | 0 => fun i ↦ if i = 0 then 1 else -1
  | n + 1 => Sum.elim (sympSign n) (sympSign n)

/-- **1-Sparse Coordinate Formula for $\Omega_{2^m}$**: each output entry of
`sympFormReal n *ᵥ u` reads a single input coordinate `u (sympSwapIdx n i)` multiplied by `±1`
(justifying the $O(N)$ operation count in Theorem 4 proof, line 651). -/
theorem sympFormReal_mulVec_apply (n : ℕ) (u : PhaseIdx n → ℝ) (i : PhaseIdx n) :
    (sympFormReal n *ᵥ u) i = sympSign n i * u (sympSwapIdx n i) := by
  induction n with
  | zero =>
    fin_cases i
    · simp [sympFormReal_def, sympForm2_def, sympSwapIdx, sympSign, mulVec, dotProduct,
        Fin.sum_univ_two]
    · simp [sympFormReal_def, sympForm2_def, sympSwapIdx, sympSign, mulVec, dotProduct,
        Fin.sum_univ_two]
  | succ n ih =>
    have hsucc : sympFormReal (n + 1) =
        Matrix.fromBlocks (sympFormReal n) 0 0 (sympFormReal n) := sympFormReal_succ n
    conv_lhs => rw [← sum_elim_comp_inl_inr u, hsucc, fromBlocks_mulVec]
    rcases i with i | i
    · simp only [Sum.elim_inl, zero_mulVec, add_zero, sympSign, sympSwapIdx,
        Function.comp_apply]
      exact ih (u ∘ Sum.inl) i
    · simp only [Sum.elim_inr, zero_mulVec, zero_add, sympSign, sympSwapIdx,
        Function.comp_apply]
      exact ih (u ∘ Sum.inr) i

/-- **1-Sparse Coordinate Formula for $\Omega_{2^m}^T$**: each output entry of
`(sympFormReal n)ᵀ *ᵥ τ` reads a single input coordinate `τ (sympSwapIdx n i)` multiplied by `∓1`
(Theorem 4 proof, line 651). -/
theorem transpose_sympFormReal_mulVec_apply (n : ℕ) (τ : PhaseIdx n → ℝ) (i : PhaseIdx n) :
    ((sympFormReal n)ᵀ *ᵥ τ) i = -(sympSign n i) * τ (sympSwapIdx n i) := by
  rw [transpose_sympFormReal, neg_mulVec, Pi.neg_apply, sympFormReal_mulVec_apply, neg_mul]

/-- Mode-wise coordinate formula for $\Phi^{-1}$ on the $q$-quadrature ($a = 0$)
(Theorem 4 proof, line 651). -/
theorem phiInv_apply_zero (n : ℕ) (z : ModeIdx n → ℂ) (j : ModeIdx n) :
    phiInv n z ((phaseModeEquiv n).symm (j, 0)) = (z j).re := by
  induction n with
  | zero =>
    cases j
    rw [phaseModeEquiv_zero_symm, phiInv_zero]
    rfl
  | succ n ih =>
    rcases j with j | j
    · rw [phaseModeEquiv_succ_symm_inl, phiInv_succ]
      exact ih (z ∘ Sum.inl) j
    · rw [phaseModeEquiv_succ_symm_inr, phiInv_succ]
      exact ih (z ∘ Sum.inr) j

/-- Mode-wise coordinate formula for $\Phi^{-1}$ on the $p$-quadrature ($a = 1$)
(Theorem 4 proof, line 651). -/
theorem phiInv_apply_one (n : ℕ) (z : ModeIdx n → ℂ) (j : ModeIdx n) :
    phiInv n z ((phaseModeEquiv n).symm (j, 1)) = (z j).im := by
  induction n with
  | zero =>
    cases j
    rw [phaseModeEquiv_zero_symm, phiInv_zero]
    simp
  | succ n ih =>
    rcases j with j | j
    · rw [phaseModeEquiv_succ_symm_inl, phiInv_succ]
      exact ih (z ∘ Sum.inl) j
    · rw [phaseModeEquiv_succ_symm_inr, phiInv_succ]
      exact ih (z ∘ Sum.inr) j

/-- Coordinatewise formula for $\Phi^{-1}$ at any phase-space index `i : PhaseIdx n`. -/
theorem phiInv_apply_phaseModeEquiv (n : ℕ) (z : ModeIdx n → ℂ) (i : PhaseIdx n) :
    phiInv n z i =
      let (j, a) := phaseModeEquiv n i
      if a = 0 then (z j).re else (z j).im := by
  set p := phaseModeEquiv n i
  have hi : i = (phaseModeEquiv n).symm p := ((phaseModeEquiv n).symm_apply_apply i).symm
  rw [hi]
  rcases p with ⟨j, a⟩
  fin_cases a
  · simp [phiInv_apply_zero]
  · simp [phiInv_apply_one]

/-- Anti-diagonal bit-reversal permutation on `ModeIdx n` realizing the permutation matrix
`barnesWallDualPerm n` ($P_m$). -/
def dualPermIdx : (n : ℕ) → ModeIdx n → ModeIdx n
  | 0 => id
  | n + 1 => Sum.elim (Sum.inr ∘ dualPermIdx n) (Sum.inl ∘ dualPermIdx n)

/-- **1-Sparse Permutation Formula for $P_m$**: multiplying by `barnesWallDualPerm n` permutes
coordinates via `dualPermIdx n` in $N$ indexing operations. -/
theorem barnesWallDualPerm_mulVec_apply (n : ℕ) (x : ModeIdx n → ℂ) (j : ModeIdx n) :
    (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n) *ᵥ x) j = x (dualPermIdx n j) := by
  induction n with
  | zero =>
    cases j
    simp [barnesWallDualPerm_zero, dualPermIdx, one_mulVec]
  | succ n ih =>
    have hperm : GaussianInt.toComplex.mapMatrix (barnesWallDualPerm (n + 1)) =
        Matrix.fromBlocks 0 (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n))
          (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)) 0 := by
      ext (a | a) (b | b) <;> simp [barnesWallDualPerm_succ]
    conv_lhs => rw [← sum_elim_comp_inl_inr x, hperm, fromBlocks_mulVec]
    rcases j with j | j
    · simp only [Sum.elim_inl, zero_mulVec, zero_add, dualPermIdx,
        Function.comp_apply]
      exact ih (x ∘ Sum.inr) j
    · simp only [Sum.elim_inr, zero_mulVec, add_zero, dualPermIdx,
        Function.comp_apply]
      exact ih (x ∘ Sum.inl) j

/-- **1-Sparse Coordinate Formula for $c_m Q_m$**: each output entry is a single complex scalar
multiple of a permuted input coordinate ($O(N)$ operations, Theorem 4 proof, line 651). -/
theorem scaled_dualUnitaryVec_apply (n : ℕ) (x : ModeIdx n → ℂ) (j : ModeIdx n) :
    ((dualScaleFactor n : ℂ) • dualUnitaryVec n x) j =
      ((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n) * x (dualPermIdx n j) := by
  rw [Pi.smul_apply, smul_eq_mul, dualUnitaryVec_def, Pi.smul_apply, smul_eq_mul,
    barnesWallDualPerm_mulVec_apply, mul_assoc]

/-- **1-Sparse Coordinate Formula for $\frac{1}{c_m} Q_m^\dagger$**: each output entry is a single
complex scalar multiple of a permuted input coordinate ($O(N)$ operations, Theorem 4 proof,
line 651). -/
theorem inv_scaled_dualUnitaryAdjVec_apply (n : ℕ) (v : ModeIdx n → ℂ) (j : ModeIdx n) :
    (((dualScaleFactor n)⁻¹ : ℂ) • dualUnitaryAdjVec n v) j =
      (((dualScaleFactor n)⁻¹ : ℂ) * conj dualPhaseUnit ^ n) * v (dualPermIdx n j) := by
  rw [Pi.smul_apply, smul_eq_mul, dualUnitaryAdjVec_eq_mulVec, conjTranspose_dualUnitaryMatrix,
    smul_mulVec, Pi.smul_apply, smul_eq_mul, barnesWallDualPerm_mulVec_apply, mul_assoc]

/-- The seven algorithmic stages of $D_{\mathrm{SBW}^\perp}$ in Eq. (S9)
(line 630 and lines 651–652): six sparse $O(N)$ linear stages bracketing one call to
$D_{\mathrm{BW}}$. -/
inductive SBWDecoderStage : Type
  | transposeSymp
  | toComplex
  | invScaledAdjQ
  | primalOracle
  | scaledQ
  | toReal
  | symp
  deriving DecidableEq

/-- Canonical ordered list of the seven algorithmic stages of `sbwDualDecoder`. -/
def sbwDualDecoderStages : List SBWDecoderStage :=
  [.transposeSymp, .toComplex, .invScaledAdjQ, .primalOracle, .scaledQ, .toReal, .symp]

/-- Exact elementary coordinate-operation count of each stage at recursion depth `n` ($N = 2^n$
modes), charging one operation per output coordinate on each sparse linear map and `t_BW n` on the
primal decoder oracle `D_BW`. -/
def sbwStageCost (t_BW : ℕ → ℕ) (n : ℕ) : SBWDecoderStage → ℕ
  | .transposeSymp => 2 * numModes n
  | .toComplex => numModes n
  | .invScaledAdjQ => numModes n
  | .primalOracle => t_BW n
  | .scaledQ => numModes n
  | .toReal => 2 * numModes n
  | .symp => 2 * numModes n

/-- Total natural-number operation count of the 7-stage composite dual decoder pipeline. -/
def sbwDualDecoderPipelineCost (t_BW : ℕ → ℕ) (n : ℕ) : ℕ :=
  (sbwDualDecoderStages.map (sbwStageCost t_BW n)).sum

/-- Exact evaluation of `sbwDualDecoderPipelineCost t_BW n = t_BW n + 9 * numModes n`. -/
theorem sbwDualDecoderPipelineCost_eq (t_BW : ℕ → ℕ) (n : ℕ) :
    sbwDualDecoderPipelineCost t_BW n = t_BW n + 9 * numModes n := by
  simp only [sbwDualDecoderPipelineCost, sbwDualDecoderStages, sbwStageCost,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Sparse coordinatewise step semantics of a single `SBWDecoderStage`. -/
noncomputable def evalSBWStage (n : ℕ) (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ))
    (stage : SBWDecoderStage) :
    (PhaseIdx n → ℝ) ⊕ (ModeIdx n → ℂ) → (PhaseIdx n → ℝ) ⊕ (ModeIdx n → ℂ)
  | s => match stage, s with
    | .transposeSymp, .inl τ => .inl fun i ↦ -(sympSign n i) * τ (sympSwapIdx n i)
    | .toComplex, .inl x => .inr fun j ↦
        (x ((phaseModeEquiv n).symm (j, 0)) : ℂ) +
          (x ((phaseModeEquiv n).symm (j, 1)) : ℂ) * Complex.I
    | .invScaledAdjQ, .inr v => .inr fun j ↦
        (((dualScaleFactor n)⁻¹ : ℂ) * conj dualPhaseUnit ^ n) * v (dualPermIdx n j)
    | .primalOracle, .inr τTilde => .inr (D_BW τTilde)
    | .scaledQ, .inr x => .inr fun j ↦
        ((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n) * x (dualPermIdx n j)
    | .toReal, .inr v => .inl fun i ↦
        let (j, a) := phaseModeEquiv n i
        if a = 0 then (v j).re else (v j).im
    | .symp, .inl u => .inl fun i ↦ sympSign n i * u (sympSwapIdx n i)
    | _, s => s

/-- Composite 7-stage pipeline execution of $D_{\mathrm{SBW}^\perp}$ using only the 1-sparse
coordinate operations and one call to `D_BW`. -/
noncomputable def evalSBWDecoderPipeline (n : ℕ)
    (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)) (τ : PhaseIdx n → ℝ) : PhaseIdx n → ℝ :=
  match sbwDualDecoderStages.foldl (fun s st ↦ evalSBWStage n D_BW st s) (.inl τ) with
  | .inl out => out
  | .inr _ => 0

/-- **Exact Semantic Equivalence Between the Sparse 7-Stage Pipeline and `sbwDualDecoder`**
(Theorem 4 proof, Eq. (S9), lines 630, 651–652): the 7-stage sparse implementation computes the
exact same function as `sbwDualDecoder n D_BW`. -/
theorem evalSBWDecoderPipeline_eq_sbwDualDecoder (n : ℕ)
    (D_BW : (ModeIdx n → ℂ) → (ModeIdx n → ℂ)) (τ : PhaseIdx n → ℝ) :
    evalSBWDecoderPipeline n D_BW τ = sbwDualDecoder n D_BW τ := by
  have h1 : (fun i ↦ -(sympSign n i) * τ (sympSwapIdx n i)) = (sympFormReal n)ᵀ *ᵥ τ := by
    funext i
    exact (transpose_sympFormReal_mulVec_apply n τ i).symm
  have h2 : ∀ x : PhaseIdx n → ℝ,
      (fun j ↦ (x ((phaseModeEquiv n).symm (j, 0)) : ℂ) +
        (x ((phaseModeEquiv n).symm (j, 1)) : ℂ) * Complex.I) = phiMap n x := by
    intro x
    funext j
    exact (phiMap_apply n x j).symm
  have h3 : ∀ v : ModeIdx n → ℂ,
      (fun j ↦ (((dualScaleFactor n)⁻¹ : ℂ) * conj dualPhaseUnit ^ n) * v (dualPermIdx n j)) =
        (((dualScaleFactor n)⁻¹ : ℂ) • dualUnitaryAdjVec n v) := by
    intro v
    funext j
    exact (inv_scaled_dualUnitaryAdjVec_apply n v j).symm
  have h4 : ∀ x : ModeIdx n → ℂ,
      (fun j ↦ ((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n) * x (dualPermIdx n j)) =
        ((dualScaleFactor n : ℂ) • dualUnitaryVec n x) := by
    intro x
    funext j
    exact (scaled_dualUnitaryVec_apply n x j).symm
  have h5 : ∀ v : ModeIdx n → ℂ,
      (fun i ↦ let (j, a) := phaseModeEquiv n i; if a = 0 then (v j).re else (v j).im) =
        phiInv n v := by
    intro v
    funext i
    exact (phiInv_apply_phaseModeEquiv n v i).symm
  have h6 : ∀ u : PhaseIdx n → ℝ,
      (fun i ↦ sympSign n i * u (sympSwapIdx n i)) = sympFormReal n *ᵥ u := by
    intro u
    funext i
    exact (sympFormReal_mulVec_apply n u i).symm
  simp only [evalSBWDecoderPipeline, sbwDualDecoderStages, List.foldl_cons, List.foldl_nil,
    evalSBWStage, h1, h2, h3, h4, h5, h6, sbwDualDecoder_def]

/-- **Explicit Finite-$N$ $O(N \log^2 N)$ Bound for the 7-Stage Pipeline** (Theorem 4,
lines 632, 651–652): if the primal decoder cost satisfies
$t_{\mathrm{BW}}(n) \le C_{\mathrm{BW}} N (\log_2 N)^2$ for $n \ge 1$ ($N = 2^n \ge 2$), then
`sbwDualDecoderPipelineCost t_BW n ≤ (C_BW + 9) * N * (log_2 N)^2`. -/
theorem sbwDualDecoderPipelineCost_le_nlogSq {t_BW : ℕ → ℕ} {C_BW : ℝ}
    (hBW : ∀ n : ℕ, 1 ≤ n →
      (t_BW n : ℝ) ≤ C_BW * (numModes n : ℝ) * (Real.logb 2 (numModes n : ℝ)) ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    (sbwDualDecoderPipelineCost t_BW n : ℝ) ≤
      (C_BW + 9) * (numModes n : ℝ) * (Real.logb 2 (numModes n : ℝ)) ^ 2 := by
  have hlog : Real.logb 2 (numModes n : ℝ) = (n : ℝ) := by
    rw [numModes_def, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have h1 : (1 : ℝ) ≤ (Real.logb 2 (numModes n : ℝ)) ^ 2 := by
    rw [hlog]
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hN_nonneg : (0 : ℝ) ≤ (numModes n : ℝ) := Nat.cast_nonneg _
  have hlin : (9 : ℝ) * (numModes n : ℝ) ≤
      9 * (numModes n : ℝ) * (Real.logb 2 (numModes n : ℝ)) ^ 2 :=
    le_mul_of_one_le_right (by positivity) h1
  have hbw_n := hBW n hn
  rw [sbwDualDecoderPipelineCost_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- **Canonical `Cslib.CostIsBigO` $O(N \log^2 N)$ Complexity Transfer** (Theorem 4,
lines 632, 651–652): if the primal Barnes-Wall decoder operation count `t_BW` is
$O(N \log^2 N)$ in `Cslib.CostIsBigO` with respect to mode count `numModes`, then the concrete
7-stage dual decoder operation count `sbwDualDecoderPipelineCost t_BW` is also $O(N \log^2 N)$. -/
theorem costIsBigO_sbwDualDecoderPipelineCost {t_BW : ℕ → ℕ}
    (hBW : Cslib.CostIsBigO Filter.atTop
      (fun N : ℕ ↦ (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2) numModes t_BW) :
    Cslib.CostIsBigO Filter.atTop
      (fun N : ℕ ↦ (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2) numModes
      (sbwDualDecoderPipelineCost t_BW) := by
  have hdom : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
    have h2le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
    have hlogsq : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ 2 := by nlinarith
    have hle : (N : ℝ) ≤ (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 :=
      le_mul_of_one_le_right hNpos.le hlogsq
    rw [Real.norm_of_nonneg hNpos.le,
      Real.norm_of_nonneg (mul_nonneg hNpos.le (sq_nonneg _)), one_mul]
    exact hle
  have hlin : Cslib.CostIsBigO Filter.atTop
      (fun N : ℕ ↦ (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2) numModes (fun n ↦ 9 * numModes n) :=
    (Cslib.CostIsBigO.of_le_add_mul (size := numModes) 0 9 (fun _ ↦ by omega)).trans_isBigO hdom
  have hsum := PaperLib.Complexity.costIsBigO_add hBW hlin
  refine hsum.mono fun n ↦ ?_
  rw [sbwDualDecoderPipelineCost_eq]

/-- Total operation count of the composite dual decoder $D_{\mathrm{SBW}^\perp}$ at recursion depth
$n = m - 1$ ($N = 2^n$ modes), consisting of one invocation of $D_{\mathrm{BW}}$ with runtime
$t_{\mathrm{BW}}(n)$ and six linear transformations ($\Omega^T$, $\Phi$, $\frac{1}{c} Q^\dagger$,
$c Q$, $\Phi^{-1}$, $\Omega$) each costing at most $c_{\mathrm{lin}} N$ operations
(Theorem 4 proof, lines 651–652). -/
def sbwDualDecoderTime (t_BW : ℕ → ℝ) (c_lin : ℝ) (n : ℕ) : ℝ :=
  t_BW n + 6 * c_lin * (numModes n : ℝ)

/-- Definitional unfolding of `sbwDualDecoderTime`. -/
theorem sbwDualDecoderTime_def (t_BW : ℕ → ℝ) (c_lin : ℝ) (n : ℕ) :
    sbwDualDecoderTime t_BW c_lin n = t_BW n + 6 * c_lin * (numModes n : ℝ) := by rfl

/-- **Asymptotic $O(N \log^2 N)$ Complexity Transfer (Theorem 4,
lines 632, 651–652)**: if the primal Barnes-Wall decoder $D_{\mathrm{BW}}$ operates in at most
$C_{\mathrm{BW}} N (\log_2 N)^2$ operations for $N = 2^n \ge 2$ ($n \ge 1$), and each of the six
linear transformations costs at most $c_{\mathrm{lin}} N$ operations ($c_{\mathrm{lin}} \ge 0$),
then $D_{\mathrm{SBW}^\perp}$ operates in at most
$(C_{\mathrm{BW}} + 6 c_{\mathrm{lin}}) N (\log_2 N)^2$ operations for all $N = 2^n \ge 2$. -/
theorem sbwDualDecoderTime_le_nlogSq {t_BW : ℕ → ℝ} {C_BW c_lin : ℝ}
    (hc : 0 ≤ c_lin)
    (hBW : ∀ n : ℕ, 1 ≤ n →
      t_BW n ≤ C_BW * (numModes n : ℝ) * (Real.logb 2 (numModes n : ℝ)) ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    sbwDualDecoderTime t_BW c_lin n ≤
      (C_BW + 6 * c_lin) * (numModes n : ℝ) * (Real.logb 2 (numModes n : ℝ)) ^ 2 := by
  have hlog : Real.logb 2 (numModes n : ℝ) = (n : ℝ) := by
    rw [numModes_def, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have h1 : (1 : ℝ) ≤ (Real.logb 2 (numModes n : ℝ)) ^ 2 := by
    rw [hlog]
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hN_nonneg : (0 : ℝ) ≤ (numModes n : ℝ) := Nat.cast_nonneg _
  have hlin : 6 * c_lin * (numModes n : ℝ) ≤
      6 * c_lin * (numModes n : ℝ) * (Real.logb 2 (numModes n : ℝ)) ^ 2 :=
    le_mul_of_one_le_right (by positivity) h1
  have hbw_n := hBW n hn
  rw [sbwDualDecoderTime_def]
  linarith

end Papers.arxiv_2608_00601
