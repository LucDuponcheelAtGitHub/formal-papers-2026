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

public import PaperLib.InformationTheory.QuantumChannel.GaussianState
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Papers.arxiv_2608_00601.SymplecticIntegrality
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Minkowski Rate--Distance Bound and Symplectic Dual Lattice Bridges

This module formalizes Theorem 2, the canonical `QuantumInformation`
symplectic form bridge, the canonical `ZLattice.dual` bridge, and SBW-GKP instantiations for
`arXiv:2608.00601v1` under standard Lean axioms:

1. **Minkowski Rate--Distance Bound (Theorem 2)**:
   - For any $N$-mode GKP stabilizer code ($N \ge 1$) with generator matrix
     $M \in \mathrm{GL}_{2N}(\mathbb{R})$ satisfying $M^T \Omega_{2N} M = 2\pi K$ and logical
     dimension $\mathcal{D} = \sqrt{\det K} = 2^{R N}$, the symplectic dual lattice
     $\Lambda^\perp = 2\pi \Omega_{2N} M^{-T} \mathbb{Z}^{2N}$ in `EuclideanSpace ℝ (Fin (2 * N))`
     has covolume $V_{\mathrm{cell}}(\Lambda^\perp) = (2\pi)^N 2^{-R N}$.
   - By Minkowski's sphere-packing bound, the minimum Euclidean distance
     $\Delta = \lambda_1(\Lambda^\perp)$ satisfies the exact ball-volume inequality
     $$\frac{\pi^N (\Delta / 2)^{2N}}{\Gamma(N + 1)} \le (2\pi)^N 2^{-R N},$$
     the exact finite-$N$ factorial rate--distance bound
     $$\Delta^2 \le 8\, (N!)^{1/N}\, 2^{-R},$$
     the effective Stirling sandwich
     $$\frac{N}{e} \le (N!)^{1/N} \le \frac{N}{e}\, (e \sqrt{N})^{1/N}, \quad
       \Delta^2 \le \frac{8}{e}\, N\, 2^{-R}\, (e \sqrt{N})^{1/N},$$
     and the explicit asymptotic bound
     $\Delta^2 \le (1 + \varepsilon)\, \frac{8}{e}\, N\, 2^{-R}$ for all sufficiently large $N$.
2. **Canonical `QuantumInformation.sympForm` Bridge**:
   - Canonical identification of `sympFormReal n` with `QuantumInformation.sympForm (ModeIdx n)`
     via `phaseModeEquiv n`.
3. **Canonical `ZLattice.dual` Bridge and SBW-GKP Instantiations**:
   - Exact equivalence between `gkpDualLattice Ω M` and `ZLattice.dual M.euclideanColLattice`
     via rescaled symplectic rotation, symplectic pairing characterization, and stabilizer-lattice
     containment $\Lambda \subseteq \Lambda^\perp$.
   - Instantiation on `(sympFormRealFin n, gkpGeneratorFin n)` yielding
     $\Lambda_m \subseteq \Lambda_m^\perp$, $\Delta_m^2 \le \frac{8}{e} \sqrt{N_m}\,
     (e \sqrt{N_m})^{1/N_m}$, and $V_{\mathrm{cell}}(\Lambda) / V_{\mathrm{cell}}(\Lambda^\perp) =
     \mathcal{D}^2 = 2^{2 R N}$.

## Main declarations

- `Papers.arxiv_2608_00601.gkpDualMatrix`, `Papers.arxiv_2608_00601.gkpDualLattice`,
  `Papers.arxiv_2608_00601.gkpDistance`,
  `Papers.arxiv_2608_00601.gkpDistance_le_norm_of_mem_gkpDualLattice`,
  `Papers.arxiv_2608_00601.gkpDistance_le_norm_of_mem_gkpDualLattice_diff`,
  `Papers.arxiv_2608_00601.exists_mem_gkpDualLattice_norm_eq_gkpDistance`,
  `Papers.arxiv_2608_00601.covolume_gkpDualLattice`,
  `Papers.arxiv_2608_00601.minkowski_ball_volume_le_covolume`,
  `Papers.arxiv_2608_00601.gkpDistance_sq_le_eight_mul_factorial_rpow`,
  `Papers.arxiv_2608_00601.minkowski_rate_distance_bound_factorial`,
  `Papers.arxiv_2608_00601.div_exp_le_factorial_rpow`,
  `Papers.arxiv_2608_00601.factorial_rpow_le_div_exp_mul`,
  `Papers.arxiv_2608_00601.gkpDistance_sq_le_stirling_bound`,
  `Papers.arxiv_2608_00601.minkowski_rate_distance_bound_stirling`,
  `Papers.arxiv_2608_00601.minkowski_rate_distance_bound_asymptotic`,
  `Papers.arxiv_2608_00601.tendsto_stirling_factor_one`,
  `Papers.arxiv_2608_00601.tendsto_factorial_rpow_div_div_exp`:
  Theorem 2.
- `Papers.arxiv_2608_00601.sympFormReal_apply_phaseModeEquiv`,
  `Papers.arxiv_2608_00601.sympFormReal_eq_reindex_quantumInformation`:
  canonical bridge between `sympFormReal` and `QuantumInformation.sympForm`.
- `Papers.arxiv_2608_00601.mem_gkpDualLattice_iff_mem_dual`,
  `Papers.arxiv_2608_00601.mem_gkpDualLattice_iff_symp_pairing`,
  `Papers.arxiv_2608_00601.euclideanColLattice_le_gkpDualLattice_of_gkp_symplectic`:
  canonical `ZLattice.dual` bridge and stabilizer containment.
- `Papers.arxiv_2608_00601.sbwOverlapFin`, `Papers.arxiv_2608_00601.det_sbwOverlapFin_pos`,
  `Papers.arxiv_2608_00601.sqrt_det_sbwOverlapFin_eq`,
  `Papers.arxiv_2608_00601.gkpGeneratorFin_symplectic_overlap`,
  `Papers.arxiv_2608_00601.sbw_gkpLattice_le_gkpDualLattice`,
  `Papers.arxiv_2608_00601.sbw_gkpDistance_sq_le_stirling_bound`,
  `Papers.arxiv_2608_00601.covolume_gkpLattice`,
  `Papers.arxiv_2608_00601.covolume_gkpLattice_div_covolume_gkpDualLattice`:
  SBW-GKP instantiations and covolume ratio.

## Source correspondence

Corresponds to `sbw_gkp_arxiv_merged.tex` (`arXiv:2608.00601v1`):
- Interleaved symplectic form bridge (line 152): `sympFormReal_apply_phaseModeEquiv`,
  `sympFormReal_eq_reindex_quantumInformation`.
- Theorem 2 (lines 218–233):
  `gkpDualMatrix`, `gkpDualLattice`, `mem_gkpDualLattice_iff_mem_dual`,
  `mem_gkpDualLattice_iff_symp_pairing`,
  `euclideanColLattice_le_gkpDualLattice_of_gkp_symplectic`, `gkpDistance`,
  `gkpDistance_le_norm_of_mem_gkpDualLattice`, `gkpDistance_le_norm_of_mem_gkpDualLattice_diff`,
  `exists_mem_gkpDualLattice_norm_eq_gkpDistance`,
  `covolume_gkpDualLattice`, `minkowski_ball_volume_le_covolume`,
  `gkpDistance_sq_le_eight_mul_factorial_rpow`, `minkowski_rate_distance_bound_factorial`,
  `div_exp_le_factorial_rpow`, `factorial_rpow_le_div_exp_mul`, `gkpDistance_sq_le_stirling_bound`,
  `minkowski_rate_distance_bound_stirling`, `minkowski_rate_distance_bound_asymptotic`,
  `tendsto_stirling_factor_one`, `tendsto_factorial_rpow_div_div_exp`,
  `sbw_minkowski_ceiling_eq_sqrt_numModes`, `sbwOverlapFin`, `det_sbwOverlapFin_pos`,
  `sqrt_det_sbwOverlapFin_eq`, `gkpGeneratorFin_symplectic_overlap`,
  `sbw_gkpLattice_le_gkpDualLattice`, `sbw_gkpDistance_sq_le_stirling_bound`,
  `covolume_gkpLattice`, `covolume_gkpLattice_div_covolume_gkpDualLattice`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00601

open Matrix MeasureTheory
open scoped Real RealInnerProductSpace

/-! ## 1. Theorem 2: Minkowski Rate--Distance Bound for Multimode GKP Codes -/

/-- Symplectic dual generator matrix $M^\perp = 2\pi \Omega M^{-T}$ of a $2N \times 2N$ GKP
generator matrix $M$ with symplectic form $\Omega$ (Theorem 2 proof, line 226). -/
noncomputable def gkpDualMatrix {N : ℕ} (Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  (2 * Real.pi) • (Ω * (M⁻¹)ᵀ)

/-- Definitional unfolding of `gkpDualMatrix`. -/
theorem gkpDualMatrix_def {N : ℕ} (Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    gkpDualMatrix Ω M = (2 * Real.pi) • (Ω * (M⁻¹)ᵀ) := by rfl

/-- The symplectic dual lattice $\Lambda^\perp = 2\pi \Omega M^{-T} \mathbb{Z}^{2N}$ in
`EuclideanSpace ℝ (Fin (2 * N))` generated by the columns of `gkpDualMatrix Ω M`
(Theorem 2 proof, line 226). -/
@[expose, reducible]
noncomputable def gkpDualLattice {N : ℕ} (Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (2 * N))) :=
  (gkpDualMatrix Ω M).euclideanColLattice

/-- Definitional unfolding of `gkpDualLattice`. -/
theorem gkpDualLattice_def {N : ℕ} (Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    gkpDualLattice Ω M = (gkpDualMatrix Ω M).euclideanColLattice := by rfl

/-- The GKP code distance $\Delta = \lambda_1(\Lambda^\perp)$, defined as the first Euclidean
successive minimum (shortest nonzero vector norm) of the symplectic dual lattice $\Lambda^\perp$ in
`EuclideanSpace ℝ (Fin (2 * N))` for $N \ge 1$ (Theorem 2 proof, line 226). -/
noncomputable def gkpDistance {N : ℕ} (hN : 0 < N)
    (Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) : ℝ :=
  ZLattice.successiveMin (gkpDualLattice Ω M) (ConvexBody.euclideanUnitBall (2 * N))
    ⟨0, by
      rw [finrank_euclideanSpace_fin]
      omega⟩

/-- Definitional unfolding of `gkpDistance`. -/
theorem gkpDistance_def {N : ℕ} (hN : 0 < N)
    (Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    gkpDistance hN Ω M =
      ZLattice.successiveMin (gkpDualLattice Ω M) (ConvexBody.euclideanUnitBall (2 * N))
        ⟨0, by
          rw [finrank_euclideanSpace_fin]
          omega⟩ := by rfl

/-- Every nonzero vector in the symplectic dual lattice $\Lambda^\perp$ has Euclidean norm at least
`gkpDistance hN Ω M` (confirming that `gkpDistance` is the minimum nonzero norm in $\Lambda^\perp$,
Theorem 2 proof, line 226). -/
theorem gkpDistance_le_norm_of_mem_gkpDualLattice {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hdet : (gkpDualMatrix Ω M).det ≠ 0)
    {x : EuclideanSpace ℝ (Fin (2 * N))} (hx : x ∈ gkpDualLattice Ω M) (hne : x ≠ 0) :
    gkpDistance hN Ω M ≤ ‖x‖ := by
  have : DiscreteTopology (gkpDualLattice Ω M) :=
    Matrix.discreteTopology_euclideanColLattice hdet
  have : IsZLattice ℝ (gkpDualLattice Ω M) :=
    Matrix.isZLattice_euclideanColLattice hdet
  rw [gkpDistance_def, ZLattice.successiveMin_zero_le_iff (gkpDualLattice Ω M)
    (ConvexBody.zero_mem_interior_euclideanUnitBall (2 * N)) _ (norm_nonneg x)]
  refine ⟨x, hx, hne, ?_⟩
  rw [ConvexBody.coe_euclideanUnitBall]
  by_cases h0 : ‖x‖ = 0
  · exact absurd (norm_eq_zero.mp h0) hne
  · refine ⟨‖x‖⁻¹ • x, ?_, smul_inv_smul₀ h0 x⟩
    simp [Metric.mem_closedBall, norm_smul, inv_mul_cancel₀ h0]

/-- Every logical displacement vector $x \in \Lambda^\perp \setminus \Lambda$ has Euclidean norm
at least `gkpDistance hN Ω M` (Theorem 2 proof, line 226). -/
theorem gkpDistance_le_norm_of_mem_gkpDualLattice_diff {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hdet : (gkpDualMatrix Ω M).det ≠ 0)
    {x : EuclideanSpace ℝ (Fin (2 * N))} (hx : x ∈ gkpDualLattice Ω M)
    (hx_not : x ∉ M.euclideanColLattice) :
    gkpDistance hN Ω M ≤ ‖x‖ :=
  gkpDistance_le_norm_of_mem_gkpDualLattice hN hdet hx fun h0 ↦
    hx_not (h0 ▸ M.euclideanColLattice.zero_mem)

/-- Attainment of the GKP code distance: there exists a nonzero vector in the symplectic dual
lattice $\Lambda^\perp$ whose Euclidean norm equals `gkpDistance hN Ω M` (Theorem 2 proof,
line 226). -/
theorem exists_mem_gkpDualLattice_norm_eq_gkpDistance {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hdet : (gkpDualMatrix Ω M).det ≠ 0) :
    ∃ x ∈ gkpDualLattice Ω M, x ≠ 0 ∧ ‖x‖ = gkpDistance hN Ω M := by
  have : DiscreteTopology (gkpDualLattice Ω M) :=
    Matrix.discreteTopology_euclideanColLattice hdet
  have : IsZLattice ℝ (gkpDualLattice Ω M) :=
    Matrix.isZLattice_euclideanColLattice hdet
  obtain ⟨a, ha_li, ha⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
    (gkpDualLattice Ω M) (ConvexBody.zero_mem_interior_euclideanUnitBall (2 * N))
  let i0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * N)))) :=
    ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩
  refine ⟨a i0, (ha i0).1, ha_li.ne_zero i0, ?_⟩
  rw [← ConvexBody.gauge_euclideanUnitBall, (ha i0).2, gkpDistance_def]

/-- From the GKP symplectic relation $M^T \Omega M = 2\pi K$ with $\det(\Omega) = 1$ and logical
dimension $\mathcal{D} = \sqrt{\det K} = 2^{R N}$, the generator determinant satisfies
$|\det M| = (2\pi)^N 2^{R N}$ (Theorem 2 proof, line 226). -/
theorem abs_det_of_gkp_symplectic_relation {N : ℕ}
    {Ω M K : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {R : ℝ}
    (hΩ : Ω.det = 1) (hrel : Mᵀ * Ω * M = (2 * Real.pi) • K)
    (hK : Real.sqrt K.det = (2 : ℝ) ^ (R * (N : ℝ))) :
    |M.det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ)) := by
  have hKpos : 0 < K.det := Real.sqrt_pos.mp (hK.symm ▸ by positivity)
  have hdet := congrArg Matrix.det hrel
  rw [det_mul, det_mul, det_transpose, hΩ, mul_one, ← sq, det_smul, Fintype.card_fin] at hdet
  have hpi : (2 * Real.pi) ^ (2 * N) = ((2 * Real.pi) ^ N) ^ 2 := by
    rw [pow_mul', sq]
  have hKsq : K.det = ((2 : ℝ) ^ (R * (N : ℝ))) ^ 2 := by
    rw [← hK, Real.sq_sqrt hKpos.le]
  have hsq : |M.det| ^ 2 = ((2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ))) ^ 2 := by
    rw [sq_abs, hdet, hpi, hKsq, ← mul_pow]
  exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Determinant of the symplectic dual generator $M^\perp = 2\pi \Omega M^{-T}$ when
$|\det M| = (2\pi)^N 2^{R N}$ and $\det(\Omega) = 1$:
$|\det(M^\perp)| = (2\pi)^N 2^{-R N}$. -/
theorem abs_det_gkpDualMatrix {N : ℕ} {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {R : ℝ}
    (hΩ : Ω.det = 1) (hM : |M.det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ))) :
    |(gkpDualMatrix Ω M).det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (-R * (N : ℝ)) := by
  rw [gkpDualMatrix_def, det_smul, Fintype.card_fin, det_mul, det_transpose, det_nonsing_inv,
    hΩ, one_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ (2 * N)),
    Ring.inverse_eq_inv', abs_inv, hM]
  have hpi : (2 * Real.pi) ^ (2 * N) = (2 * Real.pi) ^ N * (2 * Real.pi) ^ N := by
    rw [Nat.two_mul, pow_add]
  have hpi_ne : (2 * Real.pi) ^ N ≠ 0 := by positivity
  rw [hpi, mul_inv, mul_assoc, mul_inv_cancel_left₀ hpi_ne,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul]

/-- The fundamental cell covolume of the symplectic dual lattice $\Lambda^\perp$ equals
$V_{\mathrm{cell}}(\Lambda^\perp) = (2\pi)^N 2^{-R N}$ (Theorem 2 proof, line 226). -/
theorem covolume_gkpDualLattice {N : ℕ} {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {R : ℝ}
    (hΩ : Ω.det = 1) (hM : |M.det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ))) :
    ZLattice.covolume (gkpDualLattice Ω M) volume =
      (2 * Real.pi) ^ N * (2 : ℝ) ^ (-R * (N : ℝ)) := by
  have hdet_ne : (gkpDualMatrix Ω M).det ≠ 0 := by
    rw [← abs_ne_zero, abs_det_gkpDualMatrix hΩ hM]
    positivity
  rw [gkpDualLattice_def, Matrix.covolume_euclideanColLattice hdet_ne,
    abs_det_gkpDualMatrix hΩ hM]

/-- **Minkowski Sphere-Packing Volume Inequality (Theorem 2, Eq. (7), line 228)**:
for any $N$-mode GKP code ($N \ge 1$) with $|\det M| = (2\pi)^N 2^{R N}$ and $\det(\Omega) = 1$,
the $2N$-dimensional Euclidean ball of radius $r = \Delta / 2$ cannot exceed the dual fundamental
cell covolume:
$$V_{2N}(\Delta / 2) = \frac{\pi^N (\Delta / 2)^{2N}}{\Gamma(N + 1)} \le (2\pi)^N 2^{-R N}.$$ -/
theorem minkowski_ball_volume_le_covolume {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {R : ℝ}
    (hΩ : Ω.det = 1) (hM : |M.det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ))) :
    Real.pi ^ N * (gkpDistance hN Ω M / 2) ^ (2 * N) / Real.Gamma ((N : ℝ) + 1) ≤
      (2 * Real.pi) ^ N * (2 : ℝ) ^ (-R * (N : ℝ)) := by
  have hdet_ne : (gkpDualMatrix Ω M).det ≠ 0 := by
    rw [← abs_ne_zero, abs_det_gkpDualMatrix hΩ hM]
    positivity
  have : DiscreteTopology (gkpDualLattice Ω M) :=
    Matrix.discreteTopology_euclideanColLattice hdet_ne
  have : IsZLattice ℝ (gkpDualLattice Ω M) :=
    Matrix.isZLattice_euclideanColLattice hdet_ne
  have h2N : 0 < 2 * N := by omega
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * N))) = 2 * N :=
    finrank_euclideanSpace_fin
  have hmink := ZLattice.successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume
    (gkpDualLattice Ω M) volume
    (K := ConvexBody.euclideanUnitBall (2 * N))
    (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
    (by rw [hfin]; exact h2N)
  simp only [finrank_euclideanSpace_fin] at hmink
  rw [ConvexBody.volume_real_euclideanUnitBall, covolume_gkpDualLattice hΩ hM] at hmink
  have hhalf : ((2 * N : ℕ) : ℝ) / 2 = (N : ℝ) := by
    push_cast
    ring
  rw [hhalf, Real.rpow_natCast] at hmink
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (2 * N) := by positivity
  have hlhs : Real.pi ^ N * (gkpDistance hN Ω M / 2) ^ (2 * N) / Real.Gamma ((N : ℝ) + 1) =
      (gkpDistance hN Ω M ^ (2 * N) * (Real.pi ^ N / Real.Gamma ((N : ℝ) + 1))) /
        (2 : ℝ) ^ (2 * N) := by
    rw [div_pow]
    ring
  rw [hlhs, div_le_iff₀ h2pow, mul_comm _ ((2 : ℝ) ^ (2 * N))]
  exact hmink

/-- **Exact Finite-$N$ Minkowski Rate--Distance Bound (Theorem 2,
line 230)**: for any $N$-mode GKP code ($N \ge 1$) with logical dimension $\mathcal{D} = 2^{R N}$,
the squared code distance $\Delta^2$ satisfies
$$\Delta^2 \le 8\, (N!)^{1/N}\, 2^{-R}.$$ -/
theorem gkpDistance_sq_le_eight_mul_factorial_rpow {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {R : ℝ}
    (hΩ : Ω.det = 1) (hM : |M.det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ))) :
    gkpDistance hN Ω M ^ 2 ≤ 8 * ((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) * (2 : ℝ) ^ (-R) := by
  have hvol := minkowski_ball_volume_le_covolume hN hΩ hM
  rw [Real.Gamma_nat_eq_factorial] at hvol
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hpi_pos : (0 : ℝ) < Real.pi ^ N := pow_pos Real.pi_pos N
  have h1 : (gkpDistance hN Ω M / 2) ^ (2 * N) ≤
      (N.factorial : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-R * (N : ℝ))) := by
    rw [div_le_iff₀ hfac_pos] at hvol
    have h2pi : (2 * Real.pi) ^ N * (2 : ℝ) ^ (-R * (N : ℝ)) * (N.factorial : ℝ) =
        Real.pi ^ N * ((N.factorial : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-R * (N : ℝ)))) := by
      rw [mul_pow]
      ring
    rw [h2pi] at hvol
    exact le_of_mul_le_mul_left hvol hpi_pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hΔ_nonneg : 0 ≤ gkpDistance hN Ω M :=
    ZLattice.successiveMin_nonneg _ _ _
  have hpow_lhs : (gkpDistance hN Ω M / 2) ^ (2 * N) =
      ((gkpDistance hN Ω M / 2) ^ 2) ^ N := by
    rw [← pow_mul]
  rw [hpow_lhs] at h1
  have hrpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  have hlhs : (((gkpDistance hN Ω M / 2) ^ 2) ^ N) ^ ((1 : ℝ) / (N : ℝ)) =
      gkpDistance hN Ω M ^ 2 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hN_ne, Real.rpow_one, div_pow]
    norm_num
  have hrhs : ((N.factorial : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-R * (N : ℝ)))) ^
      ((1 : ℝ) / (N : ℝ)) =
      (N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * (2 * (2 : ℝ) ^ (-R)) := by
    have hexp : -R * (N : ℝ) * (1 / (N : ℝ)) = -R := by field_simp [hN_ne]
    rw [Real.mul_rpow hfac_pos.le (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_one_div_cancel hN_ne, Real.rpow_one,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hexp]
  rw [hlhs, hrhs] at hrpow
  linarith

/-- Effective Stirling lower bound $(N!)^{1/N} \ge N / e$ for all $N \ge 1$
(Theorem 2 proof, line 230). -/
theorem div_exp_le_factorial_rpow {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / Real.exp 1 ≤ (N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hst := Stirling.le_factorial_stirling N
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (N : ℝ)) := by
    rw [Real.one_le_sqrt]
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.two_le_pi]
  have hpow : ((N : ℝ) / Real.exp 1) ^ N ≤ (N.factorial : ℝ) := by
    calc ((N : ℝ) / Real.exp 1) ^ N
        = 1 * ((N : ℝ) / Real.exp 1) ^ N := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N := by
          gcongr
      _ ≤ (N.factorial : ℝ) := hst
  have hrpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hN_ne, Real.rpow_one] at hrpow

/-- Effective Stirling upper bound $(N!)^{1/N} \le (N / e) (e \sqrt{N})^{1/N}$ for all $N \ge 1$,
derived from antitonicity of the Stirling sequence (`Stirling.stirlingSeq'_antitone`). -/
theorem factorial_rpow_le_div_exp_mul {N : ℕ} (hN : 0 < N) :
    (N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤
      ((N : ℝ) / Real.exp 1) * (Real.exp 1 * Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hant : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hant
  have hden_pos : 0 < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
      (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by positivity
  rw [div_le_iff₀ hden_pos] at hant
  have hfac_le : ((k + 1).factorial : ℝ) ≤
      (Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
        (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    calc ((k + 1).factorial : ℝ)
        ≤ Real.exp 1 / Real.sqrt 2 *
            (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
              (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := hant
      _ = (Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
            (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h2 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [h2]
  have hN_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hfac_le
    (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) / Real.exp 1) (k + 1),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hN_ne, Real.rpow_one,
    mul_comm] at hrpow
  exact hrpow

/-- **Effective Stirling Form of the Minkowski Rate--Distance Bound (Theorem 2, Eq. (6), line
221)**: for any $N$-mode GKP code ($N \ge 1$) with logical
dimension $\mathcal{D} = 2^{R N}$,
$$\Delta^2 \le \frac{8}{e}\, N\, 2^{-R}\, (e \sqrt{N})^{1/N}.$$ -/
theorem gkpDistance_sq_le_stirling_bound {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {R : ℝ}
    (hΩ : Ω.det = 1) (hM : |M.det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ))) :
    gkpDistance hN Ω M ^ 2 ≤
      (8 / Real.exp 1) * (N : ℝ) * (2 : ℝ) ^ (-R) *
        (Real.exp 1 * Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ)) := by
  have h1 := gkpDistance_sq_le_eight_mul_factorial_rpow hN hΩ hM
  have h2 := factorial_rpow_le_div_exp_mul hN
  calc gkpDistance hN Ω M ^ 2
      ≤ 8 * ((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) * (2 : ℝ) ^ (-R) := h1
    _ ≤ 8 * (((N : ℝ) / Real.exp 1) *
          (Real.exp 1 * Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ))) * (2 : ℝ) ^ (-R) := by
        gcongr
    _ = (8 / Real.exp 1) * (N : ℝ) * (2 : ℝ) ^ (-R) *
          (Real.exp 1 * Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ)) := by
        ring

/-- **Headline Theorem 2 (Exact Finite-$N$ Form under GKP Symplectic Integrality, lines
218–231)**: for any $N$-mode GKP code ($N \ge 1$) with generator
matrix $M$ satisfying $M^T \Omega M = 2\pi K$ for an integer matrix $K$, $\det(\Omega) = 1$, and
logical dimension $\mathcal{D} = \sqrt{\det K} = 2^{R N}$,
$$\Delta^2 \le 8\, (N!)^{1/N}\, 2^{-R}.$$ -/
theorem minkowski_rate_distance_bound_factorial {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    {K : Matrix (Fin (2 * N)) (Fin (2 * N)) ℤ} {R : ℝ}
    (hΩ : Ω.det = 1) (hrel : Mᵀ * Ω * M = (2 * Real.pi) • K.map Int.cast)
    (hK : Real.sqrt (K.det : ℝ) = (2 : ℝ) ^ (R * (N : ℝ))) :
    gkpDistance hN Ω M ^ 2 ≤ 8 * ((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) * (2 : ℝ) ^ (-R) := by
  have hKdet : (K.map (Int.cast : ℤ → ℝ)).det = (K.det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix K).det = _
    rw [← RingHom.map_det]
    rfl
  have hM := abs_det_of_gkp_symplectic_relation hΩ hrel (by rw [hKdet]; exact hK)
  exact gkpDistance_sq_le_eight_mul_factorial_rpow hN hΩ hM

/-- **Headline Theorem 2 (Effective Stirling Form under GKP Symplectic Integrality, Eq. (6),
lines 218–231)**: under the GKP symplectic integrality relation
$M^T \Omega M = 2\pi K$ with $\det(\Omega) = 1$ and $\sqrt{\det K} = 2^{R N}$,
$$\Delta^2 \le \frac{8}{e}\, N\, 2^{-R}\, (e \sqrt{N})^{1/N},$$
where the multiplicative correction factor $(e \sqrt{N})^{1/N} \to 1$ as $N \to \infty$
(`tendsto_stirling_factor_one`). -/
theorem minkowski_rate_distance_bound_stirling {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    {K : Matrix (Fin (2 * N)) (Fin (2 * N)) ℤ} {R : ℝ}
    (hΩ : Ω.det = 1) (hrel : Mᵀ * Ω * M = (2 * Real.pi) • K.map Int.cast)
    (hK : Real.sqrt (K.det : ℝ) = (2 : ℝ) ^ (R * (N : ℝ))) :
    gkpDistance hN Ω M ^ 2 ≤
      (8 / Real.exp 1) * (N : ℝ) * (2 : ℝ) ^ (-R) *
        (Real.exp 1 * Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ)) := by
  have hKdet : (K.map (Int.cast : ℤ → ℝ)).det = (K.det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix K).det = _
    rw [← RingHom.map_det]
    rfl
  have hM := abs_det_of_gkp_symplectic_relation hΩ hrel (by rw [hKdet]; exact hK)
  exact gkpDistance_sq_le_stirling_bound hN hΩ hM

/-- The effective Stirling correction factor $(e \sqrt{N})^{1/N}$ converges to $1$ as
$N \to \infty$, justifying the asymptotic bound $\Delta^2 \lesssim \frac{8}{e} N 2^{-R}$
(Theorem 2, Eq. (6), lines 221, 230). -/
theorem tendsto_stirling_factor_one :
    Filter.Tendsto
      (fun N : ℕ ↦ (Real.exp 1 * Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ)))
      Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlog_div :
      Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hexp_arg : Filter.Tendsto
      (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) + (1 / 2 : ℝ) * (Real.log (N : ℝ) / (N : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using hinv.add (hlog_div.const_mul (1 / 2 : ℝ))
  have hexp : Filter.Tendsto
      (fun N : ℕ ↦ Real.exp ((1 : ℝ) / (N : ℝ) + (1 / 2 : ℝ) * (Real.log (N : ℝ) / (N : ℝ))))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hexp_arg
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbase : 0 < Real.exp 1 * Real.sqrt (N : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hbase, Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr hNpos).ne',
    Real.log_exp, Real.log_sqrt hNpos.le]
  congr 1
  ring

/-- Asymptotic form of Theorem 2 (Eq. (6), lines 221, 230): for any
$\varepsilon > 0$, for all sufficiently large $N \ge N_0$ and every $N$-mode GKP code satisfying
$M^T \Omega M = 2\pi K$ with $\det \Omega = 1$ and $\sqrt{\det K} = 2^{R N}$,
$$\Delta^2 \le (1 + \varepsilon)\, \frac{8}{e}\, N\, 2^{-R}.$$ -/
theorem minkowski_rate_distance_bound_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄ (hN : 0 < N), N₀ ≤ N →
      ∀ {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
        {K : Matrix (Fin (2 * N)) (Fin (2 * N)) ℤ} {R : ℝ},
        Ω.det = 1 → Mᵀ * Ω * M = (2 * Real.pi) • K.map Int.cast →
        Real.sqrt (K.det : ℝ) = (2 : ℝ) ^ (R * (N : ℝ)) →
        gkpDistance hN Ω M ^ 2 ≤ (1 + ε) * ((8 / Real.exp 1) * (N : ℝ) * (2 : ℝ) ^ (-R)) := by
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.exp 1 * Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ)) ≤ 1 + ε :=
    (tendsto_stirling_factor_one.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun N hN hle Ω M K R hΩ hrel hK ↦ ?_⟩
  have hst := minkowski_rate_distance_bound_stirling hN hΩ hrel hK
  have hfac := hN₀ N hle
  have hbase : 0 ≤ (8 / Real.exp 1) * (N : ℝ) * (2 : ℝ) ^ (-R) := by positivity
  calc gkpDistance hN Ω M ^ 2
      ≤ (8 / Real.exp 1) * (N : ℝ) * (2 : ℝ) ^ (-R) *
          (Real.exp 1 * Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ)) := hst
    _ ≤ (8 / Real.exp 1) * (N : ℝ) * (2 : ℝ) ^ (-R) * (1 + ε) :=
        mul_le_mul_of_nonneg_left hfac hbase
    _ = (1 + ε) * ((8 / Real.exp 1) * (N : ℝ) * (2 : ℝ) ^ (-R)) := mul_comm _ _

/-- Asymptotic Stirling equivalence $(N!)^{1/N} \sim N / e$, formalized as
$(N!)^{1/N} / (N / e) \to 1$ as $N \to \infty$ (Theorem 2 proof, line 230). -/
theorem tendsto_factorial_rpow_div_div_exp :
    Filter.Tendsto
      (fun N : ℕ ↦ ((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) / ((N : ℝ) / Real.exp 1))
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_stirling_factor_one
    ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hpos : 0 < (N : ℝ) / Real.exp 1 := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact (one_le_div hpos).mpr (div_exp_le_factorial_rpow (by omega))
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hpos : 0 < (N : ℝ) / Real.exp 1 := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    rw [div_le_iff₀ hpos, mul_comm]
    exact factorial_rpow_le_div_exp_mul (by omega)

/-- For the SBW-GKP logarithmic rate $R_n = \frac{1}{2} \log_2 N_n$ ($N_n = 2^n$), the leading
Minkowski capacity ceiling $\frac{8}{e} N_n 2^{-R_n}$ scales as $\frac{8}{e} \sqrt{N_n}$
(line 233; Table I, line 393). -/
theorem sbw_minkowski_ceiling_eq_sqrt_numModes (n : ℕ) :
    (8 / Real.exp 1) * (numModes n : ℝ) * (2 : ℝ) ^ (-encodingRate n) =
      (8 / Real.exp 1) * Real.sqrt (numModes n : ℝ) := by
  rw [encodingRate_eq_half_depth, numModes_def, Nat.cast_pow, Nat.cast_ofNat]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_one_div]
  have hpow : ((2 : ℝ) ^ n) * (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hsqrt, mul_assoc, ← neg_div, hpow]

/-- Canonical equivalence between `PhaseIdx n` and `Fin (2 * numModes n)`. -/
def phaseTwoMulModesEquiv (n : ℕ) : PhaseIdx n ≃ Fin (2 * numModes n) :=
  (phaseFinEquiv n).trans (finCongr (by rw [numModes_def, pow_succ']))

/-- The real symplectic form $\Omega_{2^m}$ reindexed on `Fin (2 * numModes n)`. -/
def sympFormRealFin (n : ℕ) : Matrix (Fin (2 * numModes n)) (Fin (2 * numModes n)) ℝ :=
  Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n) (sympFormReal n)

/-- Definitional unfolding of `sympFormRealFin`. -/
theorem sympFormRealFin_def (n : ℕ) :
    sympFormRealFin n =
      Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n) (sympFormReal n) := by rfl

/-- The physical SBW-GKP generator $\tilde{M}_m = \sqrt{2\pi}\, G_m$ reindexed on
`Fin (2 * numModes n)`. -/
noncomputable def gkpGeneratorFin (n : ℕ) :
    Matrix (Fin (2 * numModes n)) (Fin (2 * numModes n)) ℝ :=
  Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n) (gkpGenerator n)

/-- Definitional unfolding of `gkpGeneratorFin`. -/
theorem gkpGeneratorFin_def (n : ℕ) :
    gkpGeneratorFin n =
      Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n) (gkpGenerator n) := by rfl

/-- Unit determinant of `sympFormRealFin`: $\det(\Omega_{2N}) = 1$. -/
@[simp]
theorem det_sympFormRealFin (n : ℕ) : (sympFormRealFin n).det = 1 := by
  rw [sympFormRealFin, det_reindex_self, det_sympFormReal]

/-- Exact determinant formula for the physical SBW-GKP generator `gkpGeneratorFin`:
$|\det(\tilde{M}_m)| = (2\pi)^{N_m} 2^{R_m N_m}$, instantiating the determinant hypothesis of
Theorem 2 on the constructed SBW-GKP code family. -/
theorem abs_det_gkpGeneratorFin (n : ℕ) :
    |(gkpGeneratorFin n).det| =
      (2 * Real.pi) ^ numModes n * (2 : ℝ) ^ (encodingRate n * (numModes n : ℝ)) := by
  rw [gkpGeneratorFin, det_reindex_self, gkpGenerator_def, det_smul, card_phaseIdx,
    det_sbwGeneratorReal, abs_mul,
    abs_of_pos (by positivity : 0 < Real.sqrt (2 * Real.pi) ^ 2 ^ (n + 1)),
    abs_of_pos (by positivity : 0 < (2 : ℝ) ^ logicalQubits n),
    ← logicalDimension_eq_two_pow, logicalDimension_eq_two_rpow_rate_mul_modes]
  congr 1
  rw [pow_succ', pow_mul, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi), numModes_def]

/-- Concrete instantiation of the Minkowski rate--distance bound (Theorem 2) on the constructed
SBW-GKP code family `(sympFormRealFin n,
gkpGeneratorFin n)` at every recursion depth $n \ge 0$ ($m = n + 1 \ge 1$). -/
theorem sbw_gkpDistance_sq_le_eight_mul_factorial_rpow (n : ℕ) :
    gkpDistance (numModes_pos n) (sympFormRealFin n) (gkpGeneratorFin n) ^ 2 ≤
      8 * (((numModes n).factorial : ℝ) ^ ((1 : ℝ) / (numModes n : ℝ))) *
        (2 : ℝ) ^ (-encodingRate n) :=
  gkpDistance_sq_le_eight_mul_factorial_rpow (numModes_pos n)
    (det_sympFormRealFin n) (abs_det_gkpGeneratorFin n)

/-! ## 2. Canonical `QuantumInformation.sympForm` Bridge -/

/-- Entrywise identification of `sympFormReal n` via `phaseModeEquiv n` with the single-mode
canonical symplectic block `QuantumInformation.omegaBlock` (line 152). -/
theorem sympFormReal_apply_phaseModeEquiv (n : ℕ) (j k : ModeIdx n) (a b : Fin 2) :
    sympFormReal n ((phaseModeEquiv n).symm (j, a)) ((phaseModeEquiv n).symm (k, b)) =
      if j = k then QuantumInformation.omegaBlock a b else 0 := by
  induction n with
  | zero =>
    cases j
    cases k
    have ha : (phaseModeEquiv 0).symm ((), a) = a := phaseModeEquiv_zero_symm () a
    have hb : (phaseModeEquiv 0).symm ((), b) = b := phaseModeEquiv_zero_symm () b
    rw [ha, hb]
    fin_cases a <;> fin_cases b <;>
      simp [sympFormReal_def, sympForm_zero, QuantumInformation.omegaBlock_apply]
  | succ n ih =>
    cases j with
    | inl j =>
      cases k with
      | inl k =>
        rw [phaseModeEquiv_succ_symm_inl, phaseModeEquiv_succ_symm_inl, sympFormReal_def,
          Matrix.map_apply, sympForm_succ, Matrix.fromBlocks_apply₁₁]
        simpa [sympFormReal_def] using ih j k
      | inr k =>
        rw [phaseModeEquiv_succ_symm_inl, phaseModeEquiv_succ_symm_inr, sympFormReal_def,
          Matrix.map_apply, sympForm_succ, Matrix.fromBlocks_apply₁₂]
        simp
    | inr j =>
      cases k with
      | inl k =>
        rw [phaseModeEquiv_succ_symm_inr, phaseModeEquiv_succ_symm_inl, sympFormReal_def,
          Matrix.map_apply, sympForm_succ, Matrix.fromBlocks_apply₂₁]
        simp
      | inr k =>
        rw [phaseModeEquiv_succ_symm_inr, phaseModeEquiv_succ_symm_inr, sympFormReal_def,
          Matrix.map_apply, sympForm_succ, Matrix.fromBlocks_apply₂₂]
        simpa [sympFormReal_def] using ih j k

/-- Canonical identification of `sympFormReal n` with the interleaved multi-mode symplectic form
`QuantumInformation.sympForm (ModeIdx n)` via `phaseModeEquiv n` (line 152). -/
theorem sympFormReal_eq_reindex_quantumInformation (n : ℕ) :
    sympFormReal n =
      Matrix.reindex (phaseModeEquiv n).symm (phaseModeEquiv n).symm
        (QuantumInformation.sympForm (ModeIdx n)) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    QuantumInformation.sympForm_apply]
  have hi : (phaseModeEquiv n).symm ((phaseModeEquiv n i).1, (phaseModeEquiv n i).2) = i :=
    (phaseModeEquiv n).symm_apply_apply i
  have hj : (phaseModeEquiv n).symm ((phaseModeEquiv n j).1, (phaseModeEquiv n j).2) = j :=
    (phaseModeEquiv n).symm_apply_apply j
  conv_lhs => rw [← hi, ← hj]
  exact sympFormReal_apply_phaseModeEquiv n (phaseModeEquiv n i).1 (phaseModeEquiv n j).1
    (phaseModeEquiv n i).2 (phaseModeEquiv n j).2

/-! ## 3. Canonical `ZLattice.dual` Bridge and GKP Stabilizer Containment -/

private lemma inner_euclideanSpace_eq_dotProduct {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ = dotProduct x.ofLp y.ofLp := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- Canonical identification of the symplectic dual lattice `gkpDualLattice Ω M` with the Euclidean
dual lattice `ZLattice.dual M.euclideanColLattice` via the rescaled symplectic rotation
$x \mapsto (2\pi)^{-1} \Omega^T x$ (Theorem 2 proof, line 226). -/
theorem mem_gkpDualLattice_iff_mem_dual {N : ℕ}
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    (hΩ : Ωᵀ * Ω = 1) (hM : M.det ≠ 0) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    x ∈ gkpDualLattice Ω M ↔
      (2 * Real.pi)⁻¹ • WithLp.toLp 2 (Ωᵀ *ᵥ x.ofLp) ∈ ZLattice.dual M.euclideanColLattice := by
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  constructor
  · intro hx
    rw [gkpDualLattice_def, Matrix.mem_euclideanColLattice_iff] at hx
    obtain ⟨z, rfl⟩ := hx
    rw [ZLattice.mem_dual]
    intro y hy
    rw [Matrix.mem_euclideanColLattice_iff] at hy
    obtain ⟨w, rfl⟩ := hy
    refine ⟨dotProduct z w, ?_⟩
    rw [inner_euclideanSpace_eq_dotProduct]
    have hlhs :
        ((2 * Real.pi)⁻¹ •
          WithLp.toLp 2 (Ωᵀ *ᵥ (gkpDualMatrix Ω M *ᵥ fun j ↦ (z j : ℝ)))).ofLp =
        (M⁻¹)ᵀ *ᵥ fun j ↦ (z j : ℝ) := by
      rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, gkpDualMatrix_def, smul_mulVec, mulVec_smul,
        smul_smul, inv_mul_cancel₀ h2pi, one_smul, mulVec_mulVec, ← Matrix.mul_assoc, hΩ,
        Matrix.one_mul]
    rw [hlhs, WithLp.ofLp_toLp, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
      Matrix.nonsing_inv_mul M hMunit, one_mulVec]
    simp [dotProduct]
  · intro hx
    set v : EuclideanSpace ℝ (Fin (2 * N)) := (2 * Real.pi)⁻¹ • WithLp.toLp 2 (Ωᵀ *ᵥ x.ofLp)
    have hcol : ∀ j : Fin (2 * N), ∃ m : ℤ, ⟪v, WithLp.toLp 2 (M.col j)⟫ = (m : ℝ) := by
      intro j
      apply (ZLattice.mem_dual).mp hx
      rw [Matrix.euclideanColLattice_def]
      exact Submodule.subset_span ⟨j, rfl⟩
    choose z hz using hcol
    rw [gkpDualLattice_def, Matrix.mem_euclideanColLattice_iff]
    refine ⟨z, ?_⟩
    have hMv : (fun j ↦ (z j : ℝ)) = Mᵀ *ᵥ v.ofLp := by
      ext j
      rw [← hz j, inner_euclideanSpace_eq_dotProduct, WithLp.ofLp_toLp]
      simp [mulVec, dotProduct, Matrix.col_apply, mul_comm]
    apply (WithLp.ofLp_injective 2)
    rw [WithLp.ofLp_toLp, hMv, gkpDualMatrix_def, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      ← transpose_mul, Matrix.mul_nonsing_inv M hMunit, transpose_one, Matrix.mul_one]
    change (2 * Real.pi) • (Ω *ᵥ ((2 * Real.pi)⁻¹ • (Ωᵀ *ᵥ x.ofLp))) = x.ofLp
    have hΩdet : IsUnit Ω.det := by
      have hdet := congrArg Matrix.det hΩ
      rw [det_mul, det_transpose, det_one] at hdet
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ by
        rw [h0, zero_mul] at hdet
        exact zero_ne_one hdet
    have hΩ_right : Ω * Ωᵀ = 1 := by
      have hinv : Ωᵀ = Ω⁻¹ := by
        calc Ωᵀ = Ωᵀ * (Ω * Ω⁻¹) := by rw [Matrix.mul_nonsing_inv Ω hΩdet, Matrix.mul_one]
          _ = (Ωᵀ * Ω) * Ω⁻¹ := by rw [Matrix.mul_assoc]
          _ = Ω⁻¹ := by rw [hΩ, Matrix.one_mul]
      rw [hinv, Matrix.mul_nonsing_inv Ω hΩdet]
    rw [mulVec_smul, smul_smul, mul_inv_cancel₀ h2pi, one_smul, mulVec_mulVec,
      hΩ_right, one_mulVec]

/-- Symplectic pairing characterization of the dual lattice $\Lambda^\perp$:
$x \in \Lambda^\perp$ if and only if $y^T \Omega x \in 2\pi \mathbb{Z}$ for every stabilizer
lattice vector $y \in \Lambda$ (Theorem 1 / Theorem 2, lines 203, 226). -/
theorem mem_gkpDualLattice_iff_symp_pairing {N : ℕ}
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    (hΩ : Ωᵀ * Ω = 1) (hΩ_skew : Ωᵀ = -Ω) (hM : M.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin (2 * N))) :
    x ∈ gkpDualLattice Ω M ↔
      ∀ y ∈ M.euclideanColLattice,
        ∃ k : ℤ, dotProduct y.ofLp (Ω *ᵥ x.ofLp) = 2 * Real.pi * (k : ℝ) := by
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  rw [mem_gkpDualLattice_iff_mem_dual hΩ hM, ZLattice.mem_dual]
  constructor
  · intro hx y hy
    obtain ⟨m, hm⟩ := hx y hy
    refine ⟨-m, ?_⟩
    rw [inner_euclideanSpace_eq_dotProduct, WithLp.ofLp_smul, WithLp.ofLp_toLp, hΩ_skew,
      neg_mulVec, smul_dotProduct, neg_dotProduct, smul_eq_mul, dotProduct_comm] at hm
    have hmul := congrArg (fun t ↦ -(2 * Real.pi) * t) hm
    dsimp only at hmul
    have hlhs : -(2 * Real.pi) * ((2 * Real.pi)⁻¹ * -dotProduct y.ofLp (Ω *ᵥ x.ofLp)) =
        dotProduct y.ofLp (Ω *ᵥ x.ofLp) := by
      field_simp [h2pi]
    rw [hlhs] at hmul
    rw [hmul, Int.cast_neg]
    ring
  · intro hx y hy
    obtain ⟨k, hk⟩ := hx y hy
    refine ⟨-k, ?_⟩
    rw [inner_euclideanSpace_eq_dotProduct, WithLp.ofLp_smul, WithLp.ofLp_toLp, hΩ_skew,
      neg_mulVec, smul_dotProduct, neg_dotProduct, smul_eq_mul, dotProduct_comm, hk,
      Int.cast_neg]
    field_simp [h2pi]

/-- Stabilizer-lattice containment $\Lambda \subseteq \Lambda^\perp$: any GKP stabilizer generator
$M$ satisfying the symplectic integrality relation $M^T \Omega M = 2\pi K$ with integer matrix $K$
generates a lattice contained in its symplectic dual lattice (Theorem 1 / Theorem 2, lines 174,
226). -/
theorem euclideanColLattice_le_gkpDualLattice_of_gkp_symplectic {N : ℕ}
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    {K : Matrix (Fin (2 * N)) (Fin (2 * N)) ℤ}
    (hΩ : Ωᵀ * Ω = 1) (hΩ_skew : Ωᵀ = -Ω) (hM : M.det ≠ 0)
    (hrel : Mᵀ * Ω * M = (2 * Real.pi) • K.map Int.cast) :
    M.euclideanColLattice ≤ gkpDualLattice Ω M := by
  intro x hx
  rw [mem_gkpDualLattice_iff_symp_pairing hΩ hΩ_skew hM]
  intro y hy
  rw [Matrix.mem_euclideanColLattice_iff] at hx hy
  obtain ⟨z₂, rfl⟩ := hx
  obtain ⟨z₁, rfl⟩ := hy
  refine ⟨dotProduct z₁ (K *ᵥ z₂), ?_⟩
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec,
    ← Matrix.mul_assoc, hrel, ← dotProduct_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hmap : (K.map (Int.cast : ℤ → ℝ) *ᵥ fun i ↦ (z₂ i : ℝ)) =
      fun i ↦ ((K *ᵥ z₂) i : ℝ) := by
    ext i
    simp [mulVec, dotProduct]
  rw [hmap]
  simp [dotProduct]

/-! ## 4. SBW-GKP Instantiations of `sbwOverlapFin`, Containment, and Stirling Bound -/

/-- The normalized symplectic overlap matrix $K_m$ reindexed on `Fin (2 * numModes n)`. -/
def sbwOverlapFin (n : ℕ) : Matrix (Fin (2 * numModes n)) (Fin (2 * numModes n)) ℤ :=
  Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n) (sbwOverlap n)

/-- Definitional unfolding of `sbwOverlapFin`. -/
theorem sbwOverlapFin_def (n : ℕ) :
    sbwOverlapFin n =
      Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n) (sbwOverlap n) := by rfl

/-- Strict positivity of $\det(K_m)$ for the reindexed SBW overlap matrix `sbwOverlapFin`. -/
theorem det_sbwOverlapFin_pos (n : ℕ) : 0 < (sbwOverlapFin n).det := by
  rw [sbwOverlapFin_def, det_reindex_self]
  exact det_sbwOverlap_pos n

/-- Logical dimension identity $\sqrt{\det(K_m)} = 2^{R_m N_m}$ for the reindexed SBW overlap
matrix `sbwOverlapFin` (Corollary 1 / Theorem 2, lines 207, 219). -/
theorem sqrt_det_sbwOverlapFin_eq (n : ℕ) :
    Real.sqrt ((sbwOverlapFin n).det : ℝ) = (2 : ℝ) ^ (encodingRate n * (numModes n : ℝ)) := by
  rw [sbwOverlapFin_def, det_reindex_self, ← logicalDimension_def,
    logicalDimension_eq_two_rpow_rate_mul_modes]

/-- Symplectic integrality of the reindexed physical SBW-GKP generator `gkpGeneratorFin`:
$\tilde{M}_m^T \Omega_{2N_m} \tilde{M}_m = 2\pi K_m$ on `Fin (2 * numModes n)` (Theorem 1 /
Theorem 2, lines 174, 219). -/
theorem gkpGeneratorFin_symplectic_overlap (n : ℕ) :
    (gkpGeneratorFin n)ᵀ * sympFormRealFin n * gkpGeneratorFin n =
      (2 * Real.pi) • (sbwOverlapFin n).map Int.cast := by
  rw [gkpGeneratorFin_def, sympFormRealFin_def, sbwOverlapFin_def]
  have hT : (Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n)
      (gkpGenerator n))ᵀ =
      Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n) (gkpGenerator n)ᵀ := by
    ext i j
    rfl
  rw [hT, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, submatrix_mul_equiv, gkpGenerator_symplectic_overlap]
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Stabilizer-lattice containment $\Lambda_m \subseteq \Lambda_m^\perp$ for the constructed
SBW-GKP code family at every recursion depth $n \ge 0$ ($m = n + 1 \ge 1$). -/
theorem sbw_gkpLattice_le_gkpDualLattice (n : ℕ) :
    (gkpGeneratorFin n).euclideanColLattice ≤
      gkpDualLattice (sympFormRealFin n) (gkpGeneratorFin n) := by
  have hΩ_skew : (sympFormRealFin n)ᵀ = -sympFormRealFin n := by
    ext i j
    simp only [sympFormRealFin_def, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    have h := congrFun (congrFun (transpose_sympFormReal n)
      ((phaseTwoMulModesEquiv n).symm i)) ((phaseTwoMulModesEquiv n).symm j)
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hΩ : (sympFormRealFin n)ᵀ * sympFormRealFin n = 1 := by
    rw [sympFormRealFin_def]
    have hT : (Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n)
        (sympFormReal n))ᵀ =
        Matrix.reindex (phaseTwoMulModesEquiv n) (phaseTwoMulModesEquiv n) (sympFormReal n)ᵀ := by
      ext i j
      rfl
    rw [hT, reindex_apply, reindex_apply, submatrix_mul_equiv, transpose_sympFormReal_mul_self]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply]
  have hM : (gkpGeneratorFin n).det ≠ 0 := by
    rw [← abs_ne_zero, abs_det_gkpGeneratorFin]
    positivity
  exact euclideanColLattice_le_gkpDualLattice_of_gkp_symplectic hΩ hΩ_skew hM
    (gkpGeneratorFin_symplectic_overlap n)

/-- Concrete instantiation of the effective Stirling Minkowski rate--distance bound (Theorem 2,
Eq. (6), lines 221, 233) on the constructed SBW-GKP code family,
yielding $\Delta_m^2 \le \frac{8}{e} \sqrt{N_m}\, (e \sqrt{N_m})^{1/N_m}$. -/
theorem sbw_gkpDistance_sq_le_stirling_bound (n : ℕ) :
    gkpDistance (numModes_pos n) (sympFormRealFin n) (gkpGeneratorFin n) ^ 2 ≤
      (8 / Real.exp 1) * Real.sqrt (numModes n : ℝ) *
        (Real.exp 1 * Real.sqrt (numModes n : ℝ)) ^ ((1 : ℝ) / (numModes n : ℝ)) := by
  have h := minkowski_rate_distance_bound_stirling (numModes_pos n)
    (det_sympFormRealFin n) (gkpGeneratorFin_symplectic_overlap n)
    (sqrt_det_sbwOverlapFin_eq n)
  rwa [sbw_minkowski_ceiling_eq_sqrt_numModes n] at h

/-- The fundamental cell covolume of the primal GKP stabilizer lattice
$\Lambda = M \mathbb{Z}^{2N}$ equals $V_{\mathrm{cell}}(\Lambda) = |\det M| = (2\pi)^N 2^{R N}$
(Corollary 1, line 210; Theorem 2 proof, line 226). -/
theorem covolume_gkpLattice {N : ℕ} {M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {R : ℝ}
    (hM : |M.det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ))) :
    ZLattice.covolume M.euclideanColLattice volume =
      (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ)) := by
  have hdet_ne : M.det ≠ 0 := by
    rw [← abs_ne_zero, hM]
    positivity
  rw [Matrix.covolume_euclideanColLattice hdet_ne, hM]

/-- Ratio of the primal and symplectic dual fundamental cell covolumes
$V_{\mathrm{cell}}(\Lambda) / V_{\mathrm{cell}}(\Lambda^\perp) = \mathcal{D}^2 = 2^{2 R N}$
(Corollary 1, line 210; Theorem 2 proof, line 226). -/
theorem covolume_gkpLattice_div_covolume_gkpDualLattice {N : ℕ}
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {R : ℝ}
    (hΩ : Ω.det = 1) (hM : |M.det| = (2 * Real.pi) ^ N * (2 : ℝ) ^ (R * (N : ℝ))) :
    ZLattice.covolume M.euclideanColLattice volume /
      ZLattice.covolume (gkpDualLattice Ω M) volume = (2 : ℝ) ^ (2 * R * (N : ℝ)) := by
  rw [covolume_gkpLattice hM, covolume_gkpDualLattice hΩ hM]
  have hpi_ne : (2 * Real.pi) ^ N ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpi_ne, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Logical GKP code distance $\Delta_{\mathrm{logical}} = \inf_{\mathbf{x} \in \Lambda^\perp
\setminus \Lambda} \|\mathbf{x}\|$ over nontrivial dual lattice vectors (line 152). -/
noncomputable def gkpLogicalDistance {N : ℕ}
    (Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ gkpDualLattice Ω M, x ∉ M.euclideanColLattice ∧ ‖x‖ = r}

/-- Definitional unfolding of `gkpLogicalDistance`. -/
theorem gkpLogicalDistance_def {N : ℕ}
    (Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    gkpLogicalDistance Ω M =
      sInf {r : ℝ | ∃ x ∈ gkpDualLattice Ω M, x ∉ M.euclideanColLattice ∧ ‖x‖ = r} := by rfl

/-- The shortest nonzero dual vector norm `gkpDistance` always lower-bounds the logical distance
`gkpLogicalDistance` whenever $\Lambda^\perp \setminus \Lambda$ is nonempty. -/
theorem gkpDistance_le_gkpLogicalDistance {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hdet : (gkpDualMatrix Ω M).det ≠ 0)
    (hne : ∃ x ∈ gkpDualLattice Ω M, x ∉ M.euclideanColLattice) :
    gkpDistance hN Ω M ≤ gkpLogicalDistance Ω M := by
  rcases hne with ⟨x₀, hx₀, hx₀_not⟩
  refine le_csInf ⟨‖x₀‖, x₀, hx₀, hx₀_not, rfl⟩ ?_
  rintro r ⟨x, hx, hx_not, rfl⟩
  exact gkpDistance_le_norm_of_mem_gkpDualLattice_diff hN hdet hx hx_not

/-- For any non-degenerate GKP code whose nonzero stabilizer vectors have norm strictly greater
than $\lambda_1(\Lambda^\perp)$, `gkpLogicalDistance` coincides with `gkpDistance`. -/
theorem gkpDistance_eq_gkpLogicalDistance_of_primal_gt {N : ℕ} (hN : 0 < N)
    {Ω M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hdet : (gkpDualMatrix Ω M).det ≠ 0)
    (hprimal : ∀ y ∈ M.euclideanColLattice, y ≠ 0 → gkpDistance hN Ω M < ‖y‖) :
    gkpDistance hN Ω M = gkpLogicalDistance Ω M := by
  obtain ⟨x, hx, hx_ne, hx_eq⟩ := exists_mem_gkpDualLattice_norm_eq_gkpDistance hN hdet
  have hx_not : x ∉ M.euclideanColLattice := fun hx_mem ↦
    (hprimal x hx_mem hx_ne).ne hx_eq.symm
  refine le_antisymm (gkpDistance_le_gkpLogicalDistance hN hdet ⟨x, hx, hx_not⟩) ?_
  rw [← hx_eq]
  exact csInf_le ⟨0, by rintro r ⟨y, _, _, rfl⟩; exact norm_nonneg y⟩ ⟨x, hx, hx_not, rfl⟩

end Papers.arxiv_2608_00601
