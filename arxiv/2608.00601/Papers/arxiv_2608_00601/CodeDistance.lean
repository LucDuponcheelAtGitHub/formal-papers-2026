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

public import Papers.arxiv_2608_00601.DualDistance
public import Papers.arxiv_2608_00601.MinkowskiBound

/-!
# Scaled-Isoduality Identification and Constant GKP Code Distance

This module formalizes the second part of Supplemental Material Appendix B
(`sbw_gkp_arxiv_merged.tex`, lines 606–625), Remark 1 (lines 618–625), and the constant GKP code
distance $\Delta^2 = 1$ of Corollary 1 (line 207) of `arXiv:2608.00601v1`, using standard Lean
axioms:

1. **Dual Intertwining and Dual Lattice Isometry (Theorem 4 proof, line 636; Appendix B,
   lines 609–611)**:
   - Dual intertwining identity $\Phi(G_m^T u) = \mathcal{G}_m^\dagger \Phi(u)$
     (`phiMap_transpose_sbwGeneratorReal_mulVec`).
   - Isometric dual identification $\Phi(\Lambda_{\mathrm{SBW}, m}^*) = \Lambda_{\mathrm{BW}, m}^*$
     (`image_phiMap_sbwDualLattice_eq_barnesWallDualLattice`).
2. **Conway--Sloane Scaled-Isoduality (Appendix B, line 609)**:
   - Scaled-isoduality $\Lambda_{\mathrm{BW}, m}^* = c_m Q_m \Lambda_{\mathrm{BW}, m}$
     (`barnesWallDualLattice_eq_scaled_unitary_image`), with scaling factor
     $c_m = 2^{-(m-1)/2}$ and unitary operator $Q_m \in U(2^{m-1})$.
3. **Dual Transforms $\Psi_m, \Psi_m^{-1}$ and Constant GKP Code Distance $\Delta_m^2 = 1$
   (Corollary 1, line 207; Remark 1, Eq. (S8), line 622)**:
   - Bijective dual transforms `dualForwardTransform` ($\Psi_m$) and `dualInverseTransform`
     ($\Psi_m^{-1}$) mapping $\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$ onto
     $\Lambda_{\mathrm{SBW}, m}^\perp$.
   - Exact geometric cancellation $\Delta_m^2 = c_m^2 \mu(\Lambda_{\mathrm{BW}, m})^2 =
     2^{-(m-1)} \cdot 2^{m-1} = 1$: dimensionless code distance
     (`one_le_realNormSq_of_mem_sbwSympDualLattice`,
     `exists_mem_sbwSympDualLattice_realNormSq_eq_one`,
     `exists_mem_sbwSympDualLattice_diff_sbwRealLattice_realNormSq_eq_one`) and physical
     $\sqrt{2\pi}$-scaled code distance (`mem_gkpDualLattice_sbw_iff`,
     `gkpDistance_sbw_eq_sqrt_two_pi`, `gkpDistance_sbw_sq_eq_two_pi`,
     `gkpDistance_sbw_sq_div_two_pi`, `exists_mem_gkpDualLattice_diff_gkpLattice_norm_sq_eq_two_pi`,
     `gkpLogicalDistance_sbw_eq_sqrt_two_pi`, `gkpLogicalDistance_sbw_sq_div_two_pi`,
     `two_pi_le_sbw_minkowski_ceiling`).

## Main declarations

- `Papers.arxiv_2608_00601.phiMap_transpose_sympRotationReal_mulVec`,
  `Papers.arxiv_2608_00601.phiMap_transpose_sbwGeneratorReal_mulVec`,
  `Papers.arxiv_2608_00601.image_phiMap_sbwDualLattice_eq_barnesWallDualLattice`,
  `Papers.arxiv_2608_00601.barnesWallDualLattice_eq_scaled_unitary_image`:
  dual intertwining, dual lattice isometry, and Conway--Sloane scaled-isoduality.
- `Papers.arxiv_2608_00601.dualForwardTransform`,
  `Papers.arxiv_2608_00601.dualInverseTransform`,
  `Papers.arxiv_2608_00601.sbwSympDualLattice_eq_image_dualForwardTransform`:
  dual transforms $\Psi_m, \Psi_m^{-1}$ and symplectic dual image.
- `Papers.arxiv_2608_00601.one_le_realNormSq_of_mem_sbwSympDualLattice`,
  `Papers.arxiv_2608_00601.exists_mem_sbwSympDualLattice_realNormSq_eq_one`,
  `Papers.arxiv_2608_00601.exists_mem_sbwSympDualLattice_diff_sbwRealLattice_realNormSq_eq_one`,
  `Papers.arxiv_2608_00601.gkpDistance_sbw_eq_sqrt_two_pi`,
  `Papers.arxiv_2608_00601.gkpDistance_sbw_sq_eq_two_pi`,
  `Papers.arxiv_2608_00601.gkpDistance_sbw_sq_div_two_pi`,
  `Papers.arxiv_2608_00601.exists_mem_gkpDualLattice_diff_gkpLattice_norm_sq_eq_two_pi`,
  `Papers.arxiv_2608_00601.gkpLogicalDistance_sbw_eq_sqrt_two_pi`,
  `Papers.arxiv_2608_00601.gkpLogicalDistance_sbw_sq_div_two_pi`,
  `Papers.arxiv_2608_00601.sbwSympDualLattice_zero`,
  `Papers.arxiv_2608_00601.gkpDualLattice_sbw_zero`,
  `Papers.arxiv_2608_00601.gkpLogicalDistance_sbw_zero`,
  `Papers.arxiv_2608_00601.two_pi_le_sbw_minkowski_ceiling`:
  constant GKP code distance $\Delta_m^2 = 1$ (dimensionless and $\sqrt{2\pi}$-scaled).

## Source correspondence

Corresponds to `sbw_gkp_arxiv_merged.tex` (`arXiv:2608.00601v1`),
Corollary 1 (line 207), Remark 1 (lines 618–625), Theorem 4 proof (lines 630–647), and
Supplemental Material Appendix B (lines 606–612).

## Formalization notes

- At recursion level $m = 1$ ($n = 0$, $N = 1$ mode, $k_1 = 0$ logical qubits, $\mathcal{D}_1 = 1$),
  $G_1 = I_2$ generates the self-dual square GKP lattice $\Lambda_1^\perp = \Lambda_1$
  (`sbwSympDualLattice_zero`, `gkpDualLattice_sbw_zero`). Consequently
  $\Lambda_1^\perp \setminus \Lambda_1 = \emptyset$, so the nontrivial logical distance
  `gkpLogicalDistance` over $\Lambda^\perp \setminus \Lambda$ (`sbw_gkp_arxiv_merged.tex:152`)
  vanishes at $n = 0$ (`gkpLogicalDistance_sbw_zero`) and requires $n \ge 1$ ($m \ge 2$, where
  $k_m \ge 1$), while the shortest-dual-vector distance `gkpDistance` ($\lambda_1(\Lambda^\perp)$,
  line 226) equals $\sqrt{2\pi}$ ($\Delta_m^2 = 1$ in units of $2\pi$) for all $n \ge 0$
  ($m \ge 1$).
-/

public section

namespace Papers.arxiv_2608_00601

open Matrix Complex
open scoped ComplexConjugate

private lemma sum_elim_comp_inl_inr {α β γ : Type*} (f : α ⊕ β → γ) :
    Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
  funext x
  rcases x with x | x <;> rfl

/-- Action of $R_m^T = I_{2^m} - \Omega_{2^m}$ under $\Phi$:
$\Phi(R_m^T u) = (1 + i) \Phi(u)$. -/
@[simp]
theorem phiMap_transpose_sympRotationReal_mulVec (n : ℕ) (u : PhaseIdx n → ℝ) :
    phiMap n ((sympRotationReal n)ᵀ *ᵥ u) = (1 + Complex.I) • phiMap n u := by
  have hrotT : (sympRotationReal n)ᵀ = 1 - sympFormReal n := by
    rw [transpose_sympRotationReal_eq_cast, transpose_sympRotation, map_sub, map_one,
      ← sympFormReal_eq_cast]
  have hsub : (1 - sympFormReal n) *ᵥ u = u + (-1 : ℝ) • (sympFormReal n *ᵥ u) := by
    rw [sub_mulVec, one_mulVec, sub_eq_add_neg, neg_one_smul]
  rw [hrotT, hsub, phiMap_add, phiMap_smul, phiMap_sympFormReal_mulVec]
  funext j
  simp [Pi.add_apply, Pi.smul_apply, add_mul]

/-- Dual intertwining identity $\Phi(G_m^T u) = \mathcal{G}_m^\dagger \Phi(u)$ for all
$u \in \mathbb{R}^{2^m}$. -/
theorem phiMap_transpose_sbwGeneratorReal_mulVec (n : ℕ) (u : PhaseIdx n → ℝ) :
    phiMap n ((sbwGeneratorReal n)ᵀ *ᵥ u) =
      (GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)ᴴ) *ᵥ phiMap n u := by
  induction n with
  | zero =>
    have h1 : (sbwGeneratorReal 0)ᵀ = 1 := by
      have h0 : sbwGeneratorReal 0 = 1 := by
        rw [sbwGeneratorReal_def, sbwGenerator_zero]
        exact map_one (Int.castRingHom ℝ).mapMatrix
      rw [h0, transpose_one]
    have h2 : GaussianInt.toComplex.mapMatrix (complexSBWGenerator 0)ᴴ = 1 := by
      rw [complexSBWGenerator_zero, conjTranspose_one]
      exact map_one GaussianInt.toComplex.mapMatrix
    rw [h1, h2, one_mulVec, one_mulVec]
  | succ n ih =>
    have hGT : (sbwGeneratorReal (n + 1))ᵀ =
        Matrix.fromBlocks (sbwGeneratorReal n)ᵀ (sbwGeneratorReal n)ᵀ
          0 ((sbwGeneratorReal n)ᵀ * (sympRotationReal n)ᵀ) := by
      rw [sbwGeneratorReal_succ, fromBlocks_transpose, transpose_zero, transpose_mul]
    have hCH : GaussianInt.toComplex.mapMatrix (complexSBWGenerator (n + 1))ᴴ =
        Matrix.fromBlocks (GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)ᴴ)
          (GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)ᴴ)
          0 ((1 + Complex.I) • GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)ᴴ) := by
      ext (i | i) (j | j) <;>
        simp [complexSBWGenerator_succ, fromBlocks_conjTranspose]
    conv_lhs => rw [← sum_elim_comp_inl_inr u, hGT, fromBlocks_mulVec]
    have hphi : phiMap (n + 1) u =
        Sum.elim (phiMap n (u ∘ Sum.inl)) (phiMap n (u ∘ Sum.inr)) := by
      conv_lhs => rw [← sum_elim_comp_inl_inr u, phiMap_succ_elim]
    rw [hphi, hCH, fromBlocks_mulVec]
    simp only [zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
      ← mulVec_mulVec, smul_mulVec, phiMap_succ_elim, phiMap_add,
      ih (u ∘ Sum.inl), ih (u ∘ Sum.inr)]
    rw [ih ((sympRotationReal n)ᵀ *ᵥ (u ∘ Sum.inr)),
      phiMap_transpose_sympRotationReal_mulVec, mulVec_smul]

/-- **Dual Lattice Isometry $\Phi(\Lambda_{\mathrm{SBW}, m}^*) = \Lambda_{\mathrm{BW}, m}^*$
(Theorem 4 proof, line 636)**: the coordinate transformation $\Phi$ maps the Euclidean dual
$\Lambda_{\mathrm{SBW}, m}^*$ onto $\Lambda_{\mathrm{BW}, m}^*$. -/
theorem image_phiMap_sbwDualLattice_eq_barnesWallDualLattice (n : ℕ) :
    phiMap n '' sbwDualLattice n = barnesWallDualLattice n := by
  have hUH_eq : (sbwToBWUnimodular n)ᴴ = sbwToBWUnimodularInv n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstar : star (-gaussianI) = gaussianI := by
        ext <;> simp [gaussianI_def]
      rw [sbwToBWUnimodular_succ, sbwToBWUnimodularInv_succ, fromBlocks_conjTranspose,
        conjTranspose_zero, conjTranspose_smul, hstar, ih]
  have hU : (complexSBWGenerator n)ᴴ = (sbwToBWUnimodular n)ᴴ * (barnesWallGenerator n)ᴴ := by
    rw [complexSBWGenerator_eq_barnesWall_mul_unimodular, conjTranspose_mul]
  ext v
  rw [sbwDualLattice_def, barnesWallDualLattice_def]
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨z, hz⟩, rfl⟩
    have hphi := phiMap_transpose_sbwGeneratorReal_mulVec n u
    rw [hz, phiMap_intCast, hU, hUH_eq, map_mul GaussianInt.toComplex.mapMatrix,
      ← mulVec_mulVec, ← conjTranspose_barnesWallComplex] at hphi
    refine ⟨sbwToBWUnimodular n *ᵥ phiInt n z, ?_⟩
    have hmul := congrArg ((GaussianInt.toComplex.mapMatrix (sbwToBWUnimodular n)).mulVec) hphi
    rw [mulVec_mulVec, ← map_mul GaussianInt.toComplex.mapMatrix,
      sbwToBWUnimodular_mul_inv, map_one, one_mulVec] at hmul
    rw [← hmul]
    funext j
    simp [mulVec, dotProduct]
  · rintro ⟨w, hw⟩
    refine ⟨phiInv n v, ⟨phiIntInv n (sbwToBWUnimodularInv n *ᵥ w), ?_⟩, phiMap_phiInv n v⟩
    apply (phiLinearEquiv n).injective
    rw [phiLinearEquiv_apply, phiLinearEquiv_apply, phiMap_transpose_sbwGeneratorReal_mulVec,
      phiMap_phiInv, phiMap_intCast, phiInt_phiIntInv, hU, hUH_eq,
      map_mul GaussianInt.toComplex.mapMatrix, ← mulVec_mulVec,
      ← conjTranspose_barnesWallComplex, hw]
    funext j
    simp [mulVec, dotProduct]

/-- **Action of $B_m^\dagger$ on $c_m Q_m B_m$**:
$B_m^\dagger (c_m Q_m (B_m y)) = W_m y$ for all $y \in \mathbb{C}^{2^{m-1}}$. -/
theorem conjTranspose_barnesWallComplex_mulVec_scaled_unitary (n : ℕ) (y : ModeIdx n → ℂ) :
    (barnesWallComplex n)ᴴ *ᵥ ((dualScaleFactor n : ℂ) •
        dualUnitaryVec n (barnesWallComplex n *ᵥ y)) =
      (GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodular n)) *ᵥ y := by
  have hprod : (barnesWallComplex n)ᴴ *
        (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)) *
        (barnesWallComplex n) =
      ((1 + Complex.I) ^ n) •
        GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodular n) := by
    rw [conjTranspose_barnesWallComplex, barnesWallComplex_def,
      ← map_mul GaussianInt.toComplex.mapMatrix,
      ← map_mul GaussianInt.toComplex.mapMatrix,
      conjTranspose_barnesWall_mul_perm_mul_self]
    ext i j
    simp
  calc (barnesWallComplex n)ᴴ *ᵥ ((dualScaleFactor n : ℂ) •
        dualUnitaryVec n (barnesWallComplex n *ᵥ y))
      = ((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n) •
          (((barnesWallComplex n)ᴴ *
            GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n) *
            barnesWallComplex n) *ᵥ y) := by
        rw [dualUnitaryVec_def, smul_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc]
    _ = (GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodular n)) *ᵥ y := by
        rw [hprod, smul_mulVec, smul_smul,
          mul_comm ((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n),
          oneAddI_pow_mul_dualScaleFactor_mul_dualPhaseUnit_pow, one_smul]

/-- Explicit right inverse of $(B_m)^{\dagger}$ over $\mathbb{C}$:
$(B_m)^{\dagger} (c_m \bar{\zeta}^n Q_m B_m W_m^{-1}) = I_{2^{m-1}}$. -/
theorem conjTranspose_barnesWallComplex_mul_rightInv (n : ℕ) :
    (barnesWallComplex n)ᴴ *
      (((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n) •
        (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n) *
          barnesWallComplex n *
          GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodularInv n))) = 1 := by
  have hprod : (barnesWallComplex n)ᴴ *
        (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)) *
        (barnesWallComplex n) =
      ((1 + Complex.I) ^ n) •
        GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodular n) := by
    rw [conjTranspose_barnesWallComplex, barnesWallComplex_def,
      ← map_mul GaussianInt.toComplex.mapMatrix,
      ← map_mul GaussianInt.toComplex.mapMatrix,
      conjTranspose_barnesWall_mul_perm_mul_self]
    ext i j
    simp
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hprod,
     Matrix.smul_mul, ← map_mul GaussianInt.toComplex.mapMatrix,
    barnesWallDualUnimodular_mul_inv, map_one, smul_smul,
    mul_comm ((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n),
    oneAddI_pow_mul_dualScaleFactor_mul_dualPhaseUnit_pow, one_smul]

/-- **Conway--Sloane Scaled-Isoduality of the Barnes-Wall Lattice (Appendix B, line 609)**:
$$\Lambda_{\mathrm{BW}, m}^* = c_m Q_m \Lambda_{\mathrm{BW}, m}$$
where $c_m = 2^{-(m-1)/2}$ (`dualScaleFactor n`) and $Q_m$ (`dualUnitaryVec n`) is unitary. -/
theorem barnesWallDualLattice_eq_scaled_unitary_image (n : ℕ) :
    barnesWallDualLattice n =
      (fun x ↦ (dualScaleFactor n : ℂ) • dualUnitaryVec n x) '' barnesWallComplexLattice n := by
  ext v
  rw [barnesWallDualLattice_def]
  simp only [Set.mem_ofPred_eq, Set.mem_image, barnesWallComplexLattice_def]
  constructor
  · rintro ⟨w, hw⟩
    set w' : ModeIdx n → GaussianInt := barnesWallDualUnimodularInv n *ᵥ w
    set x : ModeIdx n → ℂ := barnesWallComplex n *ᵥ fun j ↦ (w' j : ℂ)
    refine ⟨x, ⟨w', by simp [x, barnesWallComplex_def]⟩, ?_⟩
    have hkey := conjTranspose_barnesWallComplex_mulVec_scaled_unitary n (fun j ↦ (w' j : ℂ))
    have hW : (GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodular n)) *ᵥ
          (fun j ↦ (w' j : ℂ)) =
        fun j ↦ (w j : ℂ) := by
      have hmul : (GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodular n)) *ᵥ
            (fun j ↦ (w' j : ℂ)) =
          ((GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodular n)) *
            (GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodularInv n))) *ᵥ
            fun j ↦ (w j : ℂ) := by
        rw [← mulVec_mulVec]
        congr 1
        funext j
        simp [w', mulVec, dotProduct]
      rw [hmul, ← map_mul GaussianInt.toComplex.mapMatrix,
        barnesWallDualUnimodular_mul_inv, map_one, one_mulVec]
    rw [hW] at hkey
    have heq : (barnesWallComplex n)ᴴ *ᵥ
        ((dualScaleFactor n : ℂ) • dualUnitaryVec n x - v) = 0 := by
      rw [mulVec_sub, hkey, hw, sub_self]
    have hleftInv := mul_eq_one_comm.mp (conjTranspose_barnesWallComplex_mul_rightInv n)
    have hz0 := congrArg
      ((((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n) •
        (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n) *
          barnesWallComplex n *
          GaussianInt.toComplex.mapMatrix (barnesWallDualUnimodularInv n))).mulVec) heq
    rw [mulVec_mulVec, hleftInv, one_mulVec, mulVec_zero] at hz0
    exact sub_eq_zero.mp hz0
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨barnesWallDualUnimodular n *ᵥ w, ?_⟩
    have hkey := conjTranspose_barnesWallComplex_mulVec_scaled_unitary n (fun j ↦ (w j : ℂ))
    rw [← barnesWallComplex_def, hkey]
    funext j
    simp [mulVec, dotProduct]

/-! ## Constant GKP Code Distance $\Delta_m^2 = 1$ (Corollary 1 and Remark 1) -/

/-- Orthogonality of $\Omega_{2^m}$ preserves `realNormSq`:
$\|\Omega_{2^m} u\|_{\mathbb{R}}^2 = \|u\|_{\mathbb{R}}^2$. -/
@[simp]
theorem realNormSq_sympFormReal_mulVec (n : ℕ) (u : PhaseIdx n → ℝ) :
    realNormSq n (sympFormReal n *ᵥ u) = realNormSq n u := by
  have hdot : ∀ v : PhaseIdx n → ℝ, realNormSq n v = dotProduct v v := by
    intro v
    simp [realNormSq_def, dotProduct, sq]
  rw [hdot, hdot, dotProduct_mulVec, vecMul_mulVec,
    transpose_sympFormReal_mul_self, vecMul_one]

/-- Orthogonality of $\Omega_{2^m}^T$ preserves `realNormSq`:
$\|\Omega_{2^m}^T u\|_{\mathbb{R}}^2 = \|u\|_{\mathbb{R}}^2$. -/
theorem realNormSq_transpose_sympFormReal_mulVec (n : ℕ) (u : PhaseIdx n → ℝ) :
    realNormSq n ((sympFormReal n)ᵀ *ᵥ u) = realNormSq n u := by
  have hdot : ∀ v : PhaseIdx n → ℝ, realNormSq n v = dotProduct v v := by
    intro v
    simp [realNormSq_def, dotProduct, sq]
  rw [hdot, hdot, dotProduct_mulVec, vecMul_mulVec, transpose_transpose,
    sympFormReal_mul_transpose_self, vecMul_one]

/-- Forward dual-to-primal isometric scaling transformation
$\Psi_m(\mathbf{x}) = \Omega_{2^m} \Phi^{-1}(c_m Q_m \mathbf{x})$ mapping
$\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$ bijectively onto $\Lambda_{\mathrm{SBW}, m}^\perp$
(Theorem 4, line 630). -/
noncomputable def dualForwardTransform (n : ℕ) (x : ModeIdx n → ℂ) : PhaseIdx n → ℝ :=
  sympFormReal n *ᵥ phiInv n ((dualScaleFactor n : ℂ) • dualUnitaryVec n x)

/-- Definitional unfolding of `dualForwardTransform`. -/
theorem dualForwardTransform_def (n : ℕ) (x : ModeIdx n → ℂ) :
    dualForwardTransform n x =
      sympFormReal n *ᵥ phiInv n ((dualScaleFactor n : ℂ) • dualUnitaryVec n x) := by rfl

/-- Inverse primal-to-dual scaling transformation
$\Psi_m^{-1}(\tau) = \frac{1}{c_m} Q_m^\dagger \Phi(\Omega_{2^m}^T \tau)$
(Theorem 4, line 630 & 647). -/
noncomputable def dualInverseTransform (n : ℕ) (τ : PhaseIdx n → ℝ) : ModeIdx n → ℂ :=
  ((dualScaleFactor n)⁻¹ : ℂ) • dualUnitaryAdjVec n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ))

/-- Definitional unfolding of `dualInverseTransform`. -/
theorem dualInverseTransform_def (n : ℕ) (τ : PhaseIdx n → ℝ) :
    dualInverseTransform n τ =
      ((dualScaleFactor n)⁻¹ : ℂ) •
        dualUnitaryAdjVec n (phiMap n ((sympFormReal n)ᵀ *ᵥ τ)) := by rfl

/-- Left inverse identity $\Psi_m^{-1}(\Psi_m(\mathbf{x})) = \mathbf{x}$. -/
@[simp]
theorem dualInverseTransform_dualForwardTransform (n : ℕ) (x : ModeIdx n → ℂ) :
    dualInverseTransform n (dualForwardTransform n x) = x := by
  have hc : ((dualScaleFactor n)⁻¹ : ℂ) * (dualScaleFactor n : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ (dualScaleFactor_ne_zero n)
  rw [dualInverseTransform, dualForwardTransform, mulVec_mulVec,
    transpose_sympFormReal_mul_self, one_mulVec, phiMap_phiInv,
    dualUnitaryAdjVec_smul, dualUnitaryAdjVec_dualUnitaryVec, smul_smul, hc, one_smul]

/-- Right inverse identity $\Psi_m(\Psi_m^{-1}(\tau)) = \tau$. -/
@[simp]
theorem dualForwardTransform_dualInverseTransform (n : ℕ) (τ : PhaseIdx n → ℝ) :
    dualForwardTransform n (dualInverseTransform n τ) = τ := by
  have hc : (dualScaleFactor n : ℂ) * ((dualScaleFactor n)⁻¹ : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ (dualScaleFactor_ne_zero n)
  have hsmul : ∀ (c : ℂ) (v : ModeIdx n → ℂ),
      dualUnitaryVec n (c • v) = c • dualUnitaryVec n v := by
    intro c v
    rw [dualUnitaryVec_def, dualUnitaryVec_def, mulVec_smul, smul_comm]
  rw [dualForwardTransform, dualInverseTransform, hsmul, smul_smul, hc, one_smul,
    dualUnitaryVec_dualUnitaryAdjVec, phiInv_phiMap, mulVec_mulVec,
    sympFormReal_mul_transpose_self, one_mulVec]

/-- Zero preservation $\Psi_m(0) = 0$. -/
@[simp]
theorem dualForwardTransform_zero (n : ℕ) :
    dualForwardTransform n 0 = 0 := by
  have h0 : phiInv n 0 = 0 := by
    rw [← phiLinearEquiv_symm_apply]
    exact (phiLinearEquiv n).symm.map_zero
  simp [dualForwardTransform, dualUnitaryVec_def, h0]

/-- Exact norm-scaling identity for $\Psi_m$:
$\|\Psi_m(\mathbf{x})\|_{\mathbb{R}}^2 = c_m^2 \|\mathbf{x}\|_{\mathbb{C}}^2 =
2^{-(m-1)} \|\mathbf{x}\|_{\mathbb{C}}^2$ (Remark 1, line 620). -/
@[simp]
theorem realNormSq_dualForwardTransform (n : ℕ) (x : ModeIdx n → ℂ) :
    realNormSq n (dualForwardTransform n x) =
      dualScaleFactor n ^ 2 * complexNormSq n x := by
  have hsmul : ∀ (r : ℝ) (v : ModeIdx n → ℂ),
      complexNormSq n ((r : ℂ) • v) = r ^ 2 * complexNormSq n v := by
    intro r v
    simp [complexNormSq_def, Complex.normSq_ofReal, sq, Finset.mul_sum]
  rw [dualForwardTransform, realNormSq_sympFormReal_mulVec,
    realNormSq_phiInv_eq_complexNormSq, hsmul, complexNormSq_dualUnitaryVec]

/-- $\Psi_m$ maps $\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$ onto the symplectic dual lattice
$\Lambda_{\mathrm{SBW}, m}^\perp$:
$$\Lambda_{\mathrm{SBW}, m}^\perp = \Psi_m(\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}).$$ -/
theorem sbwSympDualLattice_eq_image_dualForwardTransform (n : ℕ) :
    sbwSympDualLattice n = dualForwardTransform n '' barnesWallComplexLattice n := by
  have hphiInv : sbwDualLattice n = phiInv n '' barnesWallDualLattice n := by
    rw [← image_phiMap_sbwDualLattice_eq_barnesWallDualLattice, Set.image_image]
    simp
  rw [sbwSympDualLattice_def, hphiInv, barnesWallDualLattice_eq_scaled_unitary_image,
    Set.image_image, Set.image_image]
  rfl

/-- **Constant GKP Code Distance Lower Bound $\Delta_m^2 \ge 1$ (Corollary 1, line 207; Remark
1, Eq. (S8), line 622)**:
every nonzero vector $\lambda \in \Lambda_{\mathrm{SBW}, m}^\perp \setminus \{0\}$ has squared
Euclidean norm $\|\lambda\|_{\mathbb{R}}^2 \ge 1$. -/
theorem one_le_realNormSq_of_mem_sbwSympDualLattice (n : ℕ)
    {lam : PhaseIdx n → ℝ} (hlam : lam ∈ sbwSympDualLattice n) (hne : lam ≠ 0) :
    1 ≤ realNormSq n lam := by
  rw [sbwSympDualLattice_eq_image_dualForwardTransform] at hlam
  rcases hlam with ⟨x, hx, rfl⟩
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hne
    rw [hx0, dualForwardTransform_zero]
  rw [realNormSq_dualForwardTransform]
  have hbw := two_pow_le_complexNormSq_of_mem_barnesWallComplexLattice n hx hx_ne
  calc (1 : ℝ) = dualScaleFactor n ^ 2 * (2 : ℝ) ^ n := (dualScaleFactor_sq_mul_two_pow n).symm
    _ ≤ dualScaleFactor n ^ 2 * complexNormSq n x := by
        gcongr

/-- **Attainment of Constant GKP Code Distance $\Delta_m^2 = 1$ on $\Lambda_{\mathrm{SBW}, m}^\perp$
(Corollary 1, line 207; Remark 1, Eq. (S8),
line 622)**: for every recursion level $m \ge 1$ ($n = m - 1$), there exists a nonzero vector
$\lambda \in \Lambda_{\mathrm{SBW}, m}^\perp$ with $\|\lambda\|_{\mathbb{R}}^2 = 1$. -/
theorem exists_mem_sbwSympDualLattice_realNormSq_eq_one (n : ℕ) :
    ∃ lam ∈ sbwSympDualLattice n, lam ≠ 0 ∧ realNormSq n lam = 1 := by
  set x₀ : ModeIdx n → ℂ := fun j ↦ (allOnesModeVec n j : ℂ)
  have hx₀ : x₀ ∈ barnesWallComplexLattice n := by
    rw [barnesWallComplexLattice_def, Set.mem_ofPred_eq]
    refine ⟨firstModeVec n, ?_⟩
    have hmul : (GaussianInt.toComplex.mapMatrix (barnesWallGenerator n)) *ᵥ
          (fun j ↦ (firstModeVec n j : ℂ)) =
        fun j ↦ ((barnesWallGenerator n *ᵥ firstModeVec n) j : ℂ) := by
      funext j
      simp [mulVec, dotProduct]
    rw [hmul, barnesWallGenerator_mulVec_firstModeVec]
  have hx₀_norm : complexNormSq n x₀ = (2 : ℝ) ^ n := by
    rw [complexNormSq_toComplex_eq_gaussianVecNormSq, gaussianVecNormSq_allOnesModeVec,
      Int.cast_pow, Int.cast_ofNat]
  set lam₀ := dualForwardTransform n x₀
  have hlam₀_mem : lam₀ ∈ sbwSympDualLattice n := by
    rw [sbwSympDualLattice_eq_image_dualForwardTransform]
    exact ⟨x₀, hx₀, rfl⟩
  have hlam₀_norm : realNormSq n lam₀ = 1 := by
    rw [realNormSq_dualForwardTransform, hx₀_norm, dualScaleFactor_sq_mul_two_pow]
  have hlam₀_ne : lam₀ ≠ 0 := by
    intro h0
    have hnorm0 : realNormSq n lam₀ = 0 := by
      rw [h0]
      simp [realNormSq_def]
    linarith
  exact ⟨lam₀, hlam₀_mem, hlam₀_ne, hlam₀_norm⟩

/-- **Attainment of Constant GKP Code Distance $\Delta_m^2 = 1$ on
$\Lambda_{\mathrm{SBW}, m}^\perp \setminus \Lambda_{\mathrm{SBW}, m}$ (line 152, Corollary 1,
line 207)**: for every recursion level $m \ge 2$ ($n \ge 1$, where
$k_m \ge 1$ logical qubits are encoded), there exists a vector
$\lambda \in \Lambda_{\mathrm{SBW}, m}^\perp \setminus \Lambda_{\mathrm{SBW}, m}$ with squared
Euclidean norm $\|\lambda\|_{\mathbb{R}}^2 = 1$, and every vector in
$\Lambda_{\mathrm{SBW}, m}^\perp \setminus \Lambda_{\mathrm{SBW}, m}$ has squared Euclidean norm
at least $1$. -/
theorem exists_mem_sbwSympDualLattice_diff_sbwRealLattice_realNormSq_eq_one
    {n : ℕ} (hn : 1 ≤ n) :
    (∃ lam ∈ sbwSympDualLattice n, lam ∉ sbwRealLattice n ∧ realNormSq n lam = 1) ∧
      ∀ lam ∈ sbwSympDualLattice n, lam ∉ sbwRealLattice n → 1 ≤ realNormSq n lam := by
  have h0_mem : (0 : PhaseIdx n → ℝ) ∈ sbwRealLattice n := by
    rw [sbwRealLattice_def, Set.mem_ofPred_eq]
    refine ⟨0, ?_⟩
    funext i
    simp [mulVec, dotProduct]
  constructor
  · obtain ⟨lam, hlam, hne, hnorm⟩ := exists_mem_sbwSympDualLattice_realNormSq_eq_one n
    refine ⟨lam, hlam, fun hprimal ↦ ?_, hnorm⟩
    have hge := two_pow_le_realNormSq_of_mem_sbwRealLattice n hprimal hne
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    linarith
  · intro lam hlam hnot
    have hne : lam ≠ 0 := fun h0 ↦ hnot (h0 ▸ h0_mem)
    exact one_le_realNormSq_of_mem_sbwSympDualLattice n hlam hne

/-- Exact identification between the physical GKP symplectic dual lattice
`gkpDualLattice (sympFormRealFin n) (gkpGeneratorFin n)` (in `EuclideanSpace ℝ (Fin (2 * N))`)
and the $\sqrt{2\pi}$-scaled dimensionless symplectic dual lattice `sbwSympDualLattice n`. -/
theorem mem_gkpDualLattice_sbw_iff (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * numModes n))) :
    x ∈ gkpDualLattice (sympFormRealFin n) (gkpGeneratorFin n) ↔
      (fun i ↦ (Real.sqrt (2 * Real.pi))⁻¹ * x.ofLp (phaseTwoMulModesEquiv n i)) ∈
        sbwSympDualLattice n := by
  set e := phaseTwoMulModesEquiv n
  set c := Real.sqrt (2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : c * c = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  have hM_det : (gkpGeneratorFin n).det ≠ 0 := by
    rw [← abs_ne_zero, abs_det_gkpGeneratorFin]
    positivity
  have hM_inv : (gkpGeneratorFin n)⁻¹ * gkpGeneratorFin n = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM_det)
  have hM_mul_inv : gkpGeneratorFin n * (gkpGeneratorFin n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM_det)
  have hΩ_orth : (sympFormRealFin n)ᵀ * sympFormRealFin n = 1 := by
    rw [sympFormRealFin_def, reindex_apply, transpose_submatrix, submatrix_mul_equiv,
      transpose_sympFormReal_mul_self, submatrix_one_equiv]
  have hΩ_orth' : sympFormRealFin n * (sympFormRealFin n)ᵀ = 1 := by
    rw [sympFormRealFin_def, reindex_apply, transpose_submatrix, submatrix_mul_equiv,
      sympFormReal_mul_transpose_self, submatrix_one_equiv]
  have hinv_prod : ((gkpGeneratorFin n)ᵀ * (sympFormRealFin n)ᵀ) *
      gkpDualMatrix (sympFormRealFin n) (gkpGeneratorFin n) = (2 * Real.pi) • 1 := by
    rw [gkpDualMatrix_def, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (sympFormRealFin n)ᵀ,
      hΩ_orth, Matrix.one_mul, ← transpose_mul, hM_inv, transpose_one]
  have hmul_prod : gkpDualMatrix (sympFormRealFin n) (gkpGeneratorFin n) *
      ((gkpGeneratorFin n)ᵀ * (sympFormRealFin n)ᵀ) = (2 * Real.pi) • 1 := by
    rw [gkpDualMatrix_def, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((gkpGeneratorFin n)⁻¹)ᵀ, ← transpose_mul, hM_mul_inv, transpose_one,
      Matrix.one_mul, hΩ_orth']
  have hreindex_vec : ∀ (u : PhaseIdx n → ℝ),
      (((gkpGeneratorFin n)ᵀ * (sympFormRealFin n)ᵀ) *ᵥ (u ∘ e.symm)) ∘ e =
        c • ((sbwGeneratorReal n)ᵀ *ᵥ ((sympFormReal n)ᵀ *ᵥ u)) := by
    intro u
    ext i
    simp only [Function.comp_apply, gkpGeneratorFin_def, sympFormRealFin_def, reindex_apply,
      transpose_submatrix, submatrix_mul_equiv, gkpGenerator_def, transpose_smul,
      Matrix.smul_mul, submatrix_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul, c]
    congr 1
    rw [mulVec_mulVec]
    simp only [mulVec, dotProduct, submatrix_apply]
    refine (Equiv.sum_comp e _).symm.trans ?_
    simp only [e, Function.comp_apply, Equiv.symm_apply_apply]
  rw [gkpDualLattice_def, Matrix.mem_euclideanColLattice_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hof : x.ofLp = gkpDualMatrix (sympFormRealFin n) (gkpGeneratorFin n) *ᵥ
        fun j ↦ (z j : ℝ) := by
      rw [← hz]
    have hact : ((gkpGeneratorFin n)ᵀ * (sympFormRealFin n)ᵀ) *ᵥ x.ofLp =
        (2 * Real.pi) • fun j ↦ (z j : ℝ) := by
      rw [hof, mulVec_mulVec, hinv_prod, smul_mulVec, one_mulVec]
    have hcomp := congrArg (fun f ↦ f ∘ e) hact
    have hcomp_lhs : (((gkpGeneratorFin n)ᵀ * (sympFormRealFin n)ᵀ) *ᵥ x.ofLp) ∘ e =
        c • ((sbwGeneratorReal n)ᵀ *ᵥ ((sympFormReal n)ᵀ *ᵥ (x.ofLp ∘ e))) := by
      have hx_eq : x.ofLp = (x.ofLp ∘ e) ∘ e.symm := by
        funext j
        simp
      conv_lhs => rw [hx_eq]
      exact hreindex_vec (x.ofLp ∘ e)
    rw [hcomp_lhs] at hcomp
    have hdual : (sympFormReal n)ᵀ *ᵥ (fun i ↦ c⁻¹ * x.ofLp (e i)) ∈ sbwDualLattice n := by
      rw [sbwDualLattice_def, Set.mem_ofPred_eq]
      refine ⟨z ∘ e, ?_⟩
      funext i
      have hi := congrFun hcomp i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hscale : ((sbwGeneratorReal n)ᵀ *ᵥ ((sympFormReal n)ᵀ *ᵥ fun i ↦ c⁻¹ * x.ofLp (e i))) i =
          c⁻¹ * (((sbwGeneratorReal n)ᵀ *ᵥ ((sympFormReal n)ᵀ *ᵥ (x.ofLp ∘ e))) i) := by
        have hvec : (fun i ↦ c⁻¹ * x.ofLp (e i)) = c⁻¹ • (x.ofLp ∘ e) := rfl
        rw [hvec, mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hscale]
      have h2pi : c⁻¹ * (c * ((sbwGeneratorReal n)ᵀ *ᵥ ((sympFormReal n)ᵀ *ᵥ (x.ofLp ∘ e))) i) =
          c⁻¹ * (2 * Real.pi * (z (e i) : ℝ)) := congrArg (c⁻¹ * ·) hi
      rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul] at h2pi
      calc c⁻¹ * (((sbwGeneratorReal n)ᵀ *ᵥ ((sympFormReal n)ᵀ *ᵥ (x.ofLp ∘ e))) i)
          = c⁻¹ * (c⁻¹ * (2 * Real.pi * (z (e i) : ℝ))) := by rw [h2pi]
        _ = (c⁻¹ * c⁻¹ * (c * c)) * (z (e i) : ℝ) := by rw [hc_sq]; ring
        _ = (z (e i) : ℝ) := by field_simp [hc_ne]
    rw [sbwSympDualLattice_def]
    refine ⟨(sympFormReal n)ᵀ *ᵥ (fun i ↦ c⁻¹ * x.ofLp (e i)), hdual, ?_⟩
    rw [mulVec_mulVec, sympFormReal_mul_transpose_self, one_mulVec]
  · intro hlam
    rw [sbwSympDualLattice_def] at hlam
    rcases hlam with ⟨u, hu, hu_eq⟩
    rw [sbwDualLattice_def, Set.mem_ofPred_eq] at hu
    rcases hu with ⟨z', hz'⟩
    refine ⟨z' ∘ e.symm, ?_⟩
    apply WithLp.ofLp_injective 2
    change gkpDualMatrix (sympFormRealFin n) (gkpGeneratorFin n) *ᵥ
        (fun j ↦ (z' (e.symm j) : ℝ)) = x.ofLp
    have hact_x : ((gkpGeneratorFin n)ᵀ * (sympFormRealFin n)ᵀ) *ᵥ x.ofLp =
        (2 * Real.pi) • fun j ↦ (z' (e.symm j) : ℝ) := by
      have hx_eq : x.ofLp = (c • (sympFormReal n *ᵥ u)) ∘ e.symm := by
        funext j
        have hi := congrFun hu_eq (e.symm j)
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at hi ⊢
        rw [hi, mul_inv_cancel_left₀ hc_ne]
      have hre := hreindex_vec (c • (sympFormReal n *ᵥ u))
      rw [← hx_eq] at hre
      funext j
      have hj := congrFun hre (e.symm j)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [hj, mulVec_smul, mulVec_mulVec, transpose_sympFormReal_mul_self, one_mulVec,
        mulVec_smul, Pi.smul_apply, smul_eq_mul, hz', ← mul_assoc, hc_sq]
    have hleft := congrArg ((gkpDualMatrix (sympFormRealFin n) (gkpGeneratorFin n)).mulVec) hact_x
    rw [mulVec_mulVec, hmul_prod, smul_mulVec, one_mulVec, mulVec_smul] at hleft
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact (smul_right_injective _ h2pi_ne hleft).symm

/-- **Exact Physical Distance of the SBW-GKP Code (Corollary 1, line 207;
Remark 1, Eq. (S8), line 622)**: the minimum Euclidean norm of nonzero
vectors in the physical symplectic dual lattice $\tilde{\Lambda}_{\mathrm{SBW}, m}^\perp =
2\pi \Omega_{2^m} \tilde{M}_m^{-T} \mathbb{Z}^{2^m}$ equals $\sqrt{2\pi}$. -/
theorem gkpDistance_sbw_eq_sqrt_two_pi (n : ℕ) :
    gkpDistance (numModes_pos n) (sympFormRealFin n) (gkpGeneratorFin n) =
      Real.sqrt (2 * Real.pi) := by
  set e := phaseTwoMulModesEquiv n
  set c := Real.sqrt (2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hdet : (gkpDualMatrix (sympFormRealFin n) (gkpGeneratorFin n)).det ≠ 0 := by
    rw [← abs_ne_zero, abs_det_gkpDualMatrix (det_sympFormRealFin n) (abs_det_gkpGeneratorFin n)]
    positivity
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin (2 * numModes n)),
      ‖x‖ ^ 2 = c ^ 2 * realNormSq n (fun i ↦ c⁻¹ * x.ofLp (e i)) := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, realNormSq_def, Finset.mul_sum]
    refine (Equiv.sum_comp e _).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hc_pos.ne'), one_mul]
  apply le_antisymm
  · obtain ⟨lam, hlam, hne, hnorm1⟩ := exists_mem_sbwSympDualLattice_realNormSq_eq_one n
    set x : EuclideanSpace ℝ (Fin (2 * numModes n)) :=
      WithLp.toLp 2 (fun j ↦ c * lam (e.symm j))
    have hx_mem : x ∈ gkpDualLattice (sympFormRealFin n) (gkpGeneratorFin n) := by
      rw [mem_gkpDualLattice_sbw_iff]
      convert hlam using 1
      funext i
      change c⁻¹ * (c * lam (e.symm (e i))) = lam i
      rw [Equiv.symm_apply_apply, inv_mul_cancel_left₀ hc_pos.ne']
    have hx_norm_sq : ‖x‖ ^ 2 = c ^ 2 := by
      rw [hnorm_sq x]
      have harg : (fun i ↦ c⁻¹ * x.ofLp (e i)) = lam := by
        funext i
        change c⁻¹ * (c * lam (e.symm (e i))) = lam i
        rw [Equiv.symm_apply_apply, inv_mul_cancel_left₀ hc_pos.ne']
      rw [harg, hnorm1, mul_one]
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hx_norm_sq
      have : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc_pos
      linarith
    have hx_norm : ‖x‖ = c := by
      nlinarith [norm_nonneg x, hc_pos, hx_norm_sq]
    rw [← hx_norm]
    exact gkpDistance_le_norm_of_mem_gkpDualLattice (numModes_pos n) hdet hx_mem hx_ne
  · obtain ⟨x, hx_mem, hx_ne, hx_eq⟩ :=
      exists_mem_gkpDualLattice_norm_eq_gkpDistance (numModes_pos n) hdet
    have hlam_mem : (fun i ↦ c⁻¹ * x.ofLp (e i)) ∈ sbwSympDualLattice n :=
      (mem_gkpDualLattice_sbw_iff n x).mp hx_mem
    have hlam_ne : (fun i ↦ c⁻¹ * x.ofLp (e i)) ≠ 0 := by
      intro h0
      apply hx_ne
      apply WithLp.ofLp_injective 2
      funext j
      have hj := congrFun h0 (e.symm j)
      simp only [Pi.zero_apply, Equiv.apply_symm_apply, mul_eq_zero, inv_eq_zero] at hj
      exact hj.resolve_left hc_pos.ne'
    have h1 := one_le_realNormSq_of_mem_sbwSympDualLattice n hlam_mem hlam_ne
    have hsq : c ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hnorm_sq x]
      nlinarith [sq_pos_of_pos hc_pos]
    rw [← hx_eq]
    nlinarith [norm_nonneg x, hc_pos]

/-- Exact physical squared GKP distance of the SBW-GKP code: $\tilde{\Delta}_m^2 = 2\pi$
(i.e. $\Delta_m^2 = 1$ in units of $2\pi$, Abstract, Corollary 1, Remark 1). -/
theorem gkpDistance_sbw_sq_eq_two_pi (n : ℕ) :
    gkpDistance (numModes_pos n) (sympFormRealFin n) (gkpGeneratorFin n) ^ 2 = 2 * Real.pi := by
  rw [gkpDistance_sbw_eq_sqrt_two_pi, Real.sq_sqrt (by positivity)]

/-- In units of $2\pi$, the squared GKP code distance of the SBW-GKP family is identically $1$
for every recursion level $m \ge 1$ (Abstract, line 55; Corollary 1, line 207). -/
theorem gkpDistance_sbw_sq_div_two_pi (n : ℕ) :
    gkpDistance (numModes_pos n) (sympFormRealFin n) (gkpGeneratorFin n) ^ 2 / (2 * Real.pi) =
      1 := by
  rw [gkpDistance_sbw_sq_eq_two_pi, div_self (by positivity)]

/-- Physical GKP distance attainment on the nontrivial dual lattice for $m \ge 2$ ($n \ge 1$). -/
theorem exists_mem_gkpDualLattice_diff_gkpLattice_norm_sq_eq_two_pi {n : ℕ} (hn : 1 ≤ n) :
    (∃ x ∈ gkpDualLattice (sympFormRealFin n) (gkpGeneratorFin n),
        x ∉ (gkpGeneratorFin n).euclideanColLattice ∧ ‖x‖ ^ 2 = 2 * Real.pi) ∧
      ∀ x ∈ gkpDualLattice (sympFormRealFin n) (gkpGeneratorFin n),
        x ∉ (gkpGeneratorFin n).euclideanColLattice → 2 * Real.pi ≤ ‖x‖ ^ 2 := by
  set e := phaseTwoMulModesEquiv n; set c := Real.sqrt (2 * Real.pi)
  have ⟨hc, hc2⟩ : 0 < c ∧ c ^ 2 = 2 * Real.pi := ⟨by positivity, Real.sq_sqrt (by positivity)⟩
  rcases (exists_mem_sbwSympDualLattice_diff_sbwRealLattice_realNormSq_eq_one hn).1 with
    ⟨lam, hlam, hnot, h1⟩
  set x : EuclideanSpace ℝ _ := WithLp.toLp 2 fun j ↦ c * lam (e.symm j)
  have harg : (fun i ↦ c⁻¹ * x.ofLp (e i)) = lam := funext fun i ↦ by simp [x, hc.ne']
  refine ⟨⟨x, (mem_gkpDualLattice_sbw_iff n x).mpr (harg.symm ▸ hlam), fun hx ↦ ?_, ?_⟩,
    fun y hy hnot' ↦ ?_⟩
  · rcases (Matrix.mem_euclideanColLattice_iff _ _).mp hx with ⟨z, hz⟩
    apply hnot
    rw [sbwRealLattice_def, Set.mem_ofPred_eq]
    refine ⟨z ∘ e, funext fun i ↦ ?_⟩
    rw [← (congrArg (fun v ↦ c⁻¹ * v.ofLp (e i)) hz).trans (congrFun harg i)]
    simp [gkpGeneratorFin_def, gkpGenerator_def, mulVec, dotProduct, mul_assoc,
      ← Finset.mul_sum, -Real.sqrt_mul, ← Equiv.sum_comp e, e, c, inv_mul_cancel_left₀ hc.ne']
  · rw [EuclideanSpace.norm_sq_eq, ← hc2, ← mul_one (c ^ 2), ← h1, realNormSq_def, Finset.mul_sum]
    exact (Equiv.sum_comp e _).symm.trans <| Finset.sum_congr rfl fun i _ ↦ by simp [x, mul_pow]
  · have hle := gkpDistance_le_norm_of_mem_gkpDualLattice (numModes_pos n) (abs_ne_zero.mp <| by
      rw [abs_det_gkpDualMatrix (det_sympFormRealFin n) (abs_det_gkpGeneratorFin n)]; positivity)
      hy fun h0 ↦ hnot' (h0 ▸ Submodule.zero_mem _)
    rw [gkpDistance_sbw_eq_sqrt_two_pi] at hle; nlinarith [hc2, hc]

/-- Exact SBW-GKP squared distance $2\pi$ compared against the Minkowski-Stirling ceiling. -/
theorem two_pi_le_sbw_minkowski_ceiling (n : ℕ) :
    2 * Real.pi ≤ (8 / Real.exp 1) * Real.sqrt (numModes n : ℝ) *
      (Real.exp 1 * Real.sqrt (numModes n : ℝ)) ^ ((1 : ℝ) / (numModes n : ℝ)) :=
  gkpDistance_sbw_sq_eq_two_pi n ▸ sbw_gkpDistance_sq_le_stirling_bound n

/-- Exact equality between `gkpLogicalDistance` (infimum over $\Lambda^\perp \setminus \Lambda$,
line 152) and $\sqrt{2\pi}$ for the SBW-GKP code at all levels $m \ge 2$ ($n \ge 1$). -/
theorem gkpLogicalDistance_sbw_eq_sqrt_two_pi {n : ℕ} (hn : 1 ≤ n) :
    gkpLogicalDistance (sympFormRealFin n) (gkpGeneratorFin n) = Real.sqrt (2 * Real.pi) := by
  have hdet : (gkpDualMatrix (sympFormRealFin n) (gkpGeneratorFin n)).det ≠ 0 := by
    rw [← abs_ne_zero, abs_det_gkpDualMatrix (det_sympFormRealFin n) (abs_det_gkpGeneratorFin n)]
    positivity
  rcases (exists_mem_gkpDualLattice_diff_gkpLattice_norm_sq_eq_two_pi hn).1 with
    ⟨x₀, hx₀, hx₀_not, hx₀_sq⟩
  have hx₀_norm : ‖x₀‖ = Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_sq (norm_nonneg x₀), hx₀_sq]
  refine le_antisymm ?_ ?_
  · rw [gkpLogicalDistance_def, ← hx₀_norm]
    exact csInf_le ⟨0, by rintro r ⟨y, _, _, rfl⟩; exact norm_nonneg y⟩
      ⟨x₀, hx₀, hx₀_not, rfl⟩
  · rw [← gkpDistance_sbw_eq_sqrt_two_pi n]
    exact gkpDistance_le_gkpLogicalDistance (numModes_pos n) hdet ⟨x₀, hx₀, hx₀_not⟩

/-- In units of $2\pi$, the logical GKP code distance squared over $\Lambda^\perp \setminus \Lambda$
equals $1$ for all $m \ge 2$ ($n \ge 1$). -/
theorem gkpLogicalDistance_sbw_sq_div_two_pi {n : ℕ} (hn : 1 ≤ n) :
    gkpLogicalDistance (sympFormRealFin n) (gkpGeneratorFin n) ^ 2 / (2 * Real.pi) = 1 := by
  rw [gkpLogicalDistance_sbw_eq_sqrt_two_pi hn, Real.sq_sqrt (by positivity),
    div_self (by positivity)]

/-- At the trivial base level $m = 1$ ($n = 0$, $k_1 = 0$ logical qubits), $G_1 = I_2$ generates
the self-dual integer lattice $\Lambda_1^\perp = \Lambda_1 = \mathbb{Z}^2$. -/
theorem sbwSympDualLattice_zero : sbwSympDualLattice 0 = sbwRealLattice 0 := by
  refine Set.Subset.antisymm ?_ (sbwRealLattice_subset_sbwSympDualLattice 0)
  intro lam hlam
  have hG0 : sbwGeneratorReal 0 = 1 := by
    rw [sbwGeneratorReal_def, sbwGenerator_zero]
    exact map_one (Int.castRingHom ℝ).mapMatrix
  rw [sbwSympDualLattice_def] at hlam
  rcases hlam with ⟨u, hu, rfl⟩
  rw [sbwDualLattice_def, Set.mem_ofPred_eq] at hu
  rcases hu with ⟨z, hz⟩
  have hu_eq : u = fun i ↦ (z i : ℝ) := by simpa [hG0] using hz
  rw [sbwRealLattice_def, Set.mem_ofPred_eq]
  refine ⟨sympForm 0 *ᵥ z, ?_⟩
  simp only [hG0, one_mulVec, hu_eq]
  funext i
  simp [sympFormReal_eq_cast, mulVec, dotProduct]

/-- At the trivial base level $m = 1$ ($n = 0$, $k_1 = 0$ logical qubits), the physical symplectic
dual lattice coincides with the physical GKP stabilizer lattice:
$\Lambda_1^\perp = \Lambda_1 = \sqrt{2\pi}\, \mathbb{Z}^2$. -/
theorem gkpDualLattice_sbw_zero :
    gkpDualLattice (sympFormRealFin 0) (gkpGeneratorFin 0) =
      (gkpGeneratorFin 0).euclideanColLattice := by
  set e := phaseTwoMulModesEquiv 0
  set c := Real.sqrt (2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hG0 : sbwGeneratorReal 0 = 1 := by
    rw [sbwGeneratorReal_def, sbwGenerator_zero]
    exact map_one (Int.castRingHom ℝ).mapMatrix
  ext x
  rw [mem_gkpDualLattice_sbw_iff 0 x, sbwSympDualLattice_zero, sbwRealLattice_def,
    Set.mem_ofPred_eq, Matrix.mem_euclideanColLattice_iff]
  constructor
  · rintro ⟨z, hz⟩
    simp only [hG0, one_mulVec] at hz
    refine ⟨z ∘ e.symm, ?_⟩
    apply WithLp.ofLp_injective 2
    funext j
    have hzj := congrFun hz (e.symm j)
    rw [Equiv.apply_symm_apply] at hzj
    change (gkpGeneratorFin 0 *ᵥ fun k ↦ (z (e.symm k) : ℝ)) j = x.ofLp j
    simp only [gkpGeneratorFin_def, gkpGenerator_def, hG0, smul_one_eq_diagonal,
      Matrix.reindex_apply, mulVec_diagonal, Matrix.submatrix_diagonal_equiv,
      e, Function.comp_apply]
    calc c * (z (e.symm j) : ℝ) = c * (c⁻¹ * x.ofLp j) := by rw [hzj]
      _ = x.ofLp j := mul_inv_cancel_left₀ hc_ne _
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ e, ?_⟩
    simp only [hG0, one_mulVec]
    funext i
    have hxj := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * numModes 0)) ↦ v.ofLp (e i)) hz
    change (gkpGeneratorFin 0 *ᵥ fun j ↦ (z j : ℝ)) (e i) = x.ofLp (e i) at hxj
    change (z (e i) : ℝ) = c⁻¹ * x.ofLp (e i)
    rw [← hxj]
    simp only [gkpGeneratorFin_def, gkpGenerator_def, hG0, smul_one_eq_diagonal,
      Matrix.reindex_apply, mulVec_diagonal, Matrix.submatrix_diagonal_equiv,
      e, Function.comp_apply]
    rw [inv_mul_cancel_left₀ hc_ne]

/-- At the trivial base level $m = 1$ ($n = 0$, $k_1 = 0$), $\Lambda_1^\perp \setminus \Lambda_1$
is empty, so `gkpLogicalDistance` evaluates to $0$; hence $n \ge 1$ ($m \ge 2$) is the exact sharp
threshold for `gkpLogicalDistance_sbw_eq_sqrt_two_pi`. -/
theorem gkpLogicalDistance_sbw_zero :
    gkpLogicalDistance (sympFormRealFin 0) (gkpGeneratorFin 0) = 0 := by
  rw [gkpLogicalDistance_def, gkpDualLattice_sbw_zero]
  have hempty :
      {r : ℝ | ∃ x ∈ (gkpGeneratorFin 0).euclideanColLattice,
        x ∉ (gkpGeneratorFin 0).euclideanColLattice ∧ ‖x‖ = r} = ∅ := by
    ext r
    simp
  rw [hempty, Real.sInf_empty]

end Papers.arxiv_2608_00601
