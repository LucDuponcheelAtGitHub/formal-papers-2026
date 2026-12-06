module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Yue Xin, "The
   $ϕ$-conjugation of quaternionic matrices and generalized Autonne-Takagi factorization",
   arXiv:2609.22825, https://arxiv.org/abs/2609.22825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22825.Defs
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import TauCeti.Analysis.Quaternion.UnitaryMatrix


/-!
# Generalized Autonne--Takagi Factorization for Pure-Imaginary Unit Quaternions

This module formalizes Section 3 (Part 2) of Cailing Yao, Bingzhe Hou, and Yue Xin,
*The $\phi$-conjugation of quaternionic matrices and generalized Autonne-Takagi factorization*
(`arXiv:2609.22825`), establishing the unitary $\phi$-congruence upper-triangularization theorem
and the generalized Autonne--Takagi factorization when $\phi \in \mathbb{S}$ is a pure-imaginary
unit quaternion, proved under standard Lean axioms.

## Main declarations

* `rightEigenspace_conj`: right-eigenspace transformation
  $\ker(A - I q^{-1} \omega q) = \{ \boldsymbol{x} q \mid \boldsymbol{x} \in \ker(A - I \omega) \}$
  for $q \neq 0$ (`\cite[Lemma 3.1]{FHJ}`).
* `exists_unitary_col_zero_eq`: extension of a unit quaternionic vector in $\mathbb{H}^{n+1}$ to
  the first column of a quaternionic unitary matrix (Theorem 3.20).
* `exists_unit_quatPhiConj_inv_mul_eq_sqrt`: solving $p \alpha (\overline{p}^{\phi})^{-1} =
  \sqrt{\lambda}$ with $|p| = 1$ when $\alpha \overline{\alpha}^{\phi} = \lambda \ge 0$
  (Lemma 3.21).
* `exists_unitary_upperTriangular_phiConjTranspose_iff`: a square quaternionic matrix $A$ admits
  a decomposition $A = U \Delta U^{*\phi}$ with $U$ unitary and $\Delta$ upper triangular with
  nonnegative real diagonal entries if and only if every right eigenvalue of $A \overline{A}^{\phi}$
  is a nonnegative real number (Theorem 3.22).
* `example_pure_unitary_upperTriangular_phiConjTranspose`: explicit $2 \times 2$ verification for
  $\phi = \mathbf{j}$.
* `isPhiHermitian_rightEigenvalues_mul_phiConj_nonneg` and `autonneTakagi_of_isPhiHermitian`:
  generalized Autonne--Takagi factorization $A = U \Sigma U^{*\phi}$ with $U$ unitary and $\Sigma$
  nonnegative real diagonal for $\phi$-Hermitian matrices with $\phi \in \mathbb{S}$
  (Corollary 3.24).

## Source correspondence

* `The_phi-conjugation_of_quaternionic_matrices.tex`:
  - Section 3, Part 2 (`lines 917–1140`): `\cite[Lemma 3.1]{FHJ}`, Theorem 3.20,
    Lemma 3.21, Theorem 3.22, Example 3.23 (lines 1098–1114), and Corollary 3.24.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2609_22825

/-! ### Preliminary lemmas on quaternionic right eigenspaces and unit columns -/

section Preliminaries

/-- **Feng--Hou--Ji right-eigenspace conjugacy (`\cite[Lemma 3.1]{FHJ}`)**: for any quaternionic
matrix $A \in M_n(\mathbb{H})$ and nonzero $q \in \mathbb{H}$,
$\ker(A - I q^{-1} \omega q) = \{ \boldsymbol{x} q \mid \boldsymbol{x} \in \ker(A - I \omega) \}$.
-/
theorem rightEigenspace_conj {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (ω q : ℍ[ℝ])
    (hq : q ≠ 0) :
    {y : n → ℍ[ℝ] | A *ᵥ y = fun i ↦ y i * (q⁻¹ * ω * q)} =
      {y : n → ℍ[ℝ] | ∃ x : n → ℍ[ℝ],
        A *ᵥ x = (fun i ↦ x i * ω) ∧ y = fun i ↦ x i * q} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hy
    refine ⟨fun i ↦ y i * q⁻¹, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := congr_fun hy i
      simp only [Matrix.mulVec, dotProduct, ← mul_assoc] at hi ⊢
      rw [← Finset.sum_mul, hi]
      simp only [mul_assoc]
      rw [mul_inv_cancel₀ hq, mul_one]
    · rw [mul_assoc, inv_mul_cancel₀ hq, mul_one]
  · rintro ⟨x, hx, rfl⟩
    funext i
    have hi := congr_fun hx i
    simp only [Matrix.mulVec, dotProduct, ← mul_assoc] at hi ⊢
    rw [← Finset.sum_mul, hi]
    simp only [mul_assoc]
    rw [← mul_assoc q q⁻¹, mul_inv_cancel₀ hq, one_mul]

/-- **Unitary column extension (Theorem 3.20)**: any unit column vector
$\boldsymbol{u}_1 \in \mathbb{H}^{n+1}$ with $\boldsymbol{u}_1^* \boldsymbol{u}_1 = 1$ extends to
the $0$-th column of a quaternionic unitary matrix $U \in \mathrm{U}_{n+1}(\mathbb{H})$. -/
theorem exists_unitary_col_zero_eq {n : ℕ} {u₁ : Fin (n + 1) → ℍ[ℝ]}
    (hu₁ : star u₁ ⬝ᵥ u₁ = 1) :
    ∃ U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]),
      ∀ i : Fin (n + 1), U i 0 = u₁ i := by
  let x : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ] := WithLp.toLp 2 u₁
  have hx_sq : ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) = (1 : ℝ) := by
    rw [← TauCeti.star_dotProduct_self_ofLp x]
    simpa [x] using hu₁
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := Quaternion.coe_inj.mp hx_sq
    nlinarith [norm_nonneg x]
  obtain ⟨U, hU⟩ :=
    TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (n + 1)) hx_norm
  refine ⟨U.1, U.2, fun i ↦ ?_⟩
  rw [TauCeti.quaternionUnitaryIsometry_apply, WithLp.ofLp_toLp] at hU
  have hvec : U.1 *ᵥ Pi.single (0 : Fin (n + 1)) 1 = u₁ := congrArg WithLp.ofLp hU
  have hi := congr_fun hvec i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi

private theorem re_zero_and_normSq_one_of_sq_eq_neg_one {ψ : ℍ[ℝ]} (hψ : ψ * ψ = -1) :
    ψ.re = 0 ∧ Quaternion.normSq ψ = 1 := by
  have hre := congrArg QuaternionAlgebra.re hψ
  have hi := congrArg QuaternionAlgebra.imI hψ
  have hj := congrArg QuaternionAlgebra.imJ hψ
  have hk := congrArg QuaternionAlgebra.imK hψ
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
    QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, QuaternionAlgebra.re_one,
    QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
    neg_zero] at hre hi hj hk
  have hi' : 2 * ψ.re * ψ.imI = 0 := by linarith
  have hj' : 2 * ψ.re * ψ.imJ = 0 := by linarith
  have hk' : 2 * ψ.re * ψ.imK = 0 := by linarith
  have hre0 : ψ.re = 0 := by
    by_contra hne
    have hi0 : ψ.imI = 0 := (mul_eq_zero.mp hi').resolve_left (mul_ne_zero two_ne_zero hne)
    have hj0 : ψ.imJ = 0 := (mul_eq_zero.mp hj').resolve_left (mul_ne_zero two_ne_zero hne)
    have hk0 : ψ.imK = 0 := (mul_eq_zero.mp hk').resolve_left (mul_ne_zero two_ne_zero hne)
    rw [hi0, hj0, hk0] at hre
    nlinarith
  refine ⟨hre0, ?_⟩
  rw [Quaternion.normSq_def', hre0]
  rw [hre0] at hre
  linarith

private theorem quatPhiConj_mul_of_mem_unit {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    (a b : ℍ[ℝ]) :
    quatPhiConj φ (a * b) = quatPhiConj φ a * quatPhiConj φ b := by
  simp only [quatPhiConj_def]
  calc
    star φ * (a * b) * φ = star φ * a * (1 * b) * φ := by simp only [one_mul, mul_assoc]
    _ = star φ * a * ((φ * star φ) * b) * φ := by rw [mul_star_self_of_mem_unitQuaternions hφ]
    _ = (star φ * a * φ) * (star φ * b * φ) := by simp only [mul_assoc]

private theorem quatPhiConj_add (φ a b : ℍ[ℝ]) :
    quatPhiConj φ (a + b) = quatPhiConj φ a + quatPhiConj φ b := by
  simp only [quatPhiConj_def, mul_add, add_mul]

private theorem quatPhiConj_inv_of_mem_unit {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    {p : ℍ[ℝ]} (hp : p ≠ 0) :
    quatPhiConj φ p⁻¹ = (quatPhiConj φ p)⁻¹ := by
  have h1 : quatPhiConj φ p * quatPhiConj φ p⁻¹ = 1 := by
    rw [← quatPhiConj_mul_of_mem_unit hφ, mul_inv_cancel₀ hp]
    simpa using quatPhiConj_coe hφ 1
  exact (inv_eq_of_mul_eq_one_right h1).symm

/-- **Lemma 3.21**: for $\phi \in \mathbb{S}$, $\alpha \in \mathbb{H}$, and
$\lambda \ge 0$, if $\alpha \overline{\alpha}^{\phi} = \lambda$, then there exists a unit
quaternion $p \in \mathbb{H}$ (`‖p‖ = 1`) such that
$p \alpha (\overline{p}^{\phi})^{-1} = \sqrt{\lambda}$. -/
theorem exists_unit_quatPhiConj_inv_mul_eq_sqrt {φ : ℍ[ℝ]} (hφ : φ ∈ pureUnitQuaternions)
    (α : ℍ[ℝ]) {lam : ℝ} (hlam : 0 ≤ lam)
    (hα : α * quatPhiConj φ α = (lam : ℍ[ℝ])) :
    ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ p * α * (quatPhiConj φ p)⁻¹ = ((Real.sqrt lam : ℝ) : ℍ[ℝ]) := by
  have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hφ
  have hsq : φ * φ = -1 := by simpa [sq] using sq_eq_neg_one_of_mem_pureUnitQuaternions hφ
  have hφ_ne : φ ≠ 0 := ne_zero_of_mem_unitQuaternions hφ.1
  have hαφ_sq : -((α * φ) * (α * φ)) = (lam : ℍ[ℝ]) := by
    calc
      -((α * φ) * (α * φ)) = α * ((-φ) * α * φ) := by noncomm_ring
      _ = α * quatPhiConj φ α := by simp [quatPhiConj_def, hstar]
      _ = (lam : ℍ[ℝ]) := hα
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · have hzero : (α * φ) * (α * φ) = 0 := by simpa using hαφ_sq
    have hαφ0 : α * φ = 0 := mul_self_eq_zero.mp hzero
    have hα0 : α = 0 := (mul_eq_zero.mp hαφ0).resolve_right hφ_ne
    refine ⟨1, norm_one, ?_⟩
    simp [hα0]
  · set s : ℝ := Real.sqrt lam
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_mul : s * s = lam := Real.mul_self_sqrt hlam
    set ψ : ℍ[ℝ] := (s⁻¹ : ℝ) • (α * φ)
    have hψ_sq : ψ * ψ = -1 := by
      have h1 : (α * φ) * (α * φ) = -(lam : ℍ[ℝ]) := neg_eq_iff_eq_neg.mp hαφ_sq
      have hψ_coe : ψ = ((s⁻¹ : ℝ) : ℍ[ℝ]) * (α * φ) :=
        (Quaternion.coe_mul_eq_smul s⁻¹ (α * φ)).symm
      calc
        ψ * ψ = (((s⁻¹ : ℝ) : ℍ[ℝ]) * (α * φ)) * (((s⁻¹ : ℝ) : ℍ[ℝ]) * (α * φ)) := by
          rw [hψ_coe]
        _ = ((s⁻¹ : ℝ) : ℍ[ℝ]) * ((α * φ) * ((s⁻¹ : ℝ) : ℍ[ℝ])) * (α * φ) := by
          simp only [mul_assoc]
        _ = ((s⁻¹ : ℝ) : ℍ[ℝ]) * (((s⁻¹ : ℝ) : ℍ[ℝ]) * (α * φ)) * (α * φ) := by
          rw [Quaternion.coe_commutes s⁻¹ (α * φ)]
        _ = ((s⁻¹ * s⁻¹ : ℝ) : ℍ[ℝ]) * ((α * φ) * (α * φ)) := by
          simp only [Quaternion.coe_mul, mul_assoc]
        _ = ((s⁻¹ * s⁻¹ : ℝ) : ℍ[ℝ]) * (-(lam : ℍ[ℝ])) := by rw [h1]
        _ = -(((s⁻¹ * s⁻¹ * lam : ℝ) : ℍ[ℝ])) := by
          rw [mul_neg, ← Quaternion.coe_mul]
        _ = -1 := by
          have hsc : s⁻¹ * s⁻¹ * lam = 1 := by
            rw [← hs_mul]
            field_simp
          rw [hsc, Quaternion.coe_one]
    obtain ⟨hψ_re, hψ_norm⟩ := re_zero_and_normSq_one_of_sq_eq_neg_one hψ_sq
    have hsim : Quaternion.IsQuatSimilar ψ φ :=
      (Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq ψ φ).mpr
        ⟨hψ_re.trans hφ.2.symm, hψ_norm.trans hφ.1.symm⟩
    rw [Quaternion.isQuatSimilar_iff] at hsim
    obtain ⟨p₀, hp₀_ne, hp₀_eq⟩ := hsim
    let p₁ : ℍ[ℝ] := p₀⁻¹
    have hp₁_ne : p₁ ≠ 0 := inv_ne_zero hp₀_ne
    have hp₁_conj : p₁ * ψ = φ * p₁ := by
      calc
        p₁ * ψ = p₀⁻¹ * ψ * (p₀ * p₀⁻¹) := by rw [mul_inv_cancel₀ hp₀_ne, mul_one]
        _ = (p₀⁻¹ * ψ * p₀) * p₀⁻¹ := by simp only [mul_assoc]
        _ = φ * p₁ := by rw [← hp₀_eq]
    let p : ℍ[ℝ] := (‖p₁‖⁻¹ : ℝ) • p₁
    have hp_norm_ne : ‖p₁‖ ≠ 0 := norm_ne_zero_iff.mpr hp₁_ne
    have hp_norm : ‖p‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp₁_ne)),
        inv_mul_cancel₀ hp_norm_ne]
    have hp_ne : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp_norm]; exact one_ne_zero)
    have hp_conj : p * ψ = φ * p := by
      simp only [p, smul_mul_assoc, mul_smul_comm, hp₁_conj]
    have hp_phi_normSq : Quaternion.normSq (quatPhiConj φ p) = 1 := by
      have hp_ns : Quaternion.normSq p = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hp_norm, mul_one]
      simp [quatPhiConj_def, map_mul, hφ.1, hp_ns]
    have hp_phi_ne : quatPhiConj φ p ≠ 0 := fun h0 ↦
      one_ne_zero (hp_phi_normSq.symm.trans (Quaternion.normSq_eq_zero.mpr h0))
    refine ⟨p, hp_norm, ?_⟩
    suffices hmul : p * α = (s : ℍ[ℝ]) * quatPhiConj φ p by
      rw [hmul, mul_assoc, mul_inv_cancel₀ hp_phi_ne, mul_one]
    apply mul_right_cancel₀ hφ_ne
    have hαφ_eq : α * φ = (s : ℍ[ℝ]) * ψ := by
      simp only [ψ, Quaternion.coe_mul_eq_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    calc
      (p * α) * φ = p * (α * φ) := by rw [mul_assoc]
      _ = p * ((s : ℍ[ℝ]) * ψ) := by rw [hαφ_eq]
      _ = (s : ℍ[ℝ]) * (p * ψ) := by rw [← mul_assoc, ← Quaternion.coe_commutes s p, mul_assoc]
      _ = (s : ℍ[ℝ]) * (φ * p) := by rw [hp_conj]
      _ = ((s : ℍ[ℝ]) * ((-φ) * p * φ)) * φ := by
        calc
          (s : ℍ[ℝ]) * (φ * p) = (s : ℍ[ℝ]) * ((-φ) * p * (-1)) := by noncomm_ring
          _ = (s : ℍ[ℝ]) * ((-φ) * p * (φ * φ)) := by rw [hsq]
          _ = ((s : ℍ[ℝ]) * ((-φ) * p * φ)) * φ := by simp only [mul_assoc]
      _ = ((s : ℍ[ℝ]) * quatPhiConj φ p) * φ := by simp [quatPhiConj_def, hstar]

end Preliminaries

/-! ### Main Theorem 3.22: Unitary $\phi$-congruence upper-triangularization -/

section MainTheorem

private theorem exists_isQuatSimilar_diagonal_of_isUpperTriangular {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : ∀ i j : Fin n, j < i → T i j = 0)
    {mu : ℍ[ℝ]} (hmu : mu ∈ T.rightEigenvalues) :
    ∃ i : Fin n, Quaternion.IsQuatSimilar (T i i) mu := by
  classical
  simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff] at hmu
  obtain ⟨v, hv0, hTv⟩ := hmu
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ v i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv0
    funext i
    by_contra hvi
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  let k : Fin n := S.max' hS
  have hk_mem : k ∈ S := Finset.max'_mem S hS
  have hvk : v k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hrow := congr_fun hTv k
  simp only [Matrix.mulVec, dotProduct] at hrow
  have hsum : ∑ j : Fin n, T k j * v j = T k k * v k := by
    refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
      (fun hk_not ↦ (hk_not (Finset.mem_univ k)).elim)
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [hT k j hlt, zero_mul]
    · have hvj : v j = 0 := by
        by_contra hvj0
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj0⟩
        exact not_lt_of_ge (Finset.le_max' S j hjS) hgt
      rw [hvj, mul_zero]
  rw [hsum] at hrow
  refine ⟨k, ?_⟩
  rw [Quaternion.isQuatSimilar_iff]
  refine ⟨v k, hvk, ?_⟩
  rw [mul_assoc, hrow, ← mul_assoc, inv_mul_cancel₀ hvk, one_mul]

private theorem eq_coe_of_isQuatSimilar_coe {r : ℝ} {mu : ℍ[ℝ]}
    (hsim : Quaternion.IsQuatSimilar (r : ℍ[ℝ]) mu) : mu = (r : ℍ[ℝ]) := by
  obtain ⟨hre, hns⟩ := (Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq (r : ℍ[ℝ]) mu).mp hsim
  have hre' : mu.re = r := by simpa using hre.symm
  simp only [Quaternion.normSq_def', hre'] at hns
  simp at hns
  have him : mu.imI ^ 2 + mu.imJ ^ 2 + mu.imK ^ 2 = 0 := by linarith
  have hi0 : mu.imI = 0 := by nlinarith [sq_nonneg mu.imI, sq_nonneg mu.imJ, sq_nonneg mu.imK]
  have hj0 : mu.imJ = 0 := by nlinarith [sq_nonneg mu.imI, sq_nonneg mu.imJ, sq_nonneg mu.imK]
  have hk0 : mu.imK = 0 := by nlinarith [sq_nonneg mu.imI, sq_nonneg mu.imJ, sq_nonneg mu.imK]
  ext <;> simp [hre', hi0, hj0, hk0]

private theorem mul_phiConj_eq_conj_of_decomp {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions)
    {A U Δ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hA : A = U * Δ * phiConjTranspose φ U) :
    A * phiConj φ A = U * (Δ * phiConj φ Δ) * Uᴴ := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hphi_A : phiConj φ A = phiConj φ U * phiConj φ Δ * Uᴴ := by
    rw [hA, phiConj_mul hunit, phiConj_mul hunit, phiConjTranspose_def,
      phiConj_phiConj_of_mem_pure hφ]
  have hUU' : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hphiU : phiConjTranspose φ U * phiConj φ U = 1 := by
    rw [phiConjTranspose_def, ← phiConj_mul hunit, hUU', phiConj_one hunit]
  calc
    A * phiConj φ A = (U * Δ * phiConjTranspose φ U) * phiConj φ A := by rw [hA]
    _ = (U * Δ * phiConjTranspose φ U) * (phiConj φ U * phiConj φ Δ * Uᴴ) := by rw [hphi_A]
    _ = U * Δ * (phiConjTranspose φ U * phiConj φ U) * phiConj φ Δ * Uᴴ := by
      simp only [Matrix.mul_assoc]
    _ = U * (Δ * phiConj φ Δ) * Uᴴ := by
      rw [hphiU, Matrix.mul_one]
      simp only [Matrix.mul_assoc]

private theorem exists_phiEigenpair_of_mul_phiConj_eigenpair {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {x : Fin n → ℍ[ℝ]} (hx0 : x ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hx : (A * phiConj φ A) *ᵥ x = fun i ↦ x i * (r : ℍ[ℝ])) :
    ∃ (v : Fin n → ℍ[ℝ]) (α : ℍ[ℝ]),
      v ≠ 0 ∧ A *ᵥ vecPhiConj φ v = (fun i ↦ v i * α) ∧
        α * quatPhiConj φ α = (r : ℍ[ℝ]) := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hdouble : A *ᵥ vecPhiConj φ (A *ᵥ vecPhiConj φ x) = fun i ↦ x i * (r : ℍ[ℝ]) := by
    have hvv : vecPhiConj φ (vecPhiConj φ x) = x :=
      funext fun i ↦ quatPhiConj_quatPhiConj_of_mem_pure hφ (x i)
    calc
      A *ᵥ vecPhiConj φ (A *ᵥ vecPhiConj φ x) =
          A *ᵥ (phiConj φ A *ᵥ vecPhiConj φ (vecPhiConj φ x)) := by
        rw [phiConj_mulVec hunit]
      _ = (A * phiConj φ A) *ᵥ x := by rw [hvv, Matrix.mulVec_mulVec]
      _ = fun i ↦ x i * (r : ℍ[ℝ]) := hx
  by_cases hdep : ∃ μ : ℍ[ℝ], A *ᵥ vecPhiConj φ x = fun i ↦ x i * μ
  · obtain ⟨μ, hμ⟩ := hdep
    refine ⟨x, μ, hx0, hμ, ?_⟩
    have hphi_x : vecPhiConj φ (A *ᵥ vecPhiConj φ x) =
        fun i ↦ vecPhiConj φ x i * quatPhiConj φ μ := by
      funext i
      rw [vecPhiConj_apply, congr_fun hμ i, quatPhiConj_mul_of_mem_unit hunit, vecPhiConj_apply]
    have hmul : A *ᵥ (fun i ↦ vecPhiConj φ x i * quatPhiConj φ μ) =
        fun i ↦ x i * (μ * quatPhiConj φ μ) := by
      funext i
      have hi := congr_fun hμ i
      simp only [Matrix.mulVec, dotProduct, ← mul_assoc] at hi ⊢
      rw [← Finset.sum_mul, hi, mul_assoc]
    have heq := hdouble
    rw [hphi_x, hmul] at heq
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx0 (funext h0)
    exact mul_left_cancel₀ hi₀ (congr_fun heq i₀)
  · set s : ℝ := Real.sqrt r
    have hs_sq : (s : ℍ[ℝ]) * quatPhiConj φ (s : ℍ[ℝ]) = (r : ℍ[ℝ]) := by
      rw [quatPhiConj_coe hunit, ← Quaternion.coe_mul, Real.mul_self_sqrt hr]
    let y : Fin n → ℍ[ℝ] := fun i ↦ (A *ᵥ vecPhiConj φ x) i + x i * (s : ℍ[ℝ])
    have hy0 : y ≠ 0 := by
      intro hy_zero
      apply hdep
      refine ⟨-(s : ℍ[ℝ]), funext fun i ↦ ?_⟩
      have hi := congr_fun hy_zero i
      simp only [y, Pi.zero_apply] at hi
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left hi
    have hphi_y : vecPhiConj φ y =
        vecPhiConj φ (A *ᵥ vecPhiConj φ x) + fun i ↦ vecPhiConj φ x i * (s : ℍ[ℝ]) := by
      funext i
      simp only [y, Pi.add_apply, vecPhiConj_apply, quatPhiConj_add,
        quatPhiConj_mul_of_mem_unit hunit, quatPhiConj_coe hunit]
    refine ⟨y, (s : ℍ[ℝ]), hy0, ?_, hs_sq⟩
    rw [hphi_y, Matrix.mulVec_add, hdouble]
    funext i
    have hi : (A *ᵥ fun j ↦ vecPhiConj φ x j * (s : ℍ[ℝ])) i =
        (A *ᵥ vecPhiConj φ x) i * (s : ℍ[ℝ]) := by
      simp only [Matrix.mulVec, dotProduct, ← mul_assoc, Finset.sum_mul]
    simp only [Pi.add_apply, hi, y]
    calc
      x i * (r : ℍ[ℝ]) + (A *ᵥ vecPhiConj φ x) i * (s : ℍ[ℝ]) =
          x i * ((s : ℍ[ℝ]) * (s : ℍ[ℝ])) + (A *ᵥ vecPhiConj φ x) i * (s : ℍ[ℝ]) := by
        rw [← Quaternion.coe_mul, Real.mul_self_sqrt hr]
      _ = ((A *ᵥ vecPhiConj φ x) i + x i * (s : ℍ[ℝ])) * (s : ℍ[ℝ]) := by
        rw [add_mul, mul_assoc, add_comm]

private theorem exists_unit_phiEigenpair_nonneg {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {x : Fin n → ℍ[ℝ]} (hx0 : x ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hx : (A * phiConj φ A) *ᵥ x = fun i ↦ x i * (r : ℍ[ℝ])) :
    ∃ (u₁ : Fin n → ℍ[ℝ]) (s : ℝ),
      0 ≤ s ∧ star u₁ ⬝ᵥ u₁ = 1 ∧ A *ᵥ vecPhiConj φ u₁ = (fun i ↦ u₁ i * (s : ℍ[ℝ])) := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  obtain ⟨v, α, hv0, hv, hα⟩ := exists_phiEigenpair_of_mul_phiConj_eigenpair hφ hx0 hr hx
  let nv : ℝ := ‖WithLp.toLp 2 v‖
  have hnv_pos : 0 < nv := norm_pos_iff.mpr fun h0 ↦
    hv0 (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)
  have hnv_ne : nv ≠ 0 := hnv_pos.ne'
  let v₀ : Fin n → ℍ[ℝ] := fun i ↦ v i * ((nv⁻¹ : ℝ) : ℍ[ℝ])
  have hv₀_dot : star v₀ ⬝ᵥ v₀ = 1 := by
    have hnorm1 : ‖WithLp.toLp 2 v₀‖ = 1 := by
      have hv₀_eq : WithLp.toLp 2 v₀ = (nv⁻¹ : ℝ) • WithLp.toLp 2 v := by
        apply (WithLp.equiv 2 (Fin n → ℍ[ℝ])).injective
        funext i
        change v₀ i = nv⁻¹ • v i
        simp only [v₀]
        rw [← Quaternion.coe_mul_eq_smul, Quaternion.coe_commutes]
      rw [hv₀_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv_pos),
        inv_mul_cancel₀ hnv_ne]
    rw [← WithLp.ofLp_toLp 2 v₀, TauCeti.star_dotProduct_self_ofLp, hnorm1]
    simp
  have hv₀ : A *ᵥ vecPhiConj φ v₀ = fun i ↦ v₀ i * α := by
    have hphi_v₀ : vecPhiConj φ v₀ = fun i ↦ vecPhiConj φ v i * ((nv⁻¹ : ℝ) : ℍ[ℝ]) := by
      funext i
      simp only [v₀, vecPhiConj_apply, quatPhiConj_mul_of_mem_unit hunit, quatPhiConj_coe hunit]
    rw [hphi_v₀]
    funext i
    have hi := congr_fun hv i
    simp only [Matrix.mulVec, dotProduct, ← mul_assoc] at hi ⊢
    rw [← Finset.sum_mul, hi]
    simp only [v₀, mul_assoc]
    rw [← Quaternion.coe_commutes (nv⁻¹ : ℝ) α]
  obtain ⟨p, hp_norm, hp_eq⟩ := exists_unit_quatPhiConj_inv_mul_eq_sqrt hφ α hr hα
  have hp_ne : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp_norm]; exact one_ne_zero)
  let u₁ : Fin n → ℍ[ℝ] := fun i ↦ v₀ i * p⁻¹
  have hu₁_dot : star u₁ ⬝ᵥ u₁ = 1 := by
    have hp_ns : Quaternion.normSq p = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hp_norm, mul_one]
    have hp_inv_ns : Quaternion.normSq p⁻¹ = 1 := by
      rw [map_inv₀, hp_ns, inv_one]
    calc
      star u₁ ⬝ᵥ u₁ = ∑ i : Fin n, star (v₀ i * p⁻¹) * (v₀ i * p⁻¹) := rfl
      _ = ∑ i : Fin n, (star p⁻¹ * (star (v₀ i) * v₀ i)) * p⁻¹ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [star_mul, mul_assoc]
      _ = (∑ i : Fin n, star p⁻¹ * (star (v₀ i) * v₀ i)) * p⁻¹ := by
        rw [← Finset.sum_mul]
      _ = star p⁻¹ * (∑ i : Fin n, star (v₀ i) * v₀ i) * p⁻¹ := by
        rw [← Finset.mul_sum]
      _ = star p⁻¹ * 1 * p⁻¹ := by
        change star p⁻¹ * (star v₀ ⬝ᵥ v₀) * p⁻¹ = _
        rw [hv₀_dot]
      _ = star p⁻¹ * p⁻¹ := by rw [mul_one]
      _ = ((Quaternion.normSq p⁻¹ : ℝ) : ℍ[ℝ]) := Quaternion.star_mul_self p⁻¹
      _ = 1 := by rw [hp_inv_ns, Quaternion.coe_one]
  refine ⟨u₁, Real.sqrt r, Real.sqrt_nonneg r, hu₁_dot, ?_⟩
  have hphi_u₁ : vecPhiConj φ u₁ = fun i ↦ vecPhiConj φ v₀ i * (quatPhiConj φ p)⁻¹ := by
    funext i
    simp only [u₁, vecPhiConj_apply, quatPhiConj_mul_of_mem_unit hunit,
      quatPhiConj_inv_of_mem_unit hunit hp_ne]
  rw [hphi_u₁]
  funext i
  have hi := congr_fun hv₀ i
  simp only [Matrix.mulVec, dotProduct, ← mul_assoc] at hi ⊢
  rw [← Finset.sum_mul, hi]
  simp only [u₁, mul_assoc, ← hp_eq]
  rw [← mul_assoc p⁻¹ p, inv_mul_cancel₀ hp_ne, one_mul]

private def blockOnePlus {n : ℕ} (U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ U₂ i j))

@[simp]
private theorem blockOnePlus_zero_zero {n : ℕ} (U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    blockOnePlus U₂ 0 0 = 1 := rfl

@[simp]
private theorem blockOnePlus_zero_succ {n : ℕ} (U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) (j : Fin n) :
    blockOnePlus U₂ 0 j.succ = 0 := rfl

@[simp]
private theorem blockOnePlus_succ_zero {n : ℕ} (U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) (i : Fin n) :
    blockOnePlus U₂ i.succ 0 = 0 := rfl

@[simp]
private theorem blockOnePlus_succ_succ {n : ℕ} (U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (i j : Fin n) :
    blockOnePlus U₂ i.succ j.succ = U₂ i j := rfl

private theorem blockOnePlus_mem_unitary {n : ℕ} {U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    blockOnePlus U₂ ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU₂ ⊢
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, eq_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
    · have hij := congr_fun₂ hU₂.1 i' j'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.succ_inj] at hij ⊢
      simpa [Fin.sum_univ_succ] using hij
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, eq_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
    · have hij := congr_fun₂ hU₂.2 i' j'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.succ_inj] at hij ⊢
      simpa [Fin.sum_univ_succ] using hij

private def blockUpper {n : ℕ} (s : ℝ) (w : Fin n → ℍ[ℝ])
    (Δ₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Fin.cases (Fin.cases (s : ℍ[ℝ]) w) (fun i ↦ Fin.cases 0 (fun j ↦ Δ₂ i j))

@[simp]
private theorem blockUpper_zero_zero {n : ℕ} (s : ℝ) (w : Fin n → ℍ[ℝ])
    (Δ₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    blockUpper s w Δ₂ 0 0 = (s : ℍ[ℝ]) := rfl

@[simp]
private theorem blockUpper_zero_succ {n : ℕ} (s : ℝ) (w : Fin n → ℍ[ℝ])
    (Δ₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) (j : Fin n) :
    blockUpper s w Δ₂ 0 j.succ = w j := rfl

@[simp]
private theorem blockUpper_succ_zero {n : ℕ} (s : ℝ) (w : Fin n → ℍ[ℝ])
    (Δ₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) (i : Fin n) :
    blockUpper s w Δ₂ i.succ 0 = 0 := rfl

@[simp]
private theorem blockUpper_succ_succ {n : ℕ} (s : ℝ) (w : Fin n → ℍ[ℝ])
    (Δ₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]) (i j : Fin n) :
    blockUpper s w Δ₂ i.succ j.succ = Δ₂ i j := rfl

private theorem submatrix_rightEigenvalues_nonneg {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]} {s : ℝ}
    (hM00 : M 0 0 = (s : ℍ[ℝ])) (hMi0 : ∀ i : Fin n, M i.succ 0 = 0)
    (hM_spec : ∀ mu ∈ (M * phiConj φ M).rightEigenvalues, ∃ r : ℝ, 0 ≤ r ∧ mu = (r : ℍ[ℝ])) :
    let A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ] := fun i j ↦ M i.succ j.succ
    ∀ mu ∈ (A₂ * phiConj φ A₂).rightEigenvalues, ∃ r : ℝ, 0 ≤ r ∧ mu = (r : ℍ[ℝ]) := by
  intro A₂ mu hmu
  by_cases hmu_eq : mu = ((s ^ 2 : ℝ) : ℍ[ℝ])
  · exact ⟨s ^ 2, sq_nonneg s, hmu_eq⟩
  · apply hM_spec
    simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff] at hmu ⊢
    obtain ⟨w, hw0, hw⟩ := hmu
    have hMM00 : (M * phiConj φ M) 0 0 = ((s ^ 2 : ℝ) : ℍ[ℝ]) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, hM00, hMi0, phiConj_apply,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← quatPhiConj_def, quatPhiConj_coe hφ.1, ← Quaternion.coe_mul, sq]
    have hMMi0 : ∀ i : Fin n, (M * phiConj φ M) i.succ 0 = 0 := fun i ↦ by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hMi0]
    have hMMij : ∀ i j : Fin n, (M * phiConj φ M) i.succ j.succ = (A₂ * phiConj φ A₂) i j :=
      fun i j ↦ by
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, hMi0, zero_mul, zero_add, phiConj_apply]
        rfl
    let d : ℍ[ℝ] := -∑ k : Fin n, (M * phiConj φ M) 0 k.succ * w k
    let c : ℍ[ℝ] := d * (((s ^ 2 : ℝ) : ℍ[ℝ]) - mu)⁻¹
    have hsub_ne : ((s ^ 2 : ℝ) : ℍ[ℝ]) - mu ≠ 0 := sub_ne_zero.mpr (Ne.symm hmu_eq)
    refine ⟨Fin.cons c w, fun h0 ↦ hw0 (funext fun i ↦ ?_), funext fun i ↦ ?_⟩
    · simpa using congr_fun h0 i.succ
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          hMM00]
        have hc_eq : ((s ^ 2 : ℝ) : ℍ[ℝ]) * c = d + c * mu := by
          calc
            ((s ^ 2 : ℝ) : ℍ[ℝ]) * c = c * ((s ^ 2 : ℝ) : ℍ[ℝ]) :=
              Quaternion.coe_commutes (s ^ 2) c
            _ = c * ((((s ^ 2 : ℝ) : ℍ[ℝ]) - mu) + mu) := by rw [sub_add_cancel]
            _ = c * (((s ^ 2 : ℝ) : ℍ[ℝ]) - mu) + c * mu := by rw [mul_add]
            _ = d + c * mu := by
              simp only [c, mul_assoc, inv_mul_cancel₀ hsub_ne, mul_one]
        rw [hc_eq]
        simp [d]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          hMMi0, zero_mul, zero_add, hMMij]
        exact congr_fun hw i'

private theorem block_decomp_step {n : ℕ} {φ : ℍ[ℝ]} (hφ : φ ∈ pureUnitQuaternions)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]} {s : ℝ}
    (hM00 : M 0 0 = (s : ℍ[ℝ])) (hMi0 : ∀ i : Fin n, M i.succ 0 = 0)
    {U₂ Δ₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hA₂ : (fun i j : Fin n ↦ M i.succ j.succ) = U₂ * Δ₂ * phiConjTranspose φ U₂) :
    let w : Fin n → ℍ[ℝ] := fun k ↦ ∑ l : Fin n, M 0 l.succ * (phiConj φ U₂) l k
    M = blockOnePlus U₂ * blockUpper s w Δ₂ * phiConjTranspose φ (blockOnePlus U₂) := by
  intro w
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hU₂_right : U₂ * U₂ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU₂.2
  have hphiU₂ : phiConj φ U₂ * phiConjTranspose φ U₂ = 1 := by
    rw [phiConjTranspose_def, ← phiConj_mul hunit, hU₂_right, phiConj_one hunit]
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, hM00, star_mul_self_of_mem_unitQuaternions hunit]
  · simp only [Matrix.mul_apply, Fin.sum_univ_succ, blockOnePlus_zero_zero,
      blockOnePlus_zero_succ, blockUpper_zero_zero, blockUpper_zero_succ,
      phiConjTranspose_apply, blockOnePlus_succ_zero, blockOnePlus_succ_succ,
      one_mul, zero_mul, mul_zero, star_zero, Finset.sum_const_zero, add_zero, zero_add]
    calc
      M 0 j'.succ = ∑ l : Fin n, M 0 l.succ * (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) l j' := by
        simp [Matrix.one_apply]
      _ = ∑ l : Fin n, M 0 l.succ * (phiConj φ U₂ * phiConjTranspose φ U₂) l j' := by
        rw [hphiU₂]
      _ = ∑ l : Fin n, M 0 l.succ *
            ∑ k : Fin n, phiConj φ U₂ l k * phiConjTranspose φ U₂ k j' := by
        simp [Matrix.mul_apply]
      _ = ∑ k : Fin n, (∑ l : Fin n, M 0 l.succ * phiConj φ U₂ l k) *
            phiConjTranspose φ U₂ k j' := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = ∑ k : Fin n, w k * (star φ * star (U₂ j' k) * φ) := rfl
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, hMi0]
  · have hij := congr_fun₂ hA₂ i' j'
    simpa [Matrix.mul_apply, Fin.sum_univ_succ] using hij

/-- **Theorem 3.22**: let $\phi \in \mathbb{S}$ and $A \in M_n(\mathbb{H})$. Then
there exist a unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ and an upper triangular matrix
$\Delta \in M_n(\mathbb{H})$ with nonnegative real diagonal entries such that
$A = U \Delta U^{*\phi}$ if and only if every right eigenvalue of $A \overline{A}^{\phi}$ is a
nonnegative real number. -/
theorem exists_unitary_upperTriangular_phiConjTranspose_iff {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (Δ : Matrix (Fin n) (Fin n) ℍ[ℝ]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      (∀ i j : Fin n, j < i → Δ i j = 0) ∧
      (∀ i : Fin n, ∃ r : ℝ, 0 ≤ r ∧ Δ i i = (r : ℍ[ℝ])) ∧
      A = U * Δ * phiConjTranspose φ U) ↔
    (∀ mu ∈ Matrix.rightEigenvalues (A * phiConj φ A),
      ∃ r : ℝ, 0 ≤ r ∧ mu = (r : ℍ[ℝ])) := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  constructor
  · rintro ⟨U, Δ, hU, hΔ_tri, hΔ_diag, hA⟩ mu hmu
    rw [mul_phiConj_eq_conj_of_decomp hφ hU hA] at hmu
    have hU1 : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
    have hU2 : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
    rw [Matrix.rightEigenvalues_conj_of_mul_eq_one (Δ * phiConj φ Δ) hU1 hU2] at hmu
    have hT_tri : ∀ i j : Fin n, j < i → (Δ * phiConj φ Δ) i j = 0 := by
      intro i j hij
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge k i with hki | hik
      · rw [hΔ_tri i k hki, zero_mul]
      · have hjk : j < k := lt_of_lt_of_le hij hik
        simp [phiConj_apply, hΔ_tri k j hjk]
    obtain ⟨i, hsim⟩ := exists_isQuatSimilar_diagonal_of_isUpperTriangular hT_tri hmu
    obtain ⟨r, hr, hΔii⟩ := hΔ_diag i
    have hTii : (Δ * phiConj φ Δ) i i = ((r * r : ℝ) : ℍ[ℝ]) := by
      simp only [Matrix.mul_apply]
      have hsingle : ∑ k : Fin n, Δ i k * phiConj φ Δ k i = Δ i i * phiConj φ Δ i i := by
        refine Finset.sum_eq_single i (fun k _ hki ↦ ?_)
          (fun hi_not ↦ (hi_not (Finset.mem_univ i)).elim)
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hΔ_tri i k hlt, zero_mul]
        · simp [phiConj_apply, hΔ_tri k i hgt]
      rw [hsingle, hΔii, phiConj_apply, hΔii, ← quatPhiConj_def, quatPhiConj_coe hunit,
        ← Quaternion.coe_mul]
    rw [hTii] at hsim
    exact ⟨r * r, mul_self_nonneg r, eq_coe_of_isQuatSimilar_coe hsim⟩
  · induction n with
    | zero =>
      intro _
      refine ⟨1, 0, one_mem _, fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      exact Matrix.ext fun i _ ↦ Fin.elim0 i
    | succ n ih =>
      intro hspec
      obtain ⟨lam₀, hlam₀⟩ := Matrix.nonempty_rightEigenvalues (A * phiConj φ A)
      obtain ⟨r, hr, rfl⟩ := hspec lam₀ hlam₀
      simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff] at hlam₀
      obtain ⟨x, hx0, hx⟩ := hlam₀
      obtain ⟨u₁, s, hs_nonneg, hu₁_dot, hu₁⟩ := exists_unit_phiEigenpair_nonneg hφ hx0 hr hx
      obtain ⟨V₁, hV₁, hV₁_col⟩ := exists_unitary_col_zero_eq hu₁_dot
      have hV₁_left : V₁ᴴ * V₁ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hV₁.1
      have hV₁_right : V₁ * V₁ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hV₁.2
      have hV₁_phi : phiConj φ V₁ * phiConjTranspose φ V₁ = 1 := by
        rw [phiConjTranspose_def, ← phiConj_mul hunit, hV₁_right, phiConj_one hunit]
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] := V₁ᴴ * A * phiConj φ V₁
      have hM_col0 : ∀ i : Fin (n + 1), M i 0 = if i = 0 then (s : ℍ[ℝ]) else 0 := by
        intro i
        have hAV₁ : ∀ k : Fin (n + 1), (A * phiConj φ V₁) k 0 = V₁ k 0 * (s : ℍ[ℝ]) := by
          intro k
          have hk := congr_fun hu₁ k
          simp only [Matrix.mulVec, dotProduct, vecPhiConj_apply, quatPhiConj_def] at hk
          simp only [Matrix.mul_apply, phiConj_apply, hV₁_col]
          exact hk
        calc
          M i 0 = ((V₁ᴴ * A) * phiConj φ V₁) i 0 := rfl
          _ = ∑ j : Fin (n + 1), (∑ k : Fin (n + 1), V₁ᴴ i k * A k j) *
                phiConj φ V₁ j 0 := by simp [Matrix.mul_apply]
          _ = ∑ k : Fin (n + 1), V₁ᴴ i k * (A * phiConj φ V₁) k 0 := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
          _ = ∑ k : Fin (n + 1), V₁ᴴ i k * (V₁ k 0 * (s : ℍ[ℝ])) := by
            simp_rw [hAV₁]
          _ = (∑ k : Fin (n + 1), V₁ᴴ i k * V₁ k 0) * (s : ℍ[ℝ]) := by
            simp_rw [← mul_assoc, Finset.sum_mul]
          _ = (V₁ᴴ * V₁) i 0 * (s : ℍ[ℝ]) := by simp [Matrix.mul_apply]
          _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) i 0 * (s : ℍ[ℝ]) := by rw [hV₁_left]
          _ = (if i = 0 then (1 : ℍ[ℝ]) else 0) * (s : ℍ[ℝ]) := by simp [Matrix.one_apply]
          _ = if i = 0 then (s : ℍ[ℝ]) else 0 := by split_ifs <;> simp
      have hM00 : M 0 0 = (s : ℍ[ℝ]) := by simp [hM_col0]
      have hMi0 : ∀ i : Fin n, M i.succ 0 = 0 := fun i ↦ by simp [hM_col0]
      have hMM : M * phiConj φ M = V₁ᴴ * (A * phiConj φ A) * V₁ := by
        have hphiM : phiConj φ M = phiConjTranspose φ V₁ * phiConj φ A * V₁ := by
          simp only [M, phiConj_mul hunit, phiConjTranspose_def, phiConj_phiConj_of_mem_pure hφ]
        calc
          M * phiConj φ M = (V₁ᴴ * A * phiConj φ V₁) *
              (phiConjTranspose φ V₁ * phiConj φ A * V₁) := by rw [hphiM]
          _ = V₁ᴴ * A * (phiConj φ V₁ * phiConjTranspose φ V₁) * phiConj φ A * V₁ := by
            simp only [Matrix.mul_assoc]
          _ = V₁ᴴ * (A * phiConj φ A) * V₁ := by
            rw [hV₁_phi, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      have hM_spec : ∀ mu ∈ (M * phiConj φ M).rightEigenvalues,
          ∃ r' : ℝ, 0 ≤ r' ∧ mu = (r' : ℍ[ℝ]) := by
        rw [hMM, Matrix.rightEigenvalues_conj_of_mul_eq_one (A * phiConj φ A) hV₁_left hV₁_right]
        exact hspec
      let A₂ : Matrix (Fin n) (Fin n) ℍ[ℝ] := fun i j ↦ M i.succ j.succ
      obtain ⟨U₂, Δ₂, hU₂, hΔ₂_tri, hΔ₂_diag, hA₂⟩ :=
        ih A₂ (submatrix_rightEigenvalues_nonneg hφ hM00 hMi0 hM_spec)
      let w : Fin n → ℍ[ℝ] := fun k ↦ ∑ l : Fin n, M 0 l.succ * (phiConj φ U₂) l k
      refine ⟨V₁ * blockOnePlus U₂, blockUpper s w Δ₂,
        Submonoid.mul_mem _ hV₁ (blockOnePlus_mem_unitary hU₂), ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · intro hij; exact (lt_irrefl 0 hij).elim
          · intro hij; exact (Nat.not_lt_zero _ hij).elim
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · intro _; rfl
          · intro hij; exact hΔ₂_tri i' j' (Fin.succ_lt_succ_iff.mp hij)
      · intro i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · exact ⟨s, hs_nonneg, rfl⟩
        · exact hΔ₂_diag i'
      · have hM_decomp : M = blockOnePlus U₂ * blockUpper s w Δ₂ *
            phiConjTranspose φ (blockOnePlus U₂) :=
          block_decomp_step hφ hM00 hMi0 hU₂ hA₂
        calc
          A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = (V₁ * V₁ᴴ) * A * (phiConj φ V₁ * phiConjTranspose φ V₁) := by
            rw [hV₁_right, hV₁_phi]
          _ = V₁ * M * phiConjTranspose φ V₁ := by simp only [M, Matrix.mul_assoc]
          _ = V₁ * (blockOnePlus U₂ * blockUpper s w Δ₂ *
                phiConjTranspose φ (blockOnePlus U₂)) * phiConjTranspose φ V₁ := by
            rw [hM_decomp]
          _ = (V₁ * blockOnePlus U₂) * blockUpper s w Δ₂ *
                phiConjTranspose φ (V₁ * blockOnePlus U₂) := by
            rw [phiConjTranspose_mul hunit]
            simp only [Matrix.mul_assoc]

end MainTheorem

/-! ### Example 3.23 and Corollary 3.24: Generalized Autonne--Takagi factorization -/

section AutonneTakagi

/-- **Example 3.23 (lines 1098--1114)**: for $\phi = \mathbf{j}$,
$A = \begin{pmatrix} 1 & 0 \\ \mathbf{j} & 1 \end{pmatrix}$,
$\Delta = \begin{pmatrix} 1 & \mathbf{j} \\ 0 & 1 \end{pmatrix}$, and
$U = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, we have $\phi \in \mathbb{S}$,
$U \in \mathrm{U}_2(\mathbb{H})$, and $A = U \Delta U^{*\phi}$. -/
theorem example_pure_unitary_upperTriangular_phiConjTranspose :
    let φ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![1, 0; ⟨0, 0, 1, 0⟩, 1]
    let Δ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![1, ⟨0, 0, 1, 0⟩; 0, 1]
    let U : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![0, 1; 1, 0]
    φ ∈ pureUnitQuaternions ∧
      U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
      A = U * Δ * phiConjTranspose φ U := by
  intro φ A Δ U
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_pureUnitQuaternions_iff, Quaternion.normSq_def]
    norm_num [φ]
  · rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩ <;>
      · fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      · simp only [A, U, Δ, φ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, phiConjTranspose_apply]
        ext <;> norm_num

/-- **Corollary 3.24 (spectral step)**: if $A \in M_n(\mathbb{H})$ is
$\phi$-Hermitian, then every right eigenvalue of $A \overline{A}^{\phi} = A A^*$ is a
nonnegative real number. -/
theorem isPhiHermitian_rightEigenvalues_mul_phiConj_nonneg {n : ℕ} {φ : ℍ[ℝ]}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : IsPhiHermitian φ A) :
    ∀ mu ∈ Matrix.rightEigenvalues (A * phiConj φ A),
      ∃ r : ℝ, 0 ≤ r ∧ mu = (r : ℍ[ℝ]) := by
  have hconj : phiConj φ A = Aᴴ := (isPhiHermitian_iff_phiConj_eq_conjTranspose φ A).mp hA
  rw [hconj]
  intro mu hmu
  simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff] at hmu
  obtain ⟨x, hx0, hx⟩ := hmu
  let nx : ℝ := ∑ i : Fin n, Quaternion.normSq (x i)
  let ny : ℝ := ∑ k : Fin n, Quaternion.normSq ((Aᴴ *ᵥ x) k)
  have hnx_pos : 0 < nx := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx0 (funext h0)
    have hns_pos : 0 < Quaternion.normSq (x i₀) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (mt Quaternion.normSq_eq_zero.mp hi₀))
    exact lt_of_lt_of_le hns_pos
      (Finset.single_le_sum (fun i _ ↦ Quaternion.normSq_nonneg) (Finset.mem_univ i₀))
  have hny_nonneg : 0 ≤ ny := Finset.sum_nonneg fun _ _ ↦ Quaternion.normSq_nonneg
  have hdot_lhs : star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) = (nx : ℍ[ℝ]) * mu := by
    calc
      star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) = star x ⬝ᵥ (fun i ↦ x i * mu) := by rw [hx]
      _ = ∑ i : Fin n, star (x i) * (x i * mu) := rfl
      _ = (∑ i : Fin n, star (x i) * x i) * mu := by
        simp_rw [← mul_assoc, Finset.sum_mul]
      _ = (star x ⬝ᵥ x) * mu := rfl
      _ = (nx : ℍ[ℝ]) * mu := by rw [TauCeti.star_dotProduct_self_quaternion x]
  have hdot_rhs : star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) = (ny : ℍ[ℝ]) := by
    have hinner : star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) = star (Aᴴ *ᵥ x) ⬝ᵥ (Aᴴ *ᵥ x) := by
      calc
        star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) = star x ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
        _ = (star x ᵥ* A) ⬝ᵥ (Aᴴ *ᵥ x) := Matrix.dotProduct_mulVec (star x) A (Aᴴ *ᵥ x)
        _ = (star x ᵥ* (Aᴴ)ᴴ) ⬝ᵥ (Aᴴ *ᵥ x) := by rw [Matrix.conjTranspose_conjTranspose]
        _ = star (Aᴴ *ᵥ x) ⬝ᵥ (Aᴴ *ᵥ x) := by rw [Matrix.star_mulVec]
    rw [hinner, TauCeti.star_dotProduct_self_quaternion]
  have heq : (nx : ℍ[ℝ]) * mu = (ny : ℍ[ℝ]) := hdot_lhs.symm.trans hdot_rhs
  refine ⟨nx⁻¹ * ny, mul_nonneg (inv_nonneg.mpr hnx_pos.le) hny_nonneg, ?_⟩
  calc
    mu = ((nx⁻¹ * nx : ℝ) : ℍ[ℝ]) * mu := by rw [inv_mul_cancel₀ hnx_pos.ne', Quaternion.coe_one,
      one_mul]
    _ = ((nx⁻¹ : ℝ) : ℍ[ℝ]) * ((nx : ℍ[ℝ]) * mu) := by rw [Quaternion.coe_mul, mul_assoc]
    _ = ((nx⁻¹ : ℝ) : ℍ[ℝ]) * (ny : ℍ[ℝ]) := by rw [heq]
    _ = ((nx⁻¹ * ny : ℝ) : ℍ[ℝ]) := (Quaternion.coe_mul nx⁻¹ ny).symm

/-- **Corollary 3.24 (Generalized Autonne--Takagi factorization)**: if
$\phi \in \mathbb{S}$ and $A \in M_n(\mathbb{H})$ is $\phi$-Hermitian, then there exist a
unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ and nonnegative real numbers
$\sigma_1, \dots, \sigma_n \ge 0$ such that
$$A = U \Sigma U^{*\phi} \quad \text{and} \quad A^* A = \overline{U}^{\phi} \Sigma^2 U^{*\phi},$$
where $\Sigma = \mathrm{diag}(\sigma_1, \dots, \sigma_n)$. -/
theorem autonneTakagi_of_isPhiHermitian {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : IsPhiHermitian φ A) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (σ : Fin n → ℝ),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      (∀ i : Fin n, 0 ≤ σ i) ∧
      A = U * Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ])) * phiConjTranspose φ U ∧
      Aᴴ * A = phiConj φ U * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) *
        phiConjTranspose φ U := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  obtain ⟨U, Δ, hU, hΔ_tri, hΔ_diag, hdecomp⟩ :=
    (exists_unitary_upperTriangular_phiConjTranspose_iff hφ A).mpr
      (isPhiHermitian_rightEigenvalues_mul_phiConj_nonneg hA)
  choose σ hσ_nonneg hΔii using hΔ_diag
  have hU_left : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hphiU_left : (phiConj φ U)ᴴ * phiConj φ U = 1 := by
    rw [phiConj_conjTranspose, phiConjTranspose_def, ← phiConj_mul hunit, hU_left,
      phiConj_one hunit]
  have hphi_eq : phiConj φ Δ = Δᴴ := by
    have h1 : phiConj φ A = Aᴴ := (isPhiHermitian_iff_phiConj_eq_conjTranspose φ A).mp hA
    rw [hdecomp, phiConj_mul hunit, phiConj_mul hunit, phiConjTranspose_def,
      phiConj_phiConj_of_mem_pure hφ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      phiConj_conjTranspose, phiConjTranspose_def,
      Matrix.conjTranspose_conjTranspose] at h1
    calc
      phiConj φ Δ = 1 * phiConj φ Δ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((phiConj φ U)ᴴ * phiConj φ U) * phiConj φ Δ * (Uᴴ * U) := by
        rw [hphiU_left, hU_left]
      _ = (phiConj φ U)ᴴ * (phiConj φ U * phiConj φ Δ * Uᴴ) * U := by
        simp only [Matrix.mul_assoc]
      _ = (phiConj φ U)ᴴ * (phiConj φ U * (Δᴴ * Uᴴ)) * U := by rw [h1]
      _ = ((phiConj φ U)ᴴ * phiConj φ U) * Δᴴ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Δᴴ := by rw [hphiU_left, hU_left, Matrix.one_mul, Matrix.mul_one]
  let diagS : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ]))
  have hΔ_eq_S : Δ = diagS := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [diagS]
    rcases lt_trichotomy i j with hij | hij_eq | hji
    · have hzero : Δ j i = 0 := hΔ_tri j i hij
      have hconj_ij := congr_fun₂ hphi_eq j i
      simp only [phiConj_apply, hzero, mul_zero, zero_mul, Matrix.conjTranspose_apply] at hconj_ij
      rw [Matrix.diagonal_apply_ne _ hij.ne]
      exact star_eq_zero.mp hconj_ij.symm
    · subst hij_eq
      rw [Matrix.diagonal_apply_eq]
      exact hΔii i
    · rw [Matrix.diagonal_apply_ne _ hji.ne']
      exact hΔ_tri i j hji
  have hA_eq : A = U * diagS * phiConjTranspose φ U := hΔ_eq_S ▸ hdecomp
  have hS_star : diagSᴴ = diagS := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [diagS]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij),
        Matrix.conjTranspose_apply]
  have hS_sq : diagS * diagS = Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    rw [← Quaternion.coe_mul, sq]
  refine ⟨U, σ, hU, hσ_nonneg, hA_eq, ?_⟩
  calc
    Aᴴ * A = (U * diagS * phiConjTranspose φ U)ᴴ * (U * diagS * phiConjTranspose φ U) := by
      rw [hA_eq]
    _ = ((phiConjTranspose φ U)ᴴ * diagSᴴ * Uᴴ) * (U * diagS * phiConjTranspose φ U) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (phiConj φ U * diagS * Uᴴ) * (U * diagS * phiConjTranspose φ U) := by
      rw [phiConjTranspose_conjTranspose, phiConjTranspose_def,
        Matrix.conjTranspose_conjTranspose, hS_star]
    _ = phiConj φ U * diagS * (Uᴴ * U) * diagS * phiConjTranspose φ U := by
      simp only [Matrix.mul_assoc]
    _ = phiConj φ U * (diagS * diagS) * phiConjTranspose φ U := by
      rw [hU_left, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = phiConj φ U * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) *
          phiConjTranspose φ U := by rw [hS_sq]

end AutonneTakagi

end Papers.arxiv_2609_22825
