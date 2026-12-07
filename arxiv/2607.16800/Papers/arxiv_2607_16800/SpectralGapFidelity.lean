module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16800.ReachableSaturation

/-!
# Spectral-Gap Fidelity Sandwich, SE Circuit Convergence, and Expressibility Ceiling

Section 4.4 and Appendix B.7 of Hadjidimoulas, Patel, and Kyrillidis (`arXiv:2607.16800v2`):
pure-state overlap fidelity, Hermitian eigenbasis Parseval and spectral decompositions, the
two-sided spectral-gap sandwich, the energy-to-fidelity certificate, the $T$-step single-entangler
(SE) circuit fidelity convergence bound, the strictly positive representability floor and uniform
expressibility ceiling when the ground state lies outside $\mathcal{M}_2$, and two-qubit quantum
Hamiltonian witnesses.

## Main declarations

* `Papers.arxiv_2607_16800.stateFidelity`, `Papers.arxiv_2607_16800.stateFidelity_le_one`,
  `Papers.arxiv_2607_16800.stateFidelity_eq_one_iff_exists_phase`,
  `Papers.arxiv_2607_16800.expectationValue_toEuclideanLin_eq_sum_stateFidelity`,
  `Papers.arxiv_2607_16800.one_sub_stateFidelity_eq_sum_erase`,
  `Papers.arxiv_2607_16800.expectationValue_sub_eigenvalue_eq_sum_erase`:
  pure-state overlap fidelity, global-phase characterization, and Hermitian eigenbasis expansions.
* `Papers.arxiv_2607_16800.spectral_gap_energy_sandwich`,
  `Papers.arxiv_2607_16800.spectral_gap_fidelity_sandwich`,
  `Papers.arxiv_2607_16800.stateFidelity_ge_of_energy_suboptimality`:
  two-sided spectral-gap sandwich and energy-to-fidelity certificate.
* `Papers.arxiv_2607_16800.reachabilityResidual`,
  `Papers.arxiv_2607_16800.se_fidelity_convergence`,
  `Papers.arxiv_2607_16800.optimalEnergy_sub_eigenvalue_pos_of_notMem_reachableSet_two`,
  `Papers.arxiv_2607_16800.stateFidelity_seState_le_expressibility_ceiling`,
  `Papers.arxiv_2607_16800.expressibility_ceiling_of_notMem_reachableSet_two`:
  depth-$D$ reachability residual, $T$-step SE fidelity convergence, strictly positive
  representability floor independent of $D \ge 2$, and uniform $< 1$ fidelity ceiling.
* `Papers.arxiv_2607_16800.twoQubitPauliZSum`,
  `Papers.arxiv_2607_16800.exists_twoQubitPauliZSum_fidelity_convergence_witness`,
  `Papers.arxiv_2607_16800.bellGapHamiltonian`,
  `Papers.arxiv_2607_16800.exists_bellGapHamiltonian_expressibility_ceiling_witness`:
  two-qubit Pauli-$Z$ and Bell-state Hamiltonian witnesses with $\Delta = 2 > 0$.

## Source correspondence (`IP-PDT_new.tex`, `arXiv:2607.16800v2`)

* Section 4.4 Theorem 4.16 & Appendix B.7:
  `stateFidelity`, `stateFidelity_eq_one_iff_exists_phase`,
  `sum_stateFidelity_eigenvectorBasis_eq_one`,
  `expectationValue_toEuclideanLin_eq_sum_stateFidelity`, `one_sub_stateFidelity_eq_sum_erase`,
  `expectationValue_sub_eigenvalue_eq_sum_erase`, `spectral_gap_energy_sandwich`,
  `spectral_gap_fidelity_sandwich`, `stateFidelity_ge_of_energy_suboptimality`.
* Section 4.4 SE circuit fidelity convergence & Remark 4.17:
  `reachabilityResidual`, `optimalEnergy_sub_eigenvalue_nonneg`,
  `optimalEnergy_sub_eigenvalue_le_reachabilityResidual`, `se_fidelity_convergence`,
  `optimalEnergy_sub_eigenvalue_pos_of_notMem_reachableSet_two`,
  `reachabilityResidual_pos_of_notMem_reachableSet_two`,
  `stateFidelity_seState_le_expressibility_ceiling`,
  `expressibility_ceiling_of_notMem_reachableSet_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Real

namespace Papers.arxiv_2607_16800

open QuantumInformation

/-! ### 1. Pure-State Overlap Fidelity and Hermitian Eigenbasis Decompositions -/

/-- Pure-state overlap fidelity $F(\psi_{\mathrm{gs}}, \psi) =
|\langle \psi_{\mathrm{gs}}, \psi \rangle_{\mathbb{C}}|^2$ on a complex inner product space. -/
noncomputable def stateFidelity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ_gs ψ : H) : ℝ := ‖⟪ψ_gs, ψ⟫_ℂ‖ ^ 2

lemma stateFidelity_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ_gs ψ : H) :
    stateFidelity ψ_gs ψ = ‖⟪ψ_gs, ψ⟫_ℂ‖ ^ 2 := rfl

/-- Pure-state overlap fidelity is always nonnegative. -/
theorem stateFidelity_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ_gs ψ : H) : 0 ≤ stateFidelity ψ_gs ψ := sq_nonneg _

/-- Pure-state overlap fidelity is symmetric in its two state arguments. -/
theorem stateFidelity_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ_gs ψ : H) : stateFidelity ψ_gs ψ = stateFidelity ψ ψ_gs := by
  rw [stateFidelity_def, stateFidelity_def, ← inner_conj_symm ψ ψ_gs, RCLike.norm_conj]

/-- Any normalized quantum state has unit overlap fidelity with itself. -/
theorem stateFidelity_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ_gs : H} (h : IsNormalizedState ψ_gs) : stateFidelity ψ_gs ψ_gs = 1 := by
  rw [stateFidelity_def, h.inner_self_eq_one, norm_one, one_pow]

/-- Cauchy–Schwarz upper bound: overlap fidelity between normalized states is at most $1$. -/
theorem stateFidelity_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ_gs ψ : H} (h₁ : IsNormalizedState ψ_gs) (h₂ : IsNormalizedState ψ) :
    stateFidelity ψ_gs ψ ≤ 1 := by
  rw [stateFidelity_def]
  have hcs : ‖⟪ψ_gs, ψ⟫_ℂ‖ ≤ 1 :=
    (norm_inner_le_norm ψ_gs ψ).trans_eq (by rw [h₁.norm_eq_one, h₂.norm_eq_one, mul_one])
  nlinarith [norm_nonneg ⟪ψ_gs, ψ⟫_ℂ]

/-- Between normalized states $\psi_{\mathrm{gs}}$ and $\psi$, unit overlap fidelity holds iff
$\psi = \zeta \cdot \psi_{\mathrm{gs}}$ for a unit-modulus complex phase $|\zeta| = 1$. -/
theorem stateFidelity_eq_one_iff_exists_phase
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ψ_gs ψ : H}
    (h₁ : IsNormalizedState ψ_gs) (h₂ : IsNormalizedState ψ) :
    stateFidelity ψ_gs ψ = 1 ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ψ = ζ • ψ_gs := by
  rw [stateFidelity_def]; constructor
  · intro hf
    have hnorm : ‖⟪ψ_gs, ψ⟫_ℂ‖ = ‖ψ_gs‖ * ‖ψ‖ := by
      rw [h₁.norm_eq_one, h₂.norm_eq_one, mul_one]; nlinarith [norm_nonneg ⟪ψ_gs, ψ⟫_ℂ]
    obtain ⟨ζ, _, hψ⟩ := (norm_inner_eq_norm_iff h₁.ne_zero h₂.ne_zero).mp hnorm
    have hζ := congr_arg norm hψ
    rw [h₂.norm_eq_one, norm_smul, h₁.norm_eq_one, mul_one] at hζ
    exact ⟨ζ, hζ.symm, hψ⟩
  · rintro ⟨ζ, hζ, rfl⟩; rw [inner_smul_right, h₁.inner_self_eq_one, mul_one, hζ, one_pow]

/-- Every eigenvector in `hH.eigenvectorBasis` of a Hermitian matrix $H$ is normalized. -/
theorem isNormalizedState_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    IsNormalizedState (hH.eigenvectorBasis i) :=
  (isNormalizedState_iff _).mpr (hH.eigenvectorBasis.orthonormal.1 i)

/-- Parseval identity across the eigenbasis of a Hermitian matrix $H$:
$\sum_{i \in \iota} F(\mathbf{v}_i, \psi) = \|\psi\|^2$. -/
theorem sum_stateFidelity_eigenvectorBasis_eq_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    ∑ i : ι, stateFidelity (hH.eigenvectorBasis i) ψ = ‖ψ‖ ^ 2 := by
  simp_rw [stateFidelity_def]; exact hH.eigenvectorBasis.sum_sq_norm_inner_right ψ

/-- For a normalized state $\psi$, its eigenbasis overlap fidelities sum to $1$. -/
theorem sum_stateFidelity_eigenvectorBasis_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι} (hψ : IsNormalizedState ψ) :
    ∑ i : ι, stateFidelity (hH.eigenvectorBasis i) ψ = 1 := by
  rw [sum_stateFidelity_eigenvectorBasis_eq_norm_sq hH ψ, hψ.norm_sq_eq_one]

/-- Spectral decomposition of the quantum expectation value of $H$ in terms of `stateFidelity`:
$\langle \psi | H | \psi \rangle = \sum_{i \in \iota} \lambda_i F(\mathbf{v}_i, \psi)$. -/
theorem expectationValue_toEuclideanLin_eq_sum_stateFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    expectationValue (Matrix.toEuclideanLin H) ψ =
      ∑ i : ι, hH.eigenvalues i * stateFidelity (hH.eigenvectorBasis i) ψ := by
  simp_rw [stateFidelity_def]; exact expectationValue_toEuclideanLin_eq_sum_eigenvalues hH ψ

/-- Excited-state Parseval identity for ground-state infidelity of a normalized state $\psi$:
$1 - F(\mathbf{v}_{i_0}, \psi) = \sum_{i \ne i_0} F(\mathbf{v}_i, \psi)$. -/
theorem one_sub_stateFidelity_eq_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i₀ : ι) {ψ : EuclideanSpace ℂ ι}
    (hψ : IsNormalizedState ψ) :
    1 - stateFidelity (hH.eigenvectorBasis i₀) ψ =
      ∑ i ∈ Finset.univ.erase i₀, stateFidelity (hH.eigenvectorBasis i) ψ := by
  have hsum := sum_stateFidelity_eigenvectorBasis_eq_one hH hψ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum; linarith

/-- Excited-state spectral expansion of energy suboptimality for a normalized state $\psi$:
$\langle \psi | H | \psi \rangle - \lambda_{i_0} =
  \sum_{i \ne i_0} (\lambda_i - \lambda_{i_0}) F(\mathbf{v}_i, \psi)$. -/
theorem expectationValue_sub_eigenvalue_eq_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i₀ : ι) {ψ : EuclideanSpace ℂ ι}
    (hψ : IsNormalizedState ψ) :
    expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀ =
      ∑ i ∈ Finset.univ.erase i₀,
        (hH.eigenvalues i - hH.eigenvalues i₀) * stateFidelity (hH.eigenvectorBasis i) ψ := by
  rw [expectationValue_toEuclideanLin_eq_sum_stateFidelity hH ψ]
  have h1 := sum_stateFidelity_eigenvectorBasis_eq_one hH hψ
  calc
    (∑ i : ι, hH.eigenvalues i * stateFidelity (hH.eigenvectorBasis i) ψ) - hH.eigenvalues i₀
        = (∑ i : ι, hH.eigenvalues i * stateFidelity (hH.eigenvectorBasis i) ψ) -
            hH.eigenvalues i₀ * ∑ i : ι, stateFidelity (hH.eigenvectorBasis i) ψ := by
          rw [h1, mul_one]
    _ = ∑ i : ι, (hH.eigenvalues i - hH.eigenvalues i₀) *
          stateFidelity (hH.eigenvectorBasis i) ψ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ Finset.univ.erase i₀, (hH.eigenvalues i - hH.eigenvalues i₀) *
          stateFidelity (hH.eigenvectorBasis i) ψ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), sub_self, zero_mul,
            zero_add]

/-! ### 2. Spectral-Gap Energy–Fidelity Sandwich and Energy-to-Fidelity Certificate -/

/-- Two-sided spectral-gap energy sandwich: if $\Delta \le \lambda_i - \lambda_{i_0}$ for $i \ne
i_0$ and $\lambda_i \le \lambda_{\max}$ for all $i$, then for any normalized state $\psi$,
$\Delta(1 - F(\mathbf{v}_{i_0}, \psi)) \le \langle \psi | H | \psi \rangle - \lambda_{i_0} \le
  (\lambda_{\max} - \lambda_{i_0})(1 - F(\mathbf{v}_{i_0}, \psi))$. -/
theorem spectral_gap_energy_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i₀ : ι) {Δ lam_max : ℝ}
    (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    (h_max : ∀ i, hH.eigenvalues i ≤ lam_max) {ψ : EuclideanSpace ℂ ι} (hψ : IsNormalizedState ψ) :
    Δ * (1 - stateFidelity (hH.eigenvectorBasis i₀) ψ) ≤
        expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀ ∧
      expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀ ≤
        (lam_max - hH.eigenvalues i₀) * (1 - stateFidelity (hH.eigenvectorBasis i₀) ψ) := by
  rw [one_sub_stateFidelity_eq_sum_erase hH i₀ hψ,
    expectationValue_sub_eigenvalue_eq_sum_erase hH i₀ hψ, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (h_gap i (Finset.mem_erase.mp hi).1) (stateFidelity_nonneg _ _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (sub_le_sub_right (h_max i) _)
      (stateFidelity_nonneg _ _)⟩

/-- Two-sided rearranged spectral-gap fidelity sandwich when $\Delta > 0$ and
$\lambda_{\max} - \lambda_{i_0} > 0$:
$1 - (\langle \psi | H | \psi \rangle - \lambda_{i_0}) / \Delta \le F(\mathbf{v}_{i_0}, \psi) \le
  1 - (\langle \psi | H | \psi \rangle - \lambda_{i_0}) / (\lambda_{\max} - \lambda_{i_0})$. -/
theorem spectral_gap_fidelity_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i₀ : ι) {Δ lam_max : ℝ}
    (hΔ : 0 < Δ) (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    (h_max : ∀ i, hH.eigenvalues i ≤ lam_max) (hlam_max : 0 < lam_max - hH.eigenvalues i₀)
    {ψ : EuclideanSpace ℂ ι} (hψ : IsNormalizedState ψ) :
    1 - (expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀) / Δ ≤
        stateFidelity (hH.eigenvectorBasis i₀) ψ ∧
      stateFidelity (hH.eigenvectorBasis i₀) ψ ≤
        1 - (expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀) /
          (lam_max - hH.eigenvalues i₀) := by
  obtain ⟨hlow, hupp⟩ := spectral_gap_energy_sandwich hH i₀ h_gap h_max hψ
  have h1 : 1 - stateFidelity (hH.eigenvectorBasis i₀) ψ ≤
      (expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀) / Δ :=
    (le_div_iff₀ hΔ).mpr (by linarith)
  have h2 : (expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀) /
        (lam_max - hH.eigenvalues i₀) ≤ 1 - stateFidelity (hH.eigenvectorBasis i₀) ψ :=
    (div_le_iff₀ hlam_max).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Energy-to-fidelity certificate: for spectral gap $\Delta > 0$ above $\lambda_{i_0}$, any
normalized state $\psi$ with $\langle \psi | H | \psi \rangle - \lambda_{i_0} \le \varepsilon$
satisfies $1 - \varepsilon / \Delta \le F(\mathbf{v}_{i_0}, \psi)$. -/
theorem stateFidelity_ge_of_energy_suboptimality {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i₀ : ι) {Δ ε : ℝ}
    (hΔ : 0 < Δ) (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    {ψ : EuclideanSpace ℂ ι} (hψ : IsNormalizedState ψ)
    (hε : expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀ ≤ ε) :
    1 - ε / Δ ≤ stateFidelity (hH.eigenvectorBasis i₀) ψ := by
  have hlow : Δ * (1 - stateFidelity (hH.eigenvectorBasis i₀) ψ) ≤
      expectationValue (Matrix.toEuclideanLin H) ψ - hH.eigenvalues i₀ := by
    rw [one_sub_stateFidelity_eq_sum_erase hH i₀ hψ,
      expectationValue_sub_eigenvalue_eq_sum_erase hH i₀ hψ, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (h_gap i (Finset.mem_erase.mp hi).1) (stateFidelity_nonneg _ _)
  have hdiv : 1 - stateFidelity (hH.eigenvectorBasis i₀) ψ ≤ ε / Δ :=
    (le_div_iff₀ hΔ).mpr (by linarith)
  linarith

/-! ### 3. SE Circuit $T$-Step Fidelity Convergence and Expressibility Ceiling -/

/-- Reachability residual $r_D(\boldsymbol{\theta}^\star) = E_D(\boldsymbol{\theta}^\star) -
\lambda_{i_0}$ measuring excess SE circuit energy over the ground eigenvalue $\lambda_{i_0}$. -/
noncomputable def reachabilityResidual {n : ℕ} {H : NQuBitMatrix n} (hH : H.IsHermitian)
    (U_ent : NQuBitMatrix n) (D : ℕ) (i₀ : Fin n → Fin 2) (θ_star : Fin D → LayerParams n) : ℝ :=
  seEnergy H U_ent D θ_star - hH.eigenvalues i₀

lemma reachabilityResidual_def {n : ℕ} {H : NQuBitMatrix n} (hH : H.IsHermitian)
    (U_ent : NQuBitMatrix n) (D : ℕ) (i₀ : Fin n → Fin 2) (θ_star : Fin D → LayerParams n) :
    reachabilityResidual hH U_ent D i₀ θ_star = seEnergy H U_ent D θ_star - hH.eigenvalues i₀ :=
  rfl

private lemma seEnergy_eq_expectationValue {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ)
    (θ : Fin D → LayerParams n) :
    seEnergy H U_ent D θ = expectationValue (Matrix.toEuclideanLin H) (seState U_ent D θ) := by
  rw [seEnergy_def, vqeEnergy_def, ← seState_def, vqeStateEnergy_def]

private lemma isNormalizedState_seState {n : ℕ} {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (D : ℕ) (θ : Fin D → LayerParams n) :
    IsNormalizedState (seState U_ent D θ) :=
  isNormalizedState_of_mem_reachableSet hU ⟨θ, rfl⟩

/-- Variational nonnegativity of the depth-$D$ representability floor
$E_D^\star - \lambda_{i_0}$. -/
theorem optimalEnergy_sub_eigenvalue_nonneg {n : ℕ} {H U_ent : NQuBitMatrix n}
    (hH : H.IsHermitian) (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (D : ℕ) {i₀ : Fin n → Fin 2} (h_min : ∀ i, hH.eigenvalues i₀ ≤ hH.eigenvalues i) :
    0 ≤ optimalEnergy H U_ent D - hH.eigenvalues i₀ := by
  obtain ⟨θ_opt, hopt, _⟩ := exists_seEnergy_eq_optimalEnergy H U_ent D
  have hle : hH.eigenvalues i₀ ≤ seEnergy H U_ent D θ_opt := by
    rw [seEnergy_def]
    exact le_vqeEnergy_of_isHermitian hH (seCircuit_mem_unitaryGroup hU D _) h_min
  linarith

/-- Every depth-$D$ reachability residual is bounded below by the representability floor
$E_D^\star - \lambda_{i_0}$. -/
theorem optimalEnergy_sub_eigenvalue_le_reachabilityResidual {n : ℕ} {H : NQuBitMatrix n}
    (hH : H.IsHermitian) (U_ent : NQuBitMatrix n) (D : ℕ) (i₀ : Fin n → Fin 2)
    (θ_star : Fin D → LayerParams n) :
    optimalEnergy H U_ent D - hH.eigenvalues i₀ ≤ reachabilityResidual hH U_ent D i₀ θ_star := by
  obtain ⟨_, _, hle⟩ := exists_seEnergy_eq_optimalEnergy H U_ent D
  rw [reachabilityResidual_def]; linarith [hle θ_star]

/-- Nonnegativity of `reachabilityResidual` for unitary $\mathbf{U}_{\mathrm{ent}}$ and ground
eigenvalue $\lambda_{i_0}$. -/
theorem reachabilityResidual_nonneg {n : ℕ} {H U_ent : NQuBitMatrix n}
    (hH : H.IsHermitian) (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (D : ℕ) {i₀ : Fin n → Fin 2} (h_min : ∀ i, hH.eigenvalues i₀ ≤ hH.eigenvalues i)
    (θ_star : Fin D → LayerParams n) : 0 ≤ reachabilityResidual hH U_ent D i₀ θ_star :=
  (optimalEnergy_sub_eigenvalue_nonneg hH hU D h_min).trans
    (optimalEnergy_sub_eigenvalue_le_reachabilityResidual hH U_ent D i₀ θ_star)

/-- Depth-$(D+2)$ single-entangler $T$-step ground-state fidelity convergence guarantee: linear
energy contraction at rate $(1 - \eta \mu)^T$ toward $\boldsymbol{\theta}^\star$ implies
$1 - [(1 - \eta \mu)^T (E_{D+2}(\boldsymbol{\theta}^{(0)}) - E_{D+2}(\boldsymbol{\theta}^\star)) +
r_{D+2}(\boldsymbol{\theta}^\star)] / \Delta \le
F(\mathbf{v}_{i_0}, \boldsymbol{\psi}_{D+2}(\boldsymbol{\theta}^{(T)}))$. -/
theorem se_fidelity_convergence {n : ℕ} {H U_ent : NQuBitMatrix n}
    (hH : H.IsHermitian) (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (i₀ : Fin n → Fin 2) {Δ : ℝ} (hΔ : 0 < Δ)
    (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    {D T : ℕ} {η μ : ℝ} (θ_0 θ_star θ_T : Fin (D + 2) → LayerParams n)
    (h_conv : seEnergy H U_ent (D + 2) θ_T - seEnergy H U_ent (D + 2) θ_star ≤
      (1 - η * μ) ^ T * (seEnergy H U_ent (D + 2) θ_0 - seEnergy H U_ent (D + 2) θ_star)) :
    1 - (((1 - η * μ) ^ T *
            (seEnergy H U_ent (D + 2) θ_0 - seEnergy H U_ent (D + 2) θ_star) +
          reachabilityResidual hH U_ent (D + 2) i₀ θ_star) / Δ) ≤
      stateFidelity (hH.eigenvectorBasis i₀) (seState U_ent (D + 2) θ_T) := by
  refine stateFidelity_ge_of_energy_suboptimality hH i₀ hΔ h_gap
    (isNormalizedState_seState hU (D + 2) θ_T) ?_
  rw [← seEnergy_eq_expectationValue, reachabilityResidual_def]; linarith

/-- Strictly positive representability floor for $D \ge 2$: if $\Delta > 0$ and no unit-modulus
phase multiple $\zeta \cdot \mathbf{v}_{i_0}$ lies in $\mathcal{M}_2$, then
$0 < E_D^\star - \lambda_{i_0}$ independently of $D \ge 2$. -/
theorem optimalEnergy_sub_eigenvalue_pos_of_notMem_reachableSet_two
    {n : ℕ} {H U_ent : NQuBitMatrix n} (hH : H.IsHermitian)
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (i₀ : Fin n → Fin 2)
    {Δ : ℝ} (hΔ : 0 < Δ) (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    (h_unreachable : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • hH.eigenvectorBasis i₀ ∉ reachableSet U_ent 2)
    {D : ℕ} (hD : 2 ≤ D) : 0 < optimalEnergy H U_ent D - hH.eigenvalues i₀ := by
  have h_min : ∀ i, hH.eigenvalues i₀ ≤ hH.eigenvalues i := fun i ↦
    if hi : i = i₀ then by rw [hi] else by linarith [h_gap i hi]
  have hnonneg := optimalEnergy_sub_eigenvalue_nonneg hH hU D h_min
  by_contra hnotpos
  obtain ⟨θ_opt, hopt, _⟩ := exists_seEnergy_eq_optimalEnergy H U_ent D
  have hψ_norm := isNormalizedState_seState hU D θ_opt
  have hfid_ge : 1 - 0 / Δ ≤ stateFidelity (hH.eigenvectorBasis i₀) (seState U_ent D θ_opt) := by
    refine stateFidelity_ge_of_energy_suboptimality hH i₀ hΔ h_gap hψ_norm ?_
    rw [← seEnergy_eq_expectationValue, hopt]; linarith
  rw [zero_div, sub_zero] at hfid_ge
  have hfid_le := stateFidelity_le_one (isNormalizedState_eigenvectorBasis hH i₀) hψ_norm
  obtain ⟨ζ, hζ, hstate⟩ :=
    (stateFidelity_eq_one_iff_exists_phase (isNormalizedState_eigenvectorBasis hH i₀) hψ_norm).mp
      (by linarith)
  have hmemD : ζ • hH.eigenvectorBasis i₀ ∈ reachableSet U_ent D := ⟨θ_opt, hstate⟩
  rw [reachableSet_eq_two_of_two_le U_ent hD] at hmemD
  exact h_unreachable ζ hζ hmemD

/-- Strictly positive reachability residual for all $D \ge 2$ and all $\boldsymbol{\theta}$ whenever
no unit-modulus global-phase multiple of the non-degenerate ground state lies in $\mathcal{M}_2$. -/
theorem reachabilityResidual_pos_of_notMem_reachableSet_two
    {n : ℕ} {H U_ent : NQuBitMatrix n} (hH : H.IsHermitian)
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (i₀ : Fin n → Fin 2)
    {Δ : ℝ} (hΔ : 0 < Δ) (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    (h_unreachable : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • hH.eigenvectorBasis i₀ ∉ reachableSet U_ent 2)
    {D : ℕ} (hD : 2 ≤ D) (θ : Fin D → LayerParams n) :
    0 < reachabilityResidual hH U_ent D i₀ θ :=
  (optimalEnergy_sub_eigenvalue_pos_of_notMem_reachableSet_two hH hU i₀ hΔ h_gap h_unreachable
    hD).trans_le (optimalEnergy_sub_eigenvalue_le_reachabilityResidual hH U_ent D i₀ θ)

/-- Uniform expressibility ceiling on ground-state fidelity for $D \ge 2$: when no unit-modulus
phase multiple of the non-degenerate ground state lies in $\mathcal{M}_2$ and
$\lambda_{\max} - \lambda_{i_0} > 0$, every depth-$D$ SE state satisfies
$F(\mathbf{v}_{i_0}, \boldsymbol{\psi}_D(\boldsymbol{\theta})) \le
1 - (E_2^\star - \lambda_{i_0}) / (\lambda_{\max} - \lambda_{i_0}) < 1$. -/
theorem stateFidelity_seState_le_expressibility_ceiling
    {n : ℕ} {H U_ent : NQuBitMatrix n} (hH : H.IsHermitian)
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (i₀ : Fin n → Fin 2)
    {Δ lam_max : ℝ} (hΔ : 0 < Δ) (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    (h_max : ∀ i, hH.eigenvalues i ≤ lam_max) (hlam_max : 0 < lam_max - hH.eigenvalues i₀)
    (h_unreachable : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • hH.eigenvectorBasis i₀ ∉ reachableSet U_ent 2)
    {D : ℕ} (hD : 2 ≤ D) :
    1 - (optimalEnergy H U_ent 2 - hH.eigenvalues i₀) / (lam_max - hH.eigenvalues i₀) < 1 ∧
      ∀ θ : Fin D → LayerParams n,
        stateFidelity (hH.eigenvectorBasis i₀) (seState U_ent D θ) ≤
          1 - (optimalEnergy H U_ent 2 - hH.eigenvalues i₀) / (lam_max - hH.eigenvalues i₀) := by
  have hpos2 := optimalEnergy_sub_eigenvalue_pos_of_notMem_reachableSet_two hH hU i₀ hΔ h_gap
    h_unreachable (le_refl 2)
  refine ⟨by linarith [div_pos hpos2 hlam_max], fun θ ↦ ?_⟩
  have hupp := (spectral_gap_fidelity_sandwich hH i₀ hΔ h_gap h_max hlam_max
    (isNormalizedState_seState hU D θ)).2
  rw [← seEnergy_eq_expectationValue] at hupp
  have hfloor : optimalEnergy H U_ent 2 - hH.eigenvalues i₀ ≤
      seEnergy H U_ent D θ - hH.eigenvalues i₀ := by
    rw [← optimalEnergy_eq_two_of_two_le H U_ent hD]
    exact optimalEnergy_sub_eigenvalue_le_reachabilityResidual hH U_ent D i₀ θ
  have hdiv := div_le_div_of_nonneg_right hfloor hlam_max.le
  linarith

/-- Complete expressibility-ceiling guarantee for $D \ge 2$: when no unit-modulus phase multiple of
the non-degenerate ground state lies in $\mathcal{M}_2$, (1) $E_D^\star - \lambda_{i_0} > 0$,
(2) $r_D(\boldsymbol{\theta}) > 0$ for every $\boldsymbol{\theta}$, and (3) every depth-$D$ SE state
has ground-state fidelity bounded by
$1 - (E_2^\star - \lambda_{i_0}) / (\lambda_{\max} - \lambda_{i_0}) < 1$. -/
theorem expressibility_ceiling_of_notMem_reachableSet_two
    {n : ℕ} {H U_ent : NQuBitMatrix n} (hH : H.IsHermitian)
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (i₀ : Fin n → Fin 2)
    {Δ lam_max : ℝ} (hΔ : 0 < Δ) (h_gap : ∀ i ≠ i₀, Δ ≤ hH.eigenvalues i - hH.eigenvalues i₀)
    (h_max : ∀ i, hH.eigenvalues i ≤ lam_max) (hlam_max : 0 < lam_max - hH.eigenvalues i₀)
    (h_unreachable : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • hH.eigenvectorBasis i₀ ∉ reachableSet U_ent 2)
    {D : ℕ} (hD : 2 ≤ D) :
    0 < optimalEnergy H U_ent D - hH.eigenvalues i₀ ∧
      (∀ θ : Fin D → LayerParams n, 0 < reachabilityResidual hH U_ent D i₀ θ) ∧
      (∀ θ : Fin D → LayerParams n,
        stateFidelity (hH.eigenvectorBasis i₀) (seState U_ent D θ) ≤
          1 - (optimalEnergy H U_ent 2 - hH.eigenvalues i₀) / (lam_max - hH.eigenvalues i₀) ∧
        1 - (optimalEnergy H U_ent 2 - hH.eigenvalues i₀) / (lam_max - hH.eigenvalues i₀) < 1) := by
  obtain ⟨hceil_lt, hceil_le⟩ := stateFidelity_seState_le_expressibility_ceiling hH hU i₀ hΔ h_gap
    h_max hlam_max h_unreachable hD
  exact ⟨optimalEnergy_sub_eigenvalue_pos_of_notMem_reachableSet_two hH hU i₀ hΔ h_gap
      h_unreachable hD,
    reachabilityResidual_pos_of_notMem_reachableSet_two hH hU i₀ hΔ h_gap h_unreachable hD,
    fun θ ↦ ⟨hceil_le θ, hceil_lt⟩⟩

/-! ### 4. Concrete Two-Qubit Quantum Hamiltonian Witnesses -/

/-- Two-qubit longitudinal Pauli-$Z$ Hamiltonian $\mathbf{H}_Z = \mathbf{Z} \otimes \mathbf{I}_2 +
\mathbf{I}_2 \otimes \mathbf{Z} \in \mathrm{NQuBitMatrix}(2)$ with spectrum $\{-2, 0, 0, 2\}$ and
non-degenerate spectral gap $\Delta = 2$. -/
noncomputable def twoQubitPauliZSum : NQuBitMatrix 2 :=
  tensorProdMat ![pauliZ, 1] + tensorProdMat ![1, pauliZ]

lemma twoQubitPauliZSum_def :
    twoQubitPauliZSum = tensorProdMat ![pauliZ, 1] + tensorProdMat ![1, pauliZ] := rfl

/-- The two-qubit Pauli-$Z$ sum Hamiltonian `twoQubitPauliZSum` is Hermitian. -/
theorem twoQubitPauliZSum_isHermitian : twoQubitPauliZSum.IsHermitian := by
  change (tensorProdMat ![pauliZ, 1] + tensorProdMat ![1, pauliZ]).conjTranspose = _
  rw [Matrix.conjTranspose_add, tensorProdMat_conjTranspose, tensorProdMat_conjTranspose]
  have h1 : (fun i : Fin 2 ↦ (![pauliZ, (1 : Matrix (Fin 2) (Fin 2) ℂ)] i).conjTranspose) =
      ![pauliZ, 1] := funext fun i ↦ by fin_cases i <;> simp
  have h2 : (fun i : Fin 2 ↦ (![(1 : Matrix (Fin 2) (Fin 2) ℂ), pauliZ] i).conjTranspose) =
      ![1, pauliZ] := funext fun i ↦ by fin_cases i <;> simp
  rw [h1, h2, twoQubitPauliZSum_def]

private def twoQubitZDiag (x : Fin 2 → Fin 2) : ℝ :=
  (if x 0 = 0 then 1 else -1) + (if x 1 = 0 then 1 else -1)

private lemma fin2_ext {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y :=
  funext fun i ↦ by fin_cases i <;> assumption

private lemma fin2_bits_cases (x : Fin 2 → Fin 2) :
    x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
  have hb (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb (x 0) with h0 | h0 <;> rcases hb (x 1) with h1 | h1
  exacts [Or.inl (fin2_ext h0 h1), Or.inr (Or.inl (fin2_ext h0 h1)),
    Or.inr (Or.inr (Or.inl (fin2_ext h0 h1))), Or.inr (Or.inr (Or.inr (fin2_ext h0 h1)))]

private lemma sum_fin2_bits {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    (∑ x : Fin 2 → Fin 2, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin2_bits_cases x
  have h00 : (![0, 0] : Fin 2 → Fin 2) ∉
      ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ by simpa using congr_fun h 1, fun h ↦ by simpa using congr_fun h 0,
      fun h ↦ by simpa using congr_fun h 0⟩
  have h01 : (![0, 1] : Fin 2 → Fin 2) ∉ ({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ by simpa using congr_fun h 0, fun h ↦ by simpa using congr_fun h 0⟩
  rw [huniv, Finset.sum_insert h00, Finset.sum_insert h01,
    Finset.sum_pair (fun h ↦ by simpa using congr_fun h 1)]; abel

private lemma twoQubitPauliZSum_mulVec (v : (Fin 2 → Fin 2) → ℂ) (x : Fin 2 → Fin 2) :
    twoQubitPauliZSum.mulVec v x = (twoQubitZDiag x : ℂ) * v x := by
  have hdiag_off (a b : Fin 2) (h : a ≠ b) :
      pauliZ a b = 0 ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ) a b = 0 := by
    fin_cases a <;> fin_cases b <;> simp_all
  have hentry (u w : Fin 2 → Fin 2) :
      twoQubitPauliZSum u w = if u = w then (twoQubitZDiag u : ℂ) else 0 := by
    by_cases huw : u = w
    · subst huw; rcases fin2_bits_cases u with rfl | rfl | rfl | rfl <;>
        simp [twoQubitPauliZSum_def, twoQubitZDiag, Fin.prod_univ_two]
    · simp only [huw, ↓reduceIte, twoQubitPauliZSum_def, Matrix.add_apply, tensorProdMat_apply,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hne : u 0 ≠ w 0 ∨ u 1 ≠ w 1 := by by_contra! hc; exact huw (fin2_ext hc.1 hc.2)
      rcases hne with h0 | h1
      · obtain ⟨hz, ho⟩ := hdiag_off _ _ h0; simp [hz, ho]
      · obtain ⟨hz, ho⟩ := hdiag_off _ _ h1; simp [hz, ho]
  simp only [Matrix.mulVec, dotProduct, hentry, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma twoQubitPauliZSum_eigenvalue_at_support (i x : Fin 2 → Fin 2)
    (hx : (twoQubitPauliZSum_isHermitian.eigenvectorBasis i).ofLp x ≠ 0) :
    twoQubitPauliZSum_isHermitian.eigenvalues i = twoQubitZDiag x := by
  have hmul := congr_fun (twoQubitPauliZSum_isHermitian.mulVec_eigenvectorBasis i) x
  rw [twoQubitPauliZSum_mulVec] at hmul; simp only [Pi.smul_apply, Complex.real_smul] at hmul
  have hsub : ((twoQubitPauliZSum_isHermitian.eigenvalues i : ℂ) - (twoQubitZDiag x : ℂ)) *
      (twoQubitPauliZSum_isHermitian.eigenvectorBasis i).ofLp x = 0 := by linear_combination -hmul
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx))

private lemma expectationValue_twoQubitPauliZSum (ψ : NQuBitState 2) :
    expectationValue (Matrix.toEuclideanLin twoQubitPauliZSum) ψ =
      2 * ‖ψ.ofLp ![0, 0]‖ ^ 2 - 2 * ‖ψ.ofLp ![1, 1]‖ ^ 2 := by
  rw [expectationValue_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.toLpLin_apply, twoQubitPauliZSum_mulVec, sum_fin2_bits,
    Pi.star_apply]
  have hm (c : ℝ) (z : ℂ) : (c : ℂ) * z * star z = ((c * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hd : twoQubitZDiag ![0, 0] = 2 ∧ twoQubitZDiag ![0, 1] = 0 ∧
      twoQubitZDiag ![1, 0] = 0 ∧ twoQubitZDiag ![1, 1] = -2 := by norm_num [twoQubitZDiag]
  rw [hm, hm, hm, hm, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  simp only [← Complex.ofReal_add, Complex.ofReal_re]; ring

private noncomputable def bellAngleParams (α : ℝ) : Fin 3 → LayerParams 2 :=
  identityEmbed 0 (fun _ : Fin 1 ↦ ![0, ![α, 0, 0]])

private lemma seState_bellAngleParams_apply (α : ℝ) :
    (seState (cnotRing 2) 3 (bellAngleParams α)).ofLp ![0, 0] = Real.cos (α / 2) ∧
      (seState (cnotRing 2) 3 (bellAngleParams α)).ofLp ![1, 1] = Real.sin (α / 2) := by
  let φ : LayerParams 2 := ![0, ![α, 0, 0]]
  have hst : seState (cnotRing 2) 3 (bellAngleParams α) =
      applyMat (cnotGate (1 : Fin 2) 0 (by decide))
        (applyMat (cnotGate (0 : Fin 2) 1 (by decide))
          (tensorProdState fun q ↦
            Matrix.toEuclideanLin (rotFwd (φ q)) (EuclideanSpace.single 0 1))) := by
    rw [bellAngleParams, seState_identityEmbed (cnotRing 2) (le_refl 1), seState_def, seCircuit_one,
      cnotRing_two, mul_assoc, applyMat_mul, applyMat_mul, ketZero_eq_tensorProdState,
      rotFwdLayer_def, applyMat_tensorProdMat_tensorProdState]
  have hrot0 : Matrix.toEuclideanLin (rotFwd (φ 0)) (EuclideanSpace.single 0 1) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by simp [φ]
  have hrot1 (b : Fin 2) :
      (Matrix.toEuclideanLin (rotFwd (φ 1)) (EuclideanSpace.single 0 1)).ofLp b =
        if b = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ) := by
    have hfwd : rotFwd (φ 1) = rotY α := by simp [φ, rotFwd_def]
    rw [hfwd]; fin_cases b <;> simp [Matrix.toLpLin_apply]
  have hcnot (x : Fin 2 → Fin 2) :
      (seState (cnotRing 2) 3 (bellAngleParams α)).ofLp x =
        (tensorProdState fun q ↦
          Matrix.toEuclideanLin (rotFwd (φ q)) (EuclideanSpace.single 0 1)).ofLp
            (cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) x)) := by
    rw [hst]
    change (applyMat (permMatrix (cnotPerm 1 0 (by decide)))
      (applyMat (permMatrix (cnotPerm 0 1 (by decide))) _)).ofLp x = _
    rw [applyMat_permMatrix_apply, applyMat_permMatrix_apply, cnotPerm_inv, cnotPerm_inv]
  constructor
  · rw [hcnot, show cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) ![0, 0]) = ![0, 0] from
      fin2_ext rfl rfl, tensorProdState_apply, Fin.prod_univ_two, hrot0, hrot1]; simp
  · rw [hcnot, show cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) ![1, 1]) = ![0, 1] from
      fin2_ext rfl rfl, tensorProdState_apply, Fin.prod_univ_two, hrot0, hrot1]; simp

/-- Concrete two-qubit non-vacuity witness on `twoQubitPauliZSum` and `cnotRing 2` at depth
$D + 2 = 3$: the ground eigenvalue is $\lambda_1 = -2$ with spectral gap $\Delta = 2 > 0$ and
$\lambda_{\max} = 2$, and the depth-$3$ SE state at angle $2\pi / 3$ achieves strict interior
ground-state fidelity $F = 3 / 4 \in (0, 1)$, simultaneously satisfying the two-sided spectral-gap
sandwich and the $T$-step SE circuit fidelity convergence certificate ($1 / 2 \le F$). -/
theorem exists_twoQubitPauliZSum_fidelity_convergence_witness :
    ∃ (i₀ : Fin 2 → Fin 2) (θ_0 θ_star θ_T : Fin 3 → LayerParams 2),
      let hH := twoQubitPauliZSum_isHermitian
      hH.eigenvalues i₀ = -2 ∧
      (∀ i ≠ i₀, (2 : ℝ) ≤ hH.eigenvalues i - hH.eigenvalues i₀) ∧
      (∀ i, hH.eigenvalues i ≤ (2 : ℝ)) ∧
      stateFidelity (hH.eigenvectorBasis i₀) (seState (cnotRing 2) 3 θ_T) = 3 / 4 ∧
      0 < stateFidelity (hH.eigenvectorBasis i₀) (seState (cnotRing 2) 3 θ_T) ∧
      stateFidelity (hH.eigenvectorBasis i₀) (seState (cnotRing 2) 3 θ_T) < 1 ∧
      2 * (1 - stateFidelity (hH.eigenvectorBasis i₀) (seState (cnotRing 2) 3 θ_T)) ≤
        seEnergy twoQubitPauliZSum (cnotRing 2) 3 θ_T - hH.eigenvalues i₀ ∧
      seEnergy twoQubitPauliZSum (cnotRing 2) 3 θ_T - hH.eigenvalues i₀ ≤
        (2 - hH.eigenvalues i₀) *
          (1 - stateFidelity (hH.eigenvectorBasis i₀) (seState (cnotRing 2) 3 θ_T)) ∧
      1 - (((1 - (1 / 2 : ℝ) * 1) ^ 2 *
              (seEnergy twoQubitPauliZSum (cnotRing 2) 3 θ_0 -
                seEnergy twoQubitPauliZSum (cnotRing 2) 3 θ_star) +
            reachabilityResidual hH (cnotRing 2) 3 i₀ θ_star) / 2) ≤
        stateFidelity (hH.eigenvectorBasis i₀) (seState (cnotRing 2) 3 θ_T) := by
  let hH := twoQubitPauliZSum_isHermitian
  have hdiag_bounds (x : Fin 2 → Fin 2) :
      twoQubitZDiag x ≤ 2 ∧ (x ≠ ![1, 1] → 0 ≤ twoQubitZDiag x) := by
    rcases fin2_bits_cases x with rfl | rfl | rfl | rfl <;> norm_num [twoQubitZDiag]
  have hex_nz (i : Fin 2 → Fin 2) : ∃ x, (hH.eigenvectorBasis i).ofLp x ≠ 0 := by
    by_contra! hall
    have h0 : hH.eigenvectorBasis i = 0 := by ext x; exact hall x
    have hnorm := (isNormalizedState_eigenvectorBasis hH i).norm_eq_one
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have h_max (i : Fin 2 → Fin 2) : hH.eigenvalues i ≤ 2 := by
    obtain ⟨x, hx⟩ := hex_nz i
    rw [twoQubitPauliZSum_eigenvalue_at_support i x hx]; exact (hdiag_bounds x).1
  have hex_i₀ : ∃ i₀ : Fin 2 → Fin 2, hH.eigenvalues i₀ = -2 := by
    by_contra! hall
    have hge0 (i : Fin 2 → Fin 2) : 0 ≤ hH.eigenvalues i := by
      obtain ⟨x, hx⟩ := hex_nz i
      have hlam := twoQubitPauliZSum_eigenvalue_at_support i x hx
      by_cases hx11 : x = ![1, 1]
      · subst hx11; exfalso; apply hall i; rw [hlam]; norm_num [twoQubitZDiag]
      · rw [hlam]; exact (hdiag_bounds x).2 hx11
    let e₁₁ : NQuBitState 2 := EuclideanSpace.single ![1, 1] 1
    have he₁₁_norm : IsNormalizedState e₁₁ := by simp [e₁₁]
    have hlow := le_expectationValue_toEuclideanLin_of_isHermitian hH he₁₁_norm hge0
    rw [expectationValue_twoQubitPauliZSum] at hlow
    have h00 : e₁₁.ofLp ![0, 0] = 0 := by
      simp [e₁₁, show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] from fun h ↦ by simpa using congr_fun h 0]
    have h11 : e₁₁.ofLp ![1, 1] = 1 := by simp [e₁₁]
    rw [h00, h11, norm_zero, norm_one] at hlow; norm_num at hlow
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hi₀_supp (x : Fin 2 → Fin 2) (hx : x ≠ ![1, 1]) :
      (hH.eigenvectorBasis i₀).ofLp x = 0 := by
    by_contra hnz
    linarith [twoQubitPauliZSum_eigenvalue_at_support i₀ x hnz, (hdiag_bounds x).2 hx]
  have hi₀_norm11 : ‖(hH.eigenvectorBasis i₀).ofLp ![1, 1]‖ ^ 2 = 1 := by
    have hnsq := (isNormalizedState_eigenvectorBasis hH i₀).norm_sq_eq_one
    rw [EuclideanSpace.norm_sq_eq, sum_fin2_bits,
      hi₀_supp ![0, 0] (fun h ↦ by simpa using congr_fun h 0),
      hi₀_supp ![0, 1] (fun h ↦ by simpa using congr_fun h 0),
      hi₀_supp ![1, 0] (fun h ↦ by simpa using congr_fun h 1)] at hnsq
    simpa using hnsq
  have h_gap (i : Fin 2 → Fin 2) (hi : i ≠ i₀) : 2 ≤ hH.eigenvalues i - hH.eigenvalues i₀ := by
    have horth : ⟪hH.eigenvectorBasis i₀, hH.eigenvectorBasis i⟫_ℂ = 0 :=
      hH.eigenvectorBasis.orthonormal.2 hi.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin2_bits] at horth
    simp only [Pi.star_apply, hi₀_supp ![0, 0] (fun h ↦ by simpa using congr_fun h 0),
      hi₀_supp ![0, 1] (fun h ↦ by simpa using congr_fun h 0),
      hi₀_supp ![1, 0] (fun h ↦ by simpa using congr_fun h 1), star_zero, mul_zero,
      zero_add] at horth
    have hi₀_nz : star ((hH.eigenvectorBasis i₀).ofLp ![1, 1]) ≠ 0 := by
      rw [star_ne_zero, ← norm_ne_zero_iff]
      intro h0; rw [h0] at hi₀_norm11; norm_num at hi₀_norm11
    have hi_11 : (hH.eigenvectorBasis i).ofLp ![1, 1] = 0 :=
      (mul_eq_zero.mp horth).resolve_right hi₀_nz
    obtain ⟨x, hx⟩ := hex_nz i
    have hge0 : 0 ≤ hH.eigenvalues i := by
      rw [twoQubitPauliZSum_eigenvalue_at_support i x hx]
      exact (hdiag_bounds x).2 fun h ↦ hx (h ▸ hi_11)
    linarith
  have hE (α : ℝ) : seEnergy twoQubitPauliZSum (cnotRing 2) 3 (bellAngleParams α) =
      2 * Real.cos (α / 2) ^ 2 - 2 * Real.sin (α / 2) ^ 2 := by
    obtain ⟨hc00, hc11⟩ := seState_bellAngleParams_apply α
    rw [seEnergy_eq_expectationValue, expectationValue_twoQubitPauliZSum, hc00, hc11,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  let θ_0 := bellAngleParams 0; let θ_star := bellAngleParams π
  let θ_T := bellAngleParams (2 * π / 3)
  have hE0 : seEnergy twoQubitPauliZSum (cnotRing 2) 3 θ_0 = 2 := by rw [hE]; norm_num
  have hEstar : seEnergy twoQubitPauliZSum (cnotRing 2) 3 θ_star = -2 := by
    rw [hE, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  have hET : seEnergy twoQubitPauliZSum (cnotRing 2) 3 θ_T = -1 := by
    rw [hE, show (2 * π / 3) / 2 = π / 3 by ring, Real.cos_pi_div_three, Real.sin_pi_div_three,
      div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hF : stateFidelity (hH.eigenvectorBasis i₀) (seState (cnotRing 2) 3 θ_T) = 3 / 4 := by
    obtain ⟨_, hc11⟩ := seState_bellAngleParams_apply (2 * π / 3)
    rw [stateFidelity_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin2_bits]
    simp only [Pi.star_apply, hi₀_supp ![0, 0] (fun h ↦ by simpa using congr_fun h 0),
      hi₀_supp ![0, 1] (fun h ↦ by simpa using congr_fun h 0),
      hi₀_supp ![1, 0] (fun h ↦ by simpa using congr_fun h 1), star_zero, mul_zero, zero_add]
    rw [norm_mul, norm_star, mul_pow, hi₀_norm11, mul_one, hc11,
      show (2 * π / 3) / 2 = π / 3 by ring, Real.sin_pi_div_three, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hsand := spectral_gap_energy_sandwich hH i₀ h_gap h_max
    (isNormalizedState_seState (cnotRing_mem_unitaryGroup 2) 3 θ_T)
  rw [← seEnergy_eq_expectationValue] at hsand
  have hconv_cert := se_fidelity_convergence (T := 2) (η := 1 / 2) (μ := 1) hH
    (cnotRing_mem_unitaryGroup 2) i₀ (by norm_num : (0 : ℝ) < 2) h_gap θ_0 θ_star θ_T
    (by rw [hET, hEstar, hE0]; norm_num)
  exact ⟨i₀, θ_0, θ_star, θ_T, hi₀, h_gap, h_max, hF, by linarith, by linarith, hsand.1, hsand.2,
    hconv_cert⟩

/-- Normalized maximally entangled two-qubit Bell state
$|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle) \in \mathrm{NQuBitState}(2)$. -/
noncomputable def bellVec : NQuBitState 2 :=
  WithLp.toLp 2 (fun x ↦ if x 0 = x 1 then ((Real.sqrt 2 : ℂ)⁻¹) else 0)

lemma bellVec_def :
    bellVec = WithLp.toLp 2 (fun x ↦ if x 0 = x 1 then ((Real.sqrt 2 : ℂ)⁻¹) else 0) := rfl

/-- Two-qubit Bell-projector Hamiltonian $\mathbf{H}_{\mathrm{Bell}} = \mathbf{I}_4 -
2|\Phi^+\rangle\langle\Phi^+| \in \mathrm{NQuBitMatrix}(2)$ with entangled ground state
$|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$, ground eigenvalue $-1$, and
threefold excited eigenvalue $+1$ ($\Delta = 2$). -/
noncomputable def bellGapHamiltonian : NQuBitMatrix 2 :=
  1 - (2 : ℂ) • Matrix.of (fun x y ↦ bellVec.ofLp x * star (bellVec.ofLp y))

lemma bellGapHamiltonian_def :
    bellGapHamiltonian =
      1 - (2 : ℂ) • Matrix.of (fun x y ↦ bellVec.ofLp x * star (bellVec.ofLp y)) := rfl

/-- The two-qubit Bell-projector Hamiltonian `bellGapHamiltonian` is Hermitian. -/
theorem bellGapHamiltonian_isHermitian : bellGapHamiltonian.IsHermitian := by
  change bellGapHamiltonian.conjTranspose = bellGapHamiltonian
  rw [bellGapHamiltonian_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Complex.star_def, map_ofNat]
  congr 2; ext x y; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Concrete two-qubit non-vacuity witness for `expressibility_ceiling_of_notMem_reachableSet_two`
across all depths $D \ge 2$: for `bellGapHamiltonian` and the product-preserving entangler
$\mathbf{U}_{\mathrm{ent}} = \mathbf{I}_4$, no global-phase multiple of the entangled ground state
belongs to $\mathcal{M}_2$, so $E_D^\star - \lambda_1 > 0$ and ground-state fidelity is uniformly
bounded below $1$ at every depth $D \ge 2$. -/
theorem exists_bellGapHamiltonian_expressibility_ceiling_witness {D : ℕ} (hD : 2 ≤ D) :
    ∃ i₀ : Fin 2 → Fin 2,
      let hH := bellGapHamiltonian_isHermitian
      hH.eigenvalues i₀ = -1 ∧
      (∀ i ≠ i₀, (2 : ℝ) ≤ hH.eigenvalues i - hH.eigenvalues i₀) ∧
      (∀ i, hH.eigenvalues i ≤ (1 : ℝ)) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • hH.eigenvectorBasis i₀ ∉ reachableSet 1 2) ∧
      0 < optimalEnergy bellGapHamiltonian 1 D - hH.eigenvalues i₀ ∧
      (∀ θ : Fin D → LayerParams 2,
        stateFidelity (hH.eigenvectorBasis i₀) (seState 1 D θ) ≤
          1 - (optimalEnergy bellGapHamiltonian 1 2 - hH.eigenvalues i₀) /
            (1 - hH.eigenvalues i₀) ∧
        1 - (optimalEnergy bellGapHamiltonian 1 2 - hH.eigenvalues i₀) /
          (1 - hH.eigenvalues i₀) < 1) := by
  let hH := bellGapHamiltonian_isHermitian
  have hs2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv,
      Complex.ofReal_ofNat]
  have hbell_inner : ⟪bellVec, bellVec⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin2_bits]
    simp only [bellVec_def, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      one_ne_zero, zero_ne_one, star_zero, mul_zero, add_zero, hs2_sq]
    norm_num
  have hbell_norm : IsNormalizedState bellVec :=
    (isNormalizedState_iff_inner_self_eq_one bellVec).mpr hbell_inner
  have hlin (v : NQuBitState 2) :
      Matrix.toEuclideanLin bellGapHamiltonian v = v - ((2 : ℂ) * ⟪bellVec, v⟫_ℂ) • bellVec := by
    ext x
    simp only [bellGapHamiltonian_def, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Pi.star_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ by ring
  have heig (i : Fin 2 → Fin 2) :
      (⟪bellVec, hH.eigenvectorBasis i⟫_ℂ = 0 ∧ hH.eigenvalues i = 1) ∨
        (⟪bellVec, hH.eigenvectorBasis i⟫_ℂ ≠ 0 ∧ hH.eigenvalues i = -1 ∧
          hH.eigenvectorBasis i = ⟪bellVec, hH.eigenvectorBasis i⟫_ℂ • bellVec) := by
    have hact : Matrix.toEuclideanLin bellGapHamiltonian (hH.eigenvectorBasis i) =
        (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
      ext x; simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) x
    rw [hlin] at hact
    by_cases hc : ⟪bellVec, hH.eigenvectorBasis i⟫_ℂ = 0
    · rw [hc, mul_zero, zero_smul, sub_zero] at hact
      have hsub : ((hH.eigenvalues i : ℂ) - 1) • hH.eigenvectorBasis i = 0 := by
        rw [sub_smul, one_smul, ← hact, sub_self]
      have hlam := sub_eq_zero.mp
        ((smul_eq_zero.mp hsub).resolve_right (isNormalizedState_eigenvectorBasis hH i).ne_zero)
      exact Or.inl ⟨hc, Complex.ofReal_injective hlam⟩
    · have hin := congr_arg (⟪bellVec, ·⟫_ℂ) hact
      rw [inner_sub_right, inner_smul_right, inner_smul_right, hbell_inner, mul_one] at hin
      have hsub : ((hH.eigenvalues i : ℂ) + 1) * ⟪bellVec, hH.eigenvectorBasis i⟫_ℂ = 0 := by
        linear_combination -hin
      have hlam_c : (hH.eigenvalues i : ℂ) = -1 := by
        linear_combination (mul_eq_zero.mp hsub).resolve_right hc
      have hlam : hH.eigenvalues i = -1 := Complex.ofReal_injective (by simpa using hlam_c)
      rw [hlam_c] at hact
      have hvec : (2 : ℂ) • hH.eigenvectorBasis i =
          ((2 : ℂ) * ⟪bellVec, hH.eigenvectorBasis i⟫_ℂ) • bellVec := by
        calc
          (2 : ℂ) • hH.eigenvectorBasis i
              = hH.eigenvectorBasis i - (-1 : ℂ) • hH.eigenvectorBasis i := by
                rw [neg_one_smul, sub_neg_eq_add, ← two_smul ℂ _]
          _ = ((2 : ℂ) * ⟪bellVec, hH.eigenvectorBasis i⟫_ℂ) • bellVec := by
                rw [← hact, sub_sub_cancel]
      have hvec' := congr_arg ((2 : ℂ)⁻¹ • ·) hvec
      simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul,
        inv_mul_cancel_left₀ (two_ne_zero' ℂ)] at hvec'
      exact Or.inr ⟨hc, hlam, hvec'⟩
  have hex_i₀ : ∃ i₀ : Fin 2 → Fin 2, hH.eigenvalues i₀ = -1 := by
    by_contra! hall
    have hge1 (i : Fin 2 → Fin 2) : 1 ≤ hH.eigenvalues i := by
      rcases heig i with ⟨_, h1⟩ | ⟨_, hm1, _⟩; exacts [h1.ge, (hall i hm1).elim]
    have hlow := le_expectationValue_toEuclideanLin_of_isHermitian hH hbell_norm hge1
    rw [expectationValue_apply, hlin, inner_sub_right, inner_smul_right, hbell_inner] at hlow
    norm_num at hlow
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  obtain ⟨hc_nz, _, hi₀_vec⟩ := (heig i₀).resolve_left fun h ↦ by linarith [h.2]
  have h_max (i : Fin 2 → Fin 2) : hH.eigenvalues i ≤ 1 := by
    rcases heig i with ⟨_, h1⟩ | ⟨_, hm1, _⟩ <;> linarith
  have h_gap (i : Fin 2 → Fin 2) (hi : i ≠ i₀) : 2 ≤ hH.eigenvalues i - hH.eigenvalues i₀ := by
    rcases heig i with ⟨_, h1⟩ | ⟨hci_nz, _, hvec⟩
    · linarith
    · exfalso
      have horth : ⟪hH.eigenvectorBasis i₀, hH.eigenvectorBasis i⟫_ℂ = 0 :=
        hH.eigenvectorBasis.orthonormal.2 hi.symm
      rw [hi₀_vec, hvec, inner_smul_left, inner_smul_right, hbell_inner, mul_one] at horth
      exact hci_nz ((mul_eq_zero.mp horth).resolve_left (star_ne_zero.mpr hc_nz))
  have h_unreach (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hmem : ζ • hH.eigenvectorBasis i₀ ∈ reachableSet 1 2) :
      False := by
    rw [reachableSet_two_eq] at hmem
    rcases hmem with ⟨V, hV, R, hR, hst⟩
    rw [mul_one] at hst
    rcases mul_mem_localSU2Subgroup hV hR with ⟨U, _, hVR⟩
    rw [hVR, ketZero_eq_tensorProdState, applyMat_tensorProdMat_tensorProdState] at hst
    let w := fun q ↦ Matrix.toEuclideanLin (U q) (EuclideanSpace.single 0 1)
    have hsegre : (tensorProdState w).ofLp ![0, 0] * (tensorProdState w).ofLp ![1, 1] =
        (tensorProdState w).ofLp ![0, 1] * (tensorProdState w).ofLp ![1, 0] := by
      simp only [tensorProdState_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    set c := ⟪bellVec, hH.eigenvectorBasis i₀⟫_ℂ
    have hi₀_c : hH.eigenvectorBasis i₀ = c • bellVec := hi₀_vec
    rw [← hst, hi₀_c, smul_smul] at hsegre
    simp only [bellVec_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero] at hsegre
    have hζ_nz : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
    have hs2_nz : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hζ_nz hc_nz) hs2_nz)
      (mul_ne_zero (mul_ne_zero hζ_nz hc_nz) hs2_nz) (by linear_combination hsegre)
  obtain ⟨hpos, _, hceil⟩ := expressibility_ceiling_of_notMem_reachableSet_two hH
    (OneMemClass.one_mem _) i₀ (by norm_num : (0 : ℝ) < 2) h_gap h_max (by linarith) h_unreach hD
  exact ⟨i₀, hi₀, h_gap, h_max, h_unreach, hpos, hceil⟩

end Papers.arxiv_2607_16800
