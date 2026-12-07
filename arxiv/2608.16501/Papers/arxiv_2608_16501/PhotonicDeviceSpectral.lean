module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16501.PhotonicDevice

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Finite-Device Bloch Completeness and Triangular Ground-Gap Linkage

This module complements `Papers.arxiv_2608_16501.PhotonicDevice` for Section 7 of Michel Planat's
paper *Symmetry-Fixed Holonomies and Spectral Isolation in Two-Cycle Photonic Geometries: A Square
Parent Manifold for a Qubit and a Hexagonal Qutrit Manifold* (`arXiv:2608.16501v1`).

## Main declarations

- **Bloch-mode orthogonality, basis completeness, and spectral exhaustion
  (`eq:square-device-spectrum`, `eq:triangular-device-spectrum`)**:
  - `Papers.arxiv_2608_16501.blochMode_dotProduct`,
    `Papers.arxiv_2608_16501.blochMode_orthogonal`,
    `Papers.arxiv_2608_16501.blochMode_linearIndependent`,
    `Papers.arxiv_2608_16501.blochMode_span_eq_top`,
    `Papers.arxiv_2608_16501.blochMode_expansion`:
    the $N^2$ Bloch modes $\psi_{p,q}$ are pairwise orthogonal of squared norm $N^2$, linearly
    independent, and span $\mathbb{C}^{N \times N}$.
  - `Papers.arxiv_2608_16501.squareDeviceHamiltonian_eigenvalue_iff`,
    `Papers.arxiv_2608_16501.triangularDeviceHamiltonian_eigenvalue_iff`:
    the Bloch frequencies $\nu_{pq}^\square(u,v)$ and $\nu_{pq}^\triangle(u,v)$ exhaust all
    eigenvalues of the finite $N^2 \times N^2$ Hamiltonians $H_\square/h$ and $H_\triangle/h$.
- **Triangular minimality, spectral gap, and centroid linkage (`eq:triangular-device-gap`)**:
  - `Papers.arxiv_2608_16501.triangularLowestFreq`,
    `Papers.arxiv_2608_16501.triangularLowestFreq_third_twoThirds`,
    `Papers.arxiv_2608_16501.triangularDeviceFreq_third_twoThirds_ground_le`,
    `Papers.arxiv_2608_16501.triangularDeviceFreq_third_twoThirds_excited_ge`,
    `Papers.arxiv_2608_16501.triangularDeviceFreq_third_twoThirds_second_shell`,
    `Papers.arxiv_2608_16501.triangularShellGap_pos`:
    at $(u, v) = (1/3, 2/3)$ for every $N \ge 2$ and $j > 0$, the three degenerate modes
    $(0,0)$, $(0, N-1)$, $(N-1, N-1)$ are globally minimal in the finite $N \times N$ triangular
    spectrum, every other mode lies at least $\Delta_N^\triangle > 0$ above $\nu_\star^\triangle$,
    and $(1, 0)$ attains $\nu_\star^\triangle + \Delta_N^\triangle$.
  - `Papers.arxiv_2608_16501.triangularCentroid_eq_avg_branches`:
    `triangularCentroid` equals the exact average of the three triangular ground branches along
    the $u$-scan $(1/3 + \varepsilon_u, 2/3)$.
-/

public section

open Matrix Complex Real

namespace Papers.arxiv_2608_16501

/-! ### 1. Bloch-Mode Orthogonality, Completeness, and Spectral Exhaustion -/

private lemma sum_fin_exp_phase_diff (N : ℕ) [NeZero N] (p p' : Fin N) :
    (∑ r : Fin N,
      Complex.exp (2 * Real.pi * (((p'.val : ℝ) - (p.val : ℝ)) * (r.val : ℝ) / N) * Complex.I)) =
      if p = p' then (N : ℂ) else 0 := by
  have hNpos : 0 < N := NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hpp'
  · subst hpp'
    simp
  · let ζ : ℂ :=
      Complex.exp (2 * Real.pi * (((p'.val : ℝ) - (p.val : ℝ)) / N) * Complex.I)
    have hterm : ∀ r : ℕ,
        Complex.exp (2 * Real.pi * (((p'.val : ℝ) - (p.val : ℝ)) * (r : ℝ) / N) * Complex.I) =
          ζ ^ r := fun r ↦ by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsum_eq :
        (∑ r : Fin N,
          Complex.exp
            (2 * Real.pi * (((p'.val : ℝ) - (p.val : ℝ)) * (r.val : ℝ) / N) * Complex.I)) =
          ∑ r ∈ Finset.range N, ζ ^ r := by
      calc (∑ r : Fin N,
              Complex.exp
                (2 * Real.pi * (((p'.val : ℝ) - (p.val : ℝ)) * (r.val : ℝ) / N) * Complex.I))
          = ∑ r : Fin N, ζ ^ r.val := Finset.sum_congr rfl fun r _ ↦ hterm r.val
        _ = ∑ r ∈ Finset.range N, ζ ^ r := Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ r) N
    have hζN : ζ ^ N = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hexp :
          (N : ℂ) * (2 * Real.pi * (((p'.val : ℝ) - (p.val : ℝ)) / N) * Complex.I) =
            ((p'.val : ℤ) - (p.val : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hNneC]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I ((p'.val : ℤ) - (p.val : ℤ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : ((((p'.val : ℝ) - (p.val : ℝ)) / N : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
        apply mul_right_cancel₀ h2piI
        calc ((((p'.val : ℝ) - (p.val : ℝ)) / N : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * (((p'.val : ℝ) - (p.val : ℝ)) / N) * Complex.I := by
                push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = ((k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      have hreal : ((p'.val : ℝ) - (p.val : ℝ)) / N = (k : ℝ) := Complex.ofReal_inj.mp hrat
      have hint : (p'.val : ℤ) - (p.val : ℤ) = k * (N : ℤ) := by
        have hmul : (p'.val : ℝ) - (p.val : ℝ) = (k : ℝ) * (N : ℝ) := by
          field_simp [hNne] at hreal
          linarith
        exact_mod_cast hmul
      have hlt1 : -(N : ℤ) < (p'.val : ℤ) - (p.val : ℤ) := by
        have := p.isLt; have := p'.isLt; omega
      have hlt2 : (p'.val : ℤ) - (p.val : ℤ) < (N : ℤ) := by
        have := p.isLt; have := p'.isLt; omega
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · have : k * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
          omega
        · rfl
        · have : (N : ℤ) ≤ k * (N : ℤ) := by nlinarith
          omega
      rw [hk0, zero_mul] at hint
      exact hpp' (Fin.ext (by omega))
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    rw [hsum_eq]
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Exact inner product of two Bloch modes on the $N \times N$ torus: distinct modes are
orthogonal and every mode has squared Euclidean norm $N^2$. -/
theorem blochMode_dotProduct (N : ℕ) [NeZero N] (u v : ℝ) (p q p' q' : Fin N) :
    star (blochMode N u v p q) ⬝ᵥ blochMode N u v p' q' =
      if p = p' ∧ q = q' then (N : ℂ) ^ 2 else 0 := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ r s : Fin N,
      star (blochMode N u v p q) (r, s) * blochMode N u v p' q' (r, s) =
        Complex.exp
            (2 * Real.pi * (((p'.val : ℝ) - (p.val : ℝ)) * (r.val : ℝ) / N) * Complex.I) *
          Complex.exp
            (2 * Real.pi * (((q'.val : ℝ) - (q.val : ℝ)) * (s.val : ℝ) / N) * Complex.I) := by
    intro r s
    simp only [Pi.star_apply, Complex.star_def, blochMode_apply]
    rw [← Complex.exp_conj]
    simp only [map_mul, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      map_natCast]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_mul_sum, sum_fin_exp_phase_diff]
  by_cases hp : p = p' <;> by_cases hq : q = q' <;> simp [hp, hq, sq]

/-- Distinct Bloch modes on the $N \times N$ torus are mutually orthogonal. -/
theorem blochMode_orthogonal (N : ℕ) [NeZero N] (u v : ℝ) {p q p' q' : Fin N}
    (h : (p, q) ≠ (p', q')) :
    star (blochMode N u v p q) ⬝ᵥ blochMode N u v p' q' = 0 := by
  rw [blochMode_dotProduct]
  have hnot : ¬(p = p' ∧ q = q') := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1 h2)
  simp [hnot]

/-- The $N^2$ Bloch modes $\psi_{p,q}$ ($p, q \in \mathrm{Fin}\,N$) are linearly independent
over $\mathbb{C}$. -/
theorem blochMode_linearIndependent (N : ℕ) [NeZero N] (u v : ℝ) :
    LinearIndependent ℂ (fun pq : Fin N × Fin N ↦ blochMode N u v pq.1 pq.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc pq₀
  have hdot : star (blochMode N u v pq₀.1 pq₀.2) ⬝ᵥ
      (∑ pq : Fin N × Fin N, c pq • blochMode N u v pq.1 pq.2) = 0 := by
    rw [hc, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  have hsingle :
      (∑ pq : Fin N × Fin N,
        star (blochMode N u v pq₀.1 pq₀.2) ⬝ᵥ (c pq • blochMode N u v pq.1 pq.2)) =
        c pq₀ * (N : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single pq₀]
    · rw [dotProduct_smul, smul_eq_mul, blochMode_dotProduct]
      simp
    · intro pq _ hpq
      rw [dotProduct_smul, smul_eq_mul, blochMode_orthogonal N u v hpq.symm, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ pq₀) hmem
  rw [hsingle] at hdot
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  exact (mul_eq_zero.mp hdot).resolve_right hN2

/-- The $N^2$ Bloch modes span $\mathbb{C}^{\mathrm{Fin}\,N \times \mathrm{Fin}\,N}$. -/
theorem blochMode_span_eq_top (N : ℕ) [NeZero N] (u v : ℝ) :
    Submodule.span ℂ (Set.range (fun pq : Fin N × Fin N ↦ blochMode N u v pq.1 pq.2)) = ⊤ := by
  refine (blochMode_linearIndependent N u v).span_eq_top_of_card_eq_finrank ?_
  rw [Module.finrank_fintype_fun_eq_card]

/-- Exact Fourier/Bloch mode expansion of any vector $\psi : \mathrm{Fin}\,N \times \mathrm{Fin}\,N
\to \mathbb{C}$. -/
theorem blochMode_expansion (N : ℕ) [NeZero N] (u v : ℝ) (ψ : Fin N × Fin N → ℂ) :
    ψ = ∑ pq : Fin N × Fin N,
      (((N : ℂ) ^ 2)⁻¹ * (star (blochMode N u v pq.1 pq.2) ⬝ᵥ ψ)) •
        blochMode N u v pq.1 pq.2 := by
  have hmem : ψ ∈ Submodule.span ℂ
      (Set.range (fun pq : Fin N × Fin N ↦ blochMode N u v pq.1 pq.2)) := by
    rw [blochMode_span_eq_top]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  rw [← hc]
  refine Finset.sum_congr rfl fun pq₀ _ ↦ ?_
  congr 1
  rw [dotProduct_sum]
  have hdot :
      (∑ pq : Fin N × Fin N,
        star (blochMode N u v pq₀.1 pq₀.2) ⬝ᵥ (c pq • blochMode N u v pq.1 pq.2)) =
        c pq₀ * (N : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single pq₀]
    · rw [dotProduct_smul, smul_eq_mul, blochMode_dotProduct]
      simp
    · intro pq _ hpq
      rw [dotProduct_smul, smul_eq_mul, blochMode_orthogonal N u v hpq.symm, mul_zero]
    · intro hmem'
      exact absurd (Finset.mem_univ pq₀) hmem'
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [hdot]
  calc c pq₀ = (((N : ℂ) ^ 2)⁻¹ * (N : ℂ) ^ 2) * c pq₀ := by rw [inv_mul_cancel₀ hN2, one_mul]
    _ = ((N : ℂ) ^ 2)⁻¹ * (c pq₀ * (N : ℂ) ^ 2) := by ring

private lemma eigenvalue_mem_of_bloch_eigenvectors (N : ℕ) [NeZero N] (u v : ℝ)
    (H : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (lam : Fin N → Fin N → ℝ)
    (heig_bloch : ∀ p q : Fin N, H *ᵥ blochMode N u v p q = (lam p q : ℂ) • blochMode N u v p q)
    {μ : ℂ} {ψ : Fin N × Fin N → ℂ} (hψ : ψ ≠ 0) (heig : H *ᵥ ψ = μ • ψ) :
    ∃ p q : Fin N, μ = (lam p q : ℂ) := by
  have hexp := blochMode_expansion N u v ψ
  let c : Fin N × Fin N → ℂ := fun pq ↦
    ((N : ℂ) ^ 2)⁻¹ * (star (blochMode N u v pq.1 pq.2) ⬝ᵥ ψ)
  have hsome : ∃ pq₀ : Fin N × Fin N, c pq₀ ≠ 0 := by
    by_contra! hzero
    apply hψ
    rw [hexp]
    refine Finset.sum_eq_zero fun pq _ ↦ ?_
    change c pq • blochMode N u v pq.1 pq.2 = 0
    rw [hzero pq, zero_smul]
  obtain ⟨⟨p₀, q₀⟩, hc₀⟩ := hsome
  have hmul : H *ᵥ ψ = ∑ pq : Fin N × Fin N, (c pq * (lam pq.1 pq.2 : ℂ)) •
      blochMode N u v pq.1 pq.2 := by
    conv_lhs => rw [hexp]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    change H *ᵥ (c pq • blochMode N u v pq.1 pq.2) = _
    rw [mulVec_smul, heig_bloch pq.1 pq.2, smul_smul]
  have hrhs : μ • ψ = ∑ pq : Fin N × Fin N, (μ * c pq) • blochMode N u v pq.1 pq.2 := by
    conv_lhs => rw [hexp]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    change μ • (c pq • blochMode N u v pq.1 pq.2) = _
    rw [smul_smul]
  have hdiff : ∑ pq : Fin N × Fin N, (μ * c pq - c pq * (lam pq.1 pq.2 : ℂ)) •
      blochMode N u v pq.1 pq.2 = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hrhs, ← hmul, heig, sub_self]
  have hcoeff := (Fintype.linearIndependent_iff.mp (blochMode_linearIndependent N u v))
    (fun pq ↦ μ * c pq - c pq * (lam pq.1 pq.2 : ℂ)) hdiff (p₀, q₀)
  refine ⟨p₀, q₀, ?_⟩
  have hmul_zero : (μ - (lam p₀ q₀ : ℂ)) * c (p₀, q₀) = 0 := by linear_combination hcoeff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_right hc₀)

/-- **Spectral exhaustion (`eq:square-device-spectrum`)**: $\mu \in \mathbb{C}$ is an
eigenvalue of the $N^2 \times N^2$ square device Hamiltonian $H_\square/h$ if and only if
$\mu = \nu_{pq}^\square(u, v)$ for some $p, q \in \mathrm{Fin}\,N$. -/
theorem squareDeviceHamiltonian_eigenvalue_iff (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) (μ : ℂ) :
    (∃ ψ : Fin N × Fin N → ℂ, ψ ≠ 0 ∧
        squareDeviceHamiltonian N ν_ref j u v *ᵥ ψ = μ • ψ) ↔
      ∃ p q : Fin N, μ = (squareDeviceFreq N ν_ref j u v p q : ℂ) := by
  constructor
  · rintro ⟨ψ, hψ, heig⟩
    exact eigenvalue_mem_of_bloch_eigenvectors N u v (squareDeviceHamiltonian N ν_ref j u v)
      (squareDeviceFreq N ν_ref j u v) (squareDeviceHamiltonian_mulVec_blochMode N ν_ref j u v)
      hψ heig
  · rintro ⟨p, q, rfl⟩
    exact ⟨blochMode N u v p q, blochMode_ne_zero N u v p q,
      squareDeviceHamiltonian_mulVec_blochMode N ν_ref j u v p q⟩

/-- **Spectral exhaustion (`eq:triangular-device-spectrum`)**: $\mu \in \mathbb{C}$ is an
eigenvalue of the $N^2 \times N^2$ triangular device Hamiltonian $H_\triangle/h$ if and only if
$\mu = \nu_{pq}^\triangle(u, v)$ for some $p, q \in \mathrm{Fin}\,N$. -/
theorem triangularDeviceHamiltonian_eigenvalue_iff (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) (μ : ℂ) :
    (∃ ψ : Fin N × Fin N → ℂ, ψ ≠ 0 ∧
        triangularDeviceHamiltonian N ν_ref j u v *ᵥ ψ = μ • ψ) ↔
      ∃ p q : Fin N, μ = (triangularDeviceFreq N ν_ref j u v p q : ℂ) := by
  constructor
  · rintro ⟨ψ, hψ, heig⟩
    exact eigenvalue_mem_of_bloch_eigenvectors N u v (triangularDeviceHamiltonian N ν_ref j u v)
      (triangularDeviceFreq N ν_ref j u v)
      (triangularDeviceHamiltonian_mulVec_blochMode N ν_ref j u v) hψ heig
  · rintro ⟨p, q, rfl⟩
    exact ⟨blochMode N u v p q, blochMode_ne_zero N u v p q,
      triangularDeviceHamiltonian_mulVec_blochMode N ν_ref j u v p q⟩

/-! ### 2. Triangular Minimality, Spectral Gap, and Centroid Linkage -/

/-- Lowest frequency $\min_{p,q} \nu_{pq}^\triangle(u, v)$ of the $N \times N$ triangular
device. -/
noncomputable def triangularLowestFreq (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun pq : Fin N × Fin N ↦ triangularDeviceFreq N ν_ref j u v pq.1 pq.2)

lemma triangularLowestFreq_le (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) (p q : Fin N) :
    triangularLowestFreq N ν_ref j u v ≤ triangularDeviceFreq N ν_ref j u v p q :=
  Finset.inf'_le _ (Finset.mem_univ ((p, q) : Fin N × Fin N))

lemma le_triangularLowestFreq (N : ℕ) [NeZero N] (ν_ref j u v r : ℝ)
    (hr : ∀ p q : Fin N, r ≤ triangularDeviceFreq N ν_ref j u v p q) :
    r ≤ triangularLowestFreq N ν_ref j u v :=
  Finset.le_inf' _ _ fun ⟨p, q⟩ _ ↦ hr p q

private lemma cos_two_pi_div_le_of_dist (N : ℕ) (hN : 2 ≤ N) {d dmin : ℝ}
    (_hd0 : 0 ≤ d) (_hdN : d ≤ N) (hmin0 : 0 ≤ dmin) (hmin_half : dmin ≤ (N : ℝ) / 2)
    (hlo : dmin ≤ d) (hhi : d ≤ (N : ℝ) - dmin) :
    Real.cos (2 * Real.pi * d / N) ≤ Real.cos (2 * Real.pi * dmin / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmin_le_pi : 2 * Real.pi * dmin / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  have hmin_nonneg : 0 ≤ 2 * Real.pi * dmin / (N : ℝ) := by positivity
  rcases le_total d ((N : ℝ) / 2) with hhalf | hhalf
  · have hd_le_pi : 2 * Real.pi * d / (N : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    refine Real.cos_le_cos_of_nonneg_of_le_pi hmin_nonneg hd_le_pi ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (by positivity)) hNpos.le
  · have hsub_eq : 2 * Real.pi - 2 * Real.pi * d / (N : ℝ) =
        2 * Real.pi * ((N : ℝ) - d) / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [← Real.cos_two_pi_sub, hsub_eq]
    have hsub_le_pi : 2 * Real.pi * ((N : ℝ) - d) / (N : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    refine Real.cos_le_cos_of_nonneg_of_le_pi hmin_nonneg hsub_le_pi ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hNpos.le

private lemma cos_third_branch (N : ℕ) (hN : 2 ≤ N) (p : Fin N) :
    let α := 2 * Real.pi / N
    let c := Real.cos (2 * Real.pi * ((p.val : ℝ) + 1 / 3) / N)
    c ≤ Real.cos (α / 3) ∧
    (p.val = 0 → c = Real.cos (α / 3)) ∧
    (p.val = N - 1 → c = Real.cos (2 * α / 3)) ∧
    (1 ≤ p.val ∧ p.val ≤ N - 2 → c ≤ Real.cos (4 * α / 3)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp0 : (0 : ℝ) ≤ p.val := Nat.cast_nonneg _
    have hpN : (p.val : ℝ) + 1 ≤ N := by exact_mod_cast p.isLt
    have hle := cos_two_pi_div_le_of_dist N hN (d := (p.val : ℝ) + 1 / 3) (dmin := 1 / 3)
      (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
    convert hle using 2
    ring
  · intro hp0
    simp only [hp0, Nat.cast_zero, zero_add]
    congr 1; ring
  · intro hplast
    have hp_eq : (p.val : ℝ) = (N : ℝ) - 1 := by
      have : (p.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : p.val + 1 = N)
      linarith
    have harg : 2 * Real.pi * ((p.val : ℝ) + 1 / 3) / (N : ℝ) =
        2 * Real.pi - 2 * (2 * Real.pi / (N : ℝ)) / 3 := by
      rw [hp_eq]; field_simp [hNne]; ring
    rw [harg, Real.cos_two_pi_sub]
  · rintro ⟨hp1, hp2⟩
    have hN3 : 3 ≤ N := by omega
    have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hp1r : (1 : ℝ) ≤ p.val := by exact_mod_cast hp1
    have hp2r : (p.val : ℝ) + 2 ≤ N := by exact_mod_cast (by omega : p.val + 2 ≤ N)
    have hle := cos_two_pi_div_le_of_dist N hN (d := (p.val : ℝ) + 1 / 3) (dmin := 4 / 3)
      (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
    convert hle using 2
    ring

private lemma cos_two_thirds_branch (N : ℕ) (hN : 2 ≤ N) (q : Fin N) :
    let α := 2 * Real.pi / N
    let c := Real.cos (2 * Real.pi * ((q.val : ℝ) + 2 / 3) / N)
    c ≤ Real.cos (α / 3) ∧
    (q.val = N - 1 → c = Real.cos (α / 3)) ∧
    (q.val = 0 → c = Real.cos (2 * α / 3)) ∧
    (1 ≤ q.val ∧ q.val ≤ N - 2 → c ≤ Real.cos (4 * α / 3)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq0 : (0 : ℝ) ≤ q.val := Nat.cast_nonneg _
    have hqN : (q.val : ℝ) + 1 ≤ N := by exact_mod_cast q.isLt
    have hle := cos_two_pi_div_le_of_dist N hN (d := (q.val : ℝ) + 2 / 3) (dmin := 1 / 3)
      (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
    convert hle using 2
    ring
  · intro hqlast
    have hq_eq : (q.val : ℝ) = (N : ℝ) - 1 := by
      have : (q.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : q.val + 1 = N)
      linarith
    have harg : 2 * Real.pi * ((q.val : ℝ) + 2 / 3) / (N : ℝ) =
        2 * Real.pi - (2 * Real.pi / (N : ℝ)) / 3 := by
      rw [hq_eq]; field_simp [hNne]; ring
    rw [harg, Real.cos_two_pi_sub]
  · intro hq0
    simp only [hq0, Nat.cast_zero, zero_add]
    congr 1; ring
  · rintro ⟨hq1, hq2⟩
    have hN3 : 3 ≤ N := by omega
    have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hq1r : (1 : ℝ) ≤ q.val := by exact_mod_cast hq1
    have hq2r : (q.val : ℝ) + 2 ≤ N := by exact_mod_cast (by omega : q.val + 2 ≤ N)
    have hle := cos_two_pi_div_le_of_dist N hN (d := (q.val : ℝ) + 2 / 3) (dmin := 4 / 3)
      (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
    convert hle using 2
    ring

private lemma cos_sub_third_branch (N : ℕ) (hN : 2 ≤ N) (p q : Fin N) :
    let α := 2 * Real.pi / N
    let m : ℤ := ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ)
    let c := Real.cos (2 * Real.pi * ((p.val : ℝ) + 1 / 3) / N -
      2 * Real.pi * ((q.val : ℝ) + 2 / 3) / N)
    c ≤ Real.cos (α / 3) ∧
    (m = 1 → c = Real.cos (2 * α / 3)) ∧
    (2 ≤ m → c ≤ Real.cos (4 * α / 3)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let d : ℤ := (p.val : ℤ) - (q.val : ℤ)
  let k : ℤ := d / (N : ℤ)
  let m : ℤ := d % (N : ℤ)
  have hm0 : 0 ≤ m := Int.emod_nonneg d (Nat.cast_ne_zero.mpr (by omega))
  have hmN : m < (N : ℤ) := Int.emod_lt_of_pos d (Nat.cast_pos.mpr (by omega))
  have hd_eq : (d : ℝ) = (N : ℝ) * (k : ℝ) + (m : ℝ) := by
    have : d = (N : ℤ) * k + m := (Int.mul_ediv_add_emod d (N : ℤ)).symm
    exact_mod_cast this
  have hc_eq : Real.cos (2 * Real.pi * ((p.val : ℝ) + 1 / 3) / N -
      2 * Real.pi * ((q.val : ℝ) + 2 / 3) / N) =
      Real.cos (2 * Real.pi * ((m : ℝ) - 1 / 3) / N) := by
    have hdiff :
        2 * Real.pi * ((p.val : ℝ) + 1 / 3) / (N : ℝ) -
          2 * Real.pi * ((q.val : ℝ) + 2 / 3) / (N : ℝ) =
          2 * Real.pi * ((m : ℝ) - 1 / 3) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
      have hdpq : (d : ℝ) = (p.val : ℝ) - (q.val : ℝ) := by push_cast [d]; ring
      calc 2 * Real.pi * ((p.val : ℝ) + 1 / 3) / (N : ℝ) -
              2 * Real.pi * ((q.val : ℝ) + 2 / 3) / (N : ℝ)
          = 2 * Real.pi * ((d : ℝ) - 1 / 3) / (N : ℝ) := by rw [hdpq]; ring
        _ = 2 * Real.pi * (((N : ℝ) * (k : ℝ) + (m : ℝ)) - 1 / 3) / (N : ℝ) := by rw [hd_eq]
        _ = 2 * Real.pi * ((m : ℝ) - 1 / 3) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
            field_simp [hNne]; ring
    rw [hdiff, Real.cos_add_int_mul_two_pi]
  rw [hc_eq]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hm0 with hm_zero | hm_pos
    · have hm_r : (m : ℝ) = 0 := by exact_mod_cast hm_zero.symm
      rw [hm_r]
      have harg : 2 * Real.pi * ((0 : ℝ) - 1 / 3) / (N : ℝ) =
          -((2 * Real.pi / (N : ℝ)) / 3) := by ring
      rw [harg, Real.cos_neg]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hmNr : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ N)
      have hle := cos_two_pi_div_le_of_dist N hN (d := (m : ℝ) - 1 / 3) (dmin := 1 / 3)
        (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
      convert hle using 2
      ring
  · intro hm1
    change m = 1 at hm1
    have hm1r : (m : ℝ) = 1 := by exact_mod_cast hm1
    rw [hm1r]
    congr 1; ring
  · intro hm2
    change 2 ≤ m at hm2
    have hN3 : 3 ≤ N := by omega
    have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hmNr : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ N)
    have hle := cos_two_pi_div_le_of_dist N hN (d := (m : ℝ) - 1 / 3) (dmin := 4 / 3)
      (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
    convert hle using 2
    ring

private lemma cos_alpha_third_add_cos_four_alpha_third_le (N : ℕ) (hN : 3 ≤ N) :
    let α := 2 * Real.pi / N
    Real.cos (α / 3) + Real.cos (4 * α / 3) ≤ 2 * Real.cos (2 * α / 3) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set β : ℝ := (2 * Real.pi / (N : ℝ)) / 3
  have hβ_nonneg : 0 ≤ β := by positivity
  have hβ_le : β ≤ 7 / 10 := by
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d4]
    rw [show β = 2 * Real.pi / (3 * (N : ℝ)) by dsimp [β]; ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hc_lb : (3 / 4 : ℝ) ≤ Real.cos β := by
    have h1 : 1 - β ^ 2 / 2 ≤ Real.cos β := by
      have h2 := Real.cos_two_mul (β / 2)
      have hsc := Real.sin_sq_add_cos_sq (β / 2)
      rw [show 2 * (β / 2) = β by ring] at h2
      have hsin : Real.sin (β / 2) ≤ β / 2 := by
        rcases eq_or_lt_of_le hβ_nonneg with h0 | hpos
        · rw [← h0]; simp
        · exact (Real.sin_lt (half_pos hpos)).le
      have hsin_nonneg : 0 ≤ Real.sin (β / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
      nlinarith
    nlinarith
  have hc_ub : Real.cos β ≤ 1 := Real.cos_le_one β
  have hc2 : Real.cos (2 * (2 * Real.pi / (N : ℝ)) / 3) = 2 * Real.cos β ^ 2 - 1 := by
    rw [show 2 * (2 * Real.pi / (N : ℝ)) / 3 = 2 * β by dsimp [β]; ring, Real.cos_two_mul]
  have hc4 : Real.cos (4 * (2 * Real.pi / (N : ℝ)) / 3) = 2 * (2 * Real.cos β ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * (2 * Real.pi / (N : ℝ)) / 3 = 2 * (2 * β) by dsimp [β]; ring,
      Real.cos_two_mul, Real.cos_two_mul]
  dsimp only
  rw [show (2 * Real.pi / (N : ℝ)) / 3 = β by rfl, hc2, hc4]
  set c : ℝ := Real.cos β
  have hpoly : 2 * (2 * c ^ 2 - 1) - (c + (2 * (2 * c ^ 2 - 1) ^ 2 - 1)) =
      (1 - c) * (4 * c * (2 * c ^ 2 - 1) + 8 * c ^ 2 - 3) := by ring
  have hfac1 : 0 ≤ 1 - c := by linarith
  have h2c : 0 ≤ 2 * c ^ 2 - 1 := by nlinarith
  have hfac2 : 0 ≤ 4 * c * (2 * c ^ 2 - 1) + 8 * c ^ 2 - 3 := by nlinarith
  linarith [mul_nonneg hfac1 hfac2]

private lemma cos_four_alpha_third_le_cos_two_alpha_third (N : ℕ) (hN : 3 ≤ N) :
    let α := 2 * Real.pi / N
    Real.cos (4 * α / 3) ≤ Real.cos (2 * α / 3) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [show 4 * (2 * Real.pi / (N : ℝ)) / 3 = 8 * Real.pi / (3 * (N : ℝ)) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  · rw [show 2 * (2 * Real.pi / (N : ℝ)) / 3 = 4 * Real.pi / (3 * (N : ℝ)) by ring,
      show 4 * (2 * Real.pi / (N : ℝ)) / 3 = 8 * Real.pi / (3 * (N : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)

/-- For every $N \ge 2$ and $j > 0$, the triangular shell gap $\Delta_N^\triangle$ is strictly
positive. -/
theorem triangularShellGap_pos (N : ℕ) (hN : 2 ≤ N) {j : ℝ} (hj : 0 < j) :
    0 < triangularShellGap N j := by
  rw [triangularShellGap_def]
  dsimp only
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hN with rfl | hN3
  · norm_num
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      show 4 * Real.pi / 3 = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  · have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    set α : ℝ := 2 * Real.pi / (N : ℝ)
    have hlt1 : Real.cos (2 * α / 3) < Real.cos (α / 3) := by
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · rw [show 2 * α / 3 = 4 * Real.pi / (3 * (N : ℝ)) by dsimp [α]; ring,
          div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      · have : 0 < α / 3 := by dsimp [α]; positivity
        linarith
    have hlt2 : Real.cos (4 * α / 3) < Real.cos (α / 3) := by
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · rw [show 4 * α / 3 = 8 * Real.pi / (3 * (N : ℝ)) by dsimp [α]; ring,
          div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      · have : 0 < α / 3 := by dsimp [α]; positivity
        linarith
    nlinarith

/-- **Equation**: at $(u, v) = (1/3, 2/3)$ for any $N \ge 2$ and $j > 0$, every mode outside
$\{(0, 0), (0, N - 1), (N - 1, N - 1)\}$ lies at least $\Delta_N^\triangle$ above the threefold
ground manifold $\nu_\star^\triangle$. -/
theorem triangularDeviceFreq_third_twoThirds_excited_ge (N : ℕ) (hN : 2 ≤ N) (ν_ref j : ℝ)
    (hj : 0 < j) (p q : Fin N)
    (hnot : ¬ ((p.val = 0 ∧ q.val = 0) ∨ (p.val = 0 ∧ q.val = N - 1) ∨
      (p.val = N - 1 ∧ q.val = N - 1))) :
    triangularBaseFreq N ν_ref j + triangularShellGap N j ≤
      triangularDeviceFreq N ν_ref j (1 / 3) (2 / 3) p q := by
  rw [triangularBaseFreq_def, triangularShellGap_def, triangularDeviceFreq_def]
  dsimp only
  set α : ℝ := 2 * Real.pi / (N : ℝ)
  set c1 : ℝ := Real.cos (2 * Real.pi * ((p.val : ℝ) + 1 / 3) / N)
  set c2 : ℝ := Real.cos (2 * Real.pi * ((q.val : ℝ) + 2 / 3) / N)
  set c3 : ℝ := Real.cos (2 * Real.pi * ((p.val : ℝ) + 1 / 3) / N -
    2 * Real.pi * ((q.val : ℝ) + 2 / 3) / N)
  suffices hsum : c1 + c2 + c3 ≤ 2 * Real.cos (2 * α / 3) + Real.cos (4 * α / 3) by
    dsimp only [c1, c2, c3, α] at hsum
    nlinarith
  dsimp only [c1, c2, c3, α]
  obtain ⟨hc1_max, hc1_0, hc1_last, hc1_mid⟩ := cos_third_branch N hN p
  obtain ⟨hc2_max, hc2_last, hc2_0, hc2_mid⟩ := cos_two_thirds_branch N hN q
  obtain ⟨hc3_max, hc3_1, hc3_2⟩ := cos_sub_third_branch N hN p q
  by_cases hp0 : p.val = 0
  · have hq0 : q.val ≠ 0 := fun h ↦ hnot (Or.inl ⟨hp0, h⟩)
    have hqN : q.val ≠ N - 1 := fun h ↦ hnot (Or.inr (Or.inl ⟨hp0, h⟩))
    have hN3 : 3 ≤ N := by have := q.isLt; omega
    have hq_mid : 1 ≤ q.val ∧ q.val ≤ N - 2 := by have := q.isLt; omega
    have hm_ge2 : 2 ≤ ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) := by
      have hrem : ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) = (N : ℤ) - (q.val : ℤ) := by
        rw [hp0, Nat.cast_zero, zero_sub]
        have hq_pos : 0 < (q.val : ℤ) := by exact_mod_cast hq_mid.1
        have hq_lt : (q.val : ℤ) < (N : ℤ) := by exact_mod_cast q.isLt
        rw [show -(q.val : ℤ) = (N : ℤ) - (q.val : ℤ) + (-1) * (N : ℤ) by ring,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hrem]
      have hq_le : (q.val : ℤ) ≤ (N : ℤ) - 2 := by omega
      linarith
    have h1 := hc1_0 hp0
    have h2 := hc2_mid hq_mid
    have h3 := hc3_2 hm_ge2
    have h4 := cos_alpha_third_add_cos_four_alpha_third_le N hN3
    linarith
  · by_cases hpN : p.val = N - 1
    · have hqN : q.val ≠ N - 1 := fun h ↦ hnot (Or.inr (Or.inr ⟨hpN, h⟩))
      have h1 := hc1_last hpN
      by_cases hq0 : q.val = 0
      · have h2 := hc2_0 hq0
        rcases eq_or_lt_of_le hN with rfl | hN3
        · have hm1 : ((p.val : ℤ) - (q.val : ℤ)) % (2 : ℤ) = 1 := by
            rw [hpN, hq0]; decide
          have h3 := hc3_1 hm1
          simp only [Nat.cast_ofNat] at h1 h2 h3 ⊢
          have hcos4 :
              Real.cos (4 * (2 * Real.pi / 2) / 3) = Real.cos (2 * (2 * Real.pi / 2) / 3) := by
            rw [show 4 * (2 * Real.pi / 2) / 3 =
                2 * Real.pi - 2 * (2 * Real.pi / 2) / 3 by ring,
              Real.cos_two_pi_sub]
          linarith
        · have hm_ge2 : 2 ≤ ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) := by
            rw [hpN, hq0, Nat.cast_zero, sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
            omega
          have h3 := hc3_2 hm_ge2
          linarith
      · have hN3 : 3 ≤ N := by have := q.isLt; omega
        have hq_mid : 1 ≤ q.val ∧ q.val ≤ N - 2 := by have := q.isLt; omega
        have h2 := hc2_mid hq_mid
        have hm_ge1 : ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) = 1 ∨
            2 ≤ ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) := by
          have hrem : ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) = (N : ℤ) - 1 - (q.val : ℤ) := by
            rw [hpN, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            have hq_lt : (q.val : ℤ) < (N : ℤ) := by exact_mod_cast q.isLt
            rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        rcases hm_ge1 with hm1 | hm2
        · have h3 := hc3_1 hm1
          linarith
        · have h3 := hc3_2 hm2
          have h4 := cos_four_alpha_third_le_cos_two_alpha_third N hN3
          linarith
    · have hN3 : 3 ≤ N := by have := p.isLt; omega
      have hp_mid : 1 ≤ p.val ∧ p.val ≤ N - 2 := by have := p.isLt; omega
      have h1 := hc1_mid hp_mid
      have h4 := cos_alpha_third_add_cos_four_alpha_third_le N hN3
      have h42 := cos_four_alpha_third_le_cos_two_alpha_third N hN3
      by_cases hqN : q.val = N - 1
      · have h2 := hc2_last hqN
        have hm_ge2 : 2 ≤ ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) := by
          have hrem : ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) = (p.val : ℤ) + 1 := by
            rw [hqN]
            have hp_lt : (p.val : ℤ) < (N : ℤ) := by exact_mod_cast p.isLt
            rw [show ((p.val : ℤ) - ((N - 1 : ℕ) : ℤ)) = (p.val : ℤ) + 1 + (-1) * (N : ℤ) by
                omega,
              Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        have h3 := hc3_2 hm_ge2
        linarith
      · by_cases hq0 : q.val = 0
        · have h2 := hc2_0 hq0
          have hm_ge1 : ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) = 1 ∨
              2 ≤ ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) := by
            have hrem : ((p.val : ℤ) - (q.val : ℤ)) % (N : ℤ) = (p.val : ℤ) := by
              rw [hq0, Nat.cast_zero, sub_zero,
                Int.emod_eq_of_lt (by omega) (by exact_mod_cast p.isLt)]
            omega
          rcases hm_ge1 with hm1 | hm2
          · have h3 := hc3_1 hm1
            linarith
          · have h3 := hc3_2 hm2
            linarith
        · have hq_mid : 1 ≤ q.val ∧ q.val ≤ N - 2 := by have := q.isLt; omega
          have h2 := hc2_mid hq_mid
          linarith

/-- The mode $(1, 0)$ attains the exact excited shell frequency
$\nu_\star^\triangle + \Delta_N^\triangle$ at $(u, v) = (1/3, 2/3)$ for every $N \ge 2$. -/
theorem triangularDeviceFreq_third_twoThirds_second_shell (N : ℕ) (hN : 2 ≤ N) (ν_ref j : ℝ) :
    triangularDeviceFreq N ν_ref j (1 / 3) (2 / 3) ⟨1, by omega⟩ ⟨0, by omega⟩ =
      triangularBaseFreq N ν_ref j + triangularShellGap N j := by
  rw [triangularDeviceFreq_def, triangularBaseFreq_def, triangularShellGap_def]
  dsimp only
  rw [Nat.cast_one, Nat.cast_zero]
  have h1 : 2 * Real.pi * ((1 : ℝ) + 1 / 3) / (N : ℝ) = 4 * (2 * Real.pi / (N : ℝ)) / 3 := by ring
  have h2 : 2 * Real.pi * ((0 : ℝ) + 2 / 3) / (N : ℝ) = 2 * (2 * Real.pi / (N : ℝ)) / 3 := by ring
  have h3 : 4 * (2 * Real.pi / (N : ℝ)) / 3 - 2 * (2 * Real.pi / (N : ℝ)) / 3 =
      2 * (2 * Real.pi / (N : ℝ)) / 3 := by ring
  rw [h1, h2, h3]
  ring

/-- At $(u, v) = (1/3, 2/3)$ for every $N \ge 2$ and $j > 0$, $\nu_\star^\triangle$ is a global
lower bound for all $N^2$ modes of the finite triangular spectrum. -/
theorem triangularDeviceFreq_third_twoThirds_ground_le (N : ℕ) (hN : 2 ≤ N) (ν_ref j : ℝ)
    (hj : 0 < j) (p q : Fin N) :
    triangularBaseFreq N ν_ref j ≤ triangularDeviceFreq N ν_ref j (1 / 3) (2 / 3) p q := by
  by_cases hground : (p.val = 0 ∧ q.val = 0) ∨ (p.val = 0 ∧ q.val = N - 1) ∨
      (p.val = N - 1 ∧ q.val = N - 1)
  · obtain ⟨h00, h0last, hlast⟩ := triangular_threefold_degeneracy N hN ν_ref j
    rw [triangularDeviceFreq_def] at h00 h0last hlast ⊢
    dsimp only at h00 h0last hlast ⊢
    rcases hground with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hp, hq]
    · exact le_of_eq h00.symm
    · exact le_of_eq h0last.symm
    · exact le_of_eq hlast.symm
  · have hexc := triangularDeviceFreq_third_twoThirds_excited_ge N hN ν_ref j hj p q hground
    have hgap := triangularShellGap_pos N hN hj
    linarith

/-- Exact lowest triangular frequency at $(u, v) = (1/3, 2/3)$ for every $N \ge 2$ and $j > 0$,
proving that the three degenerate modes $(0, 0)$, $(0, N - 1)$, and $(N - 1, N - 1)$ are
minimal. -/
theorem triangularLowestFreq_third_twoThirds (N : ℕ) [NeZero N] (hN : 2 ≤ N) (ν_ref j : ℝ)
    (hj : 0 < j) :
    triangularLowestFreq N ν_ref j (1 / 3) (2 / 3) = triangularBaseFreq N ν_ref j := by
  obtain ⟨h00, _, _⟩ := triangular_threefold_degeneracy N hN ν_ref j
  apply le_antisymm
  · calc triangularLowestFreq N ν_ref j (1 / 3) (2 / 3)
        ≤ triangularDeviceFreq N ν_ref j (1 / 3) (2 / 3) ⟨0, by omega⟩ ⟨0, by omega⟩ :=
          Finset.inf'_le _ (Finset.mem_univ ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin N × Fin N))
      _ = triangularBaseFreq N ν_ref j := h00
  · refine Finset.le_inf' _ _ fun ⟨p, q⟩ _ ↦
      triangularDeviceFreq_third_twoThirds_ground_le N hN ν_ref j hj p q

/-- **Section 7.2 & Appendix B**: along the $u$-scan $(1/3 + \varepsilon_u, 2/3)$, the average
of the three triangular ground branches $(0, 0)$, $(0, N - 1)$, and $(N - 1, N - 1)$ equals
`triangularCentroid`. -/
theorem triangularCentroid_eq_avg_branches (N : ℕ) (hN : 2 ≤ N) (ν_ref j ε_u : ℝ) :
    let m0 : Fin N := ⟨0, by omega⟩
    let mLast : Fin N := ⟨N - 1, by omega⟩
    (triangularDeviceFreq N ν_ref j (1 / 3 + ε_u) (2 / 3) m0 m0 +
      triangularDeviceFreq N ν_ref j (1 / 3 + ε_u) (2 / 3) m0 mLast +
      triangularDeviceFreq N ν_ref j (1 / 3 + ε_u) (2 / 3) mLast mLast) / 3 =
      triangularCentroid N ν_ref j ε_u := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmLast : ((⟨N - 1, by omega⟩ : Fin N).val : ℝ) = (N : ℝ) - 1 := by
    have h1 : ((⟨N - 1, by omega⟩ : Fin N).val : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (by omega : N - 1 + 1 = N)
    linarith
  set α : ℝ := 2 * Real.pi / (N : ℝ)
  dsimp only
  rw [triangularDeviceFreq_def, triangularDeviceFreq_def, triangularDeviceFreq_def,
    triangularCentroid_def]
  dsimp only
  rw [Nat.cast_zero, hmLast]
  have ha0 : 2 * Real.pi * ((0 : ℝ) + (1 / 3 + ε_u)) / (N : ℝ) = α / 3 + α * ε_u := by
    dsimp [α]; ring
  have hb0 : 2 * Real.pi * ((0 : ℝ) + 2 / 3) / (N : ℝ) = 2 * α / 3 := by
    dsimp [α]; ring
  have hc00 : (α / 3 + α * ε_u) - 2 * α / 3 = α * ε_u - α / 3 := by ring
  have hblast : 2 * Real.pi * ((N : ℝ) - 1 + 2 / 3) / (N : ℝ) = 2 * Real.pi - α / 3 := by
    dsimp [α]; field_simp [hNne]; ring
  have hc0last : (α / 3 + α * ε_u) - (2 * Real.pi - α / 3) =
      (2 * α / 3 + α * ε_u) - 2 * Real.pi := by ring
  have halast : 2 * Real.pi * ((N : ℝ) - 1 + (1 / 3 + ε_u)) / (N : ℝ) =
      (α * ε_u - 2 * α / 3) + 2 * Real.pi := by
    dsimp [α]; field_simp [hNne]; ring
  have hclast : ((α * ε_u - 2 * α / 3) + 2 * Real.pi) - (2 * Real.pi - α / 3) =
      α * ε_u - α / 3 := by ring
  rw [ha0, hb0, hc00, hblast, hc0last, halast, hclast,
    Real.cos_two_pi_sub, Real.cos_sub_two_pi, Real.cos_add_two_pi]
  have hpair1 : Real.cos (α / 3 + α * ε_u) + Real.cos (α * ε_u - α / 3) =
      2 * Real.cos (α / 3) * Real.cos (α * ε_u) := by
    rw [show α / 3 + α * ε_u = α * ε_u + α / 3 by ring, Real.cos_add, Real.cos_sub]; ring
  have hpair2 : Real.cos (2 * α / 3 + α * ε_u) + Real.cos (α * ε_u - 2 * α / 3) =
      2 * Real.cos (2 * α / 3) * Real.cos (α * ε_u) := by
    rw [show 2 * α / 3 + α * ε_u = α * ε_u + 2 * α / 3 by ring, Real.cos_add, Real.cos_sub]; ring
  have h_id :
      (Real.cos (α / 3 + α * ε_u) + Real.cos (2 * α / 3) + Real.cos (α * ε_u - α / 3)) +
        (Real.cos (α / 3 + α * ε_u) + Real.cos (α / 3) + Real.cos (2 * α / 3 + α * ε_u)) +
        (Real.cos (α * ε_u - 2 * α / 3) + Real.cos (α / 3) + Real.cos (α * ε_u - α / 3)) =
        (2 * Real.cos (α / 3) + Real.cos (2 * α / 3)) * (1 + 2 * Real.cos (α * ε_u)) := by
    linear_combination 2 * hpair1 + hpair2
  linear_combination -2 * j / 3 * h_id

end Papers.arxiv_2608_16501
