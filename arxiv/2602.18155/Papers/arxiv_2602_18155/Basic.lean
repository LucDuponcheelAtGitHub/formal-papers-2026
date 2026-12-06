module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masashi Aiki, Mitsuo Higaki, "Stability of
   the Shape for Circular Vortex Filaments under Non-Symmetric Perturbations", arXiv:2602.18155
   (v3), https://arxiv.org/abs/2602.18155. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicCurveImpulse
public import PaperLib.Analysis.VortexFilament.PeriodicFlow

/-!
# Orbital Distance, Conservation Laws, and High-Mode Estimates for Circular Vortex Filaments

Foundational definitions, conservation laws, Fourier mode decompositions, and high-frequency
energy estimates for perturbations of translating circular vortex filaments governed by the
periodic Localized Induction Equation on $\mathbb{T}_{2\pi R}$, proved under standard Lean
axioms.

## Main declarations

- **Symmetry manifold and orbital distance**:
  `Papers.arxiv_2602_18155.circularOrbitManifold`,
  `Papers.arxiv_2602_18155.orbitalDist`,
  `Papers.arxiv_2602_18155.orbitalDist_eq_ciInf`,
  `Papers.arxiv_2602_18155.exists_orbitalDist_eq`,
  `Papers.arxiv_2602_18155.exists_mem_orbitalDist_eq`.
- **Zero-mode bridge and perturbation decomposition**:
  `Papers.arxiv_2602_18155.zeroModeVec`,
  `Papers.arxiv_2602_18155.zeroModeVecCLM`,
  `Papers.arxiv_2602_18155.perturbation`,
  `Papers.arxiv_2602_18155.zeroModePerturb`,
  `Papers.arxiv_2602_18155.pm1ModePerturb`,
  `Papers.arxiv_2602_18155.highModePerturb`,
  `Papers.arxiv_2602_18155.perturbation_eq_add_modes`,
  `Papers.arxiv_2602_18155.highModePerturb_eq_projHigh`,
  `Papers.arxiv_2602_18155.pm1ModePerturb_add_circularProfile`,
  `Papers.arxiv_2602_18155.zeroModePerturb_sub_zero`,
  `Papers.arxiv_2602_18155.hasDerivAt_perturbation_h2`.
- **Conservation laws along binormal flow solutions**:
  `Papers.arxiv_2602_18155.solution_arclength_preserved`,
  `Papers.arxiv_2602_18155.solution_fluidImpulse_conserved`,
  `Papers.arxiv_2602_18155.solution_relativeEnergy_conserved`,
  `Papers.arxiv_2602_18155.conservation_laws`.
- **Orbital distance Fourier mode decomposition**:
  `Papers.arxiv_2602_18155.pm1OrbitalDistH2`,
  `Papers.arxiv_2602_18155.exists_pm1OrbitalDistH2_eq`,
  `Papers.arxiv_2602_18155.orbitalDist_sq_eq_pm1OrbitalDistH2_sq_add_highMode`,
  `Papers.arxiv_2602_18155.orbitalDist_le_pm1OrbitalDistH2_add_highMode`.
- **High-frequency $|n| \ge 2$ relative energy equivalence and global stability**:
  `Papers.arxiv_2602_18155.energyInner`,
  `Papers.arxiv_2602_18155.energyNorm`,
  `Papers.arxiv_2602_18155.hasSum_energyNorm_sq`,
  `Papers.arxiv_2602_18155.energyNorm_le_hmNorm`,
  `Papers.arxiv_2602_18155.hmNorm_le_mul_energyNorm_of_projLe1_eq_zero`,
  `Papers.arxiv_2602_18155.energyNorm_equiv_hmNorm_of_projLe1_eq_zero`,
  `Papers.arxiv_2602_18155.highModePerturb_hmNorm_equiv`,
  `Papers.arxiv_2602_18155.highModePerturb_hmNorm_sq_le_relativeEnergy`,
  `Papers.arxiv_2602_18155.highModePerturb_hmNorm_le`.

## Source correspondence

- Source manuscript: `v3_arXiv_Manuscript.tex` (`arXiv:2602.18155v3`):
  - Section 1: symmetry manifold $\Sigma$ and $H^2(\mathbb{T}_{2\pi R})$ orbital distance.
  - Section 2: nonlinear perturbation equation, conservation laws (Lemma 2.1), Fourier mode
    projections $\mathbf{g}, \boldsymbol{\psi}, \tilde{\boldsymbol{\varphi}}$, and orbital
    distance mode splitting.
  - Subsection 2.1: relative energy bilinear form $\langle \mathbf{u}, \mathbf{v} \rangle_E$ and
    seminorm $\|\mathbf{u}\|_E = \sqrt{\langle \mathbf{u}, \mathbf{u} \rangle_E}$, high-mode
    equivalence $\|\mathbf{u}\|_E \approx \|\mathbf{u}\|_2$ (Lemma 2.2), and solution high-mode
    squared equivalence $\|\tilde{\boldsymbol{\varphi}}(t)\|_2^2 \approx
    \|\tilde{\boldsymbol{\varphi}}(0)\|_2^2 \approx E[\boldsymbol{\varphi}_0]$ (Corollary 2.3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_18155

open Complex Matrix Real TauCeti TauCeti.CircleSobolev VortexFilament

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Symmetry Manifold $\Sigma$ and $H^2$ Orbital Distance -/

section OrbitalDistance

private lemma pos_radius_of_fact (R : ℝ) [hL : Fact (0 < 2 * π * R)] : 0 < R :=
  pos_of_mul_pos_right hL.out (by positivity)

private lemma rotZ_add_int_mul_two_pi (α : ℝ) (k : ℤ) : rotZ (α + k * (2 * π)) = rotZ α := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ_apply, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma exists_mem_Icc_two_pi_rotZ_eq (α : ℝ) :
    ∃ α₀ ∈ Set.Icc (0 : ℝ) (2 * π), rotZ α = rotZ α₀ := by
  let k : ℤ := ⌊α / (2 * π)⌋
  let α₀ : ℝ := α - k * (2 * π)
  have h2pi : 0 < 2 * π := by positivity
  have hle : (k : ℝ) * (2 * π) ≤ α := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hlt : α < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  refine ⟨α₀, ⟨by linarith, by linarith⟩, ?_⟩
  have hα : α = α₀ + k * (2 * π) := by dsimp [α₀]; ring
  rw [hα, rotZ_add_int_mul_two_pi]

private lemma continuous_matMulSobolevC3_rotZ {s : ℝ} (u : CircleSobolev s E₃) :
    Continuous fun α : ℝ ↦ matMulSobolevC3 (rotZ α) u := by
  let Mcos : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0
  let Msin : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  let Mz : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
    | 2, 2 => 1 | _, _ => 0
  have hdecomp : (fun α : ℝ ↦ matMulSobolevC3 (rotZ α) u) = fun α : ℝ ↦
      (Real.cos α : ℂ) • matMulSobolevC3 Mcos u +
        (Real.sin α : ℂ) • matMulSobolevC3 Msin u + matMulSobolevC3 Mz u := by
    funext α
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    ext i
    fin_cases i
    · simp [rotZ_apply, matMulC3_apply, Fin.sum_univ_three, Mcos, Msin, Mz]
    · simp [rotZ_apply, matMulC3_apply, Fin.sum_univ_three, Mcos, Msin, Mz]; ring
    · simp [rotZ_apply, matMulC3_apply, Fin.sum_univ_three, Mcos, Msin, Mz]
  rw [hdecomp]
  fun_prop

private lemma hmNorm_projZero_sq_aux (L : ℝ) [hL : Fact (0 < L)] (m : ℕ)
    (u : CircleSobolev (m : ℝ) E₃) :
    hmNorm L m (projZero u) ^ 2 = L * ‖u.coeff 0‖ ^ 2 := by
  have hsum := hasSum_hmNorm_sq L m (projZero u)
  have hfin : ∀ n : ℤ, n ∉ ({0} : Finset ℤ) →
      L * (∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / L) ^ (2 * j.1)) *
        ‖(projZero u).coeff n‖ ^ 2 = 0 := by
    intro n hn
    rw [Finset.mem_singleton] at hn
    simp [hn]
  rw [← hsum.tsum_eq, tsum_eq_sum hfin, Finset.sum_singleton]
  have hsum_j : (∑ j : Fin (m + 1), (0 : ℝ) ^ (2 * j.1)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro j _ hj0
      have hj_ne : 2 * j.1 ≠ 0 := by
        have : j.1 ≠ 0 := Fin.val_ne_of_ne hj0
        omega
      simp [zero_pow hj_ne]
    · intro h0
      exact (h0 (Finset.mem_univ _)).elim
  simp [hsum_j]

private lemma norm_sub_ofRealE3_sq (z : E₃) (τ : R₃) :
    ‖z - ofRealE3 τ‖ ^ 2 = ‖reE3 z - τ‖ ^ 2 + ‖imE3 z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, ofRealE3_apply, reE3_apply, imE3_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

private lemma projZero_circularProfile_eq_zero (R s : ℝ) :
    projZero (circularProfile R s) = 0 := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]

private lemma projPm1_circularProfile_eq (R s : ℝ) :
    projPm1 (circularProfile R s) = circularProfile R s := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  classical
  simp only [coeff_projPm1, Set.indicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
    coeff_circularProfile]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · simp
    · simp [hn1, hnm1]

private lemma projHigh_two_circularProfile_eq_zero (R s : ℝ) :
    projHigh 2 (circularProfile R s) = 0 := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  classical
  simp only [coeff_projHigh, Set.indicator_apply, Set.mem_ofPred_eq, coeff_circularProfile,
    coeff_zero, Pi.zero_apply]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · simp
    · simp [hn1, hnm1]

private lemma projZero_single_zero (s : ℝ) (v : E₃) :
    projZero (CircleSobolev.single (s := s) 0 v) = CircleSobolev.single 0 v := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]

private lemma projPm1_single_zero (s : ℝ) (v : E₃) :
    projPm1 (CircleSobolev.single (s := s) 0 v) = 0 := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  classical
  simp only [coeff_projPm1, Set.indicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
    coeff_single, Pi.single_apply, coeff_zero, Pi.zero_apply]
  rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]

private lemma projHigh_two_single_zero (s : ℝ) (v : E₃) :
    projHigh 2 (CircleSobolev.single (s := s) 0 v) = 0 := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  classical
  simp only [coeff_projHigh, Set.indicator_apply, Set.mem_ofPred_eq, coeff_single,
    Pi.single_apply, coeff_zero, Pi.zero_apply]
  rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]

/-- Symmetry manifold $\Sigma \subset H^2(\mathbb{T}_{2\pi R}, \mathbb{C}^3)$ generated by
axial rotations $Q^\alpha_z$ and spatial translations $\tau \in \mathbb{R}^3$ of the circular
vortex filament profile $\mathbf{x}^R_0$. -/
def circularOrbitManifold (R : ℝ) : Set (CircleSobolev 2 E₃) :=
  {y | ∃ (α : ℝ) (τ : R₃),
    y = matMulSobolevC3 (rotZ α) (circularProfile R 2) + CircleSobolev.single 0 (ofRealE3 τ)}

theorem circularOrbitManifold_def (R : ℝ) :
    circularOrbitManifold R =
      {y | ∃ (α : ℝ) (τ : R₃),
        y = matMulSobolevC3 (rotZ α) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 τ)} := by
  rfl

@[simp] theorem mem_circularOrbitManifold_iff {R : ℝ} {y : CircleSobolev 2 E₃} :
    y ∈ circularOrbitManifold R ↔
      ∃ (α : ℝ) (τ : R₃),
        y = matMulSobolevC3 (rotZ α) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 τ) := by
  rfl

/-- Every rotated and translated circular profile belongs to `circularOrbitManifold R`. -/
theorem matMulSobolevC3_rotZ_add_single_mem_circularOrbitManifold (R α : ℝ) (τ : R₃) :
    matMulSobolevC3 (rotZ α) (circularProfile R 2) + CircleSobolev.single 0 (ofRealE3 τ) ∈
      circularOrbitManifold R :=
  ⟨α, τ, rfl⟩

/-- The unrotated, untranslated circular profile $\mathbf{x}^R_0$ lies in
`circularOrbitManifold R`. -/
theorem circularProfile_mem_circularOrbitManifold (R : ℝ) :
    circularProfile R 2 ∈ circularOrbitManifold R := by
  refine ⟨0, 0, ?_⟩
  simp

/-- The symmetry manifold `circularOrbitManifold R` is nonempty for every radius parameter $R$. -/
theorem circularOrbitManifold_nonempty (R : ℝ) : (circularOrbitManifold R).Nonempty :=
  ⟨circularProfile R 2, circularProfile_mem_circularOrbitManifold R⟩

/-- Every curve in `circularOrbitManifold R` is real-valued periodic. -/
theorem isRealPeriodic_of_mem_circularOrbitManifold {R : ℝ} {y : CircleSobolev 2 E₃}
    (hy : y ∈ circularOrbitManifold R) : IsRealPeriodic y := by
  obtain ⟨α, τ, rfl⟩ := mem_circularOrbitManifold_iff.mp hy
  exact ((isRealPeriodic_circularProfile R 2).matMulSobolevC3 (rotZ α)).add
    (isRealPeriodic_single_zero_ofRealE3 τ)

/-- Orbital $H^2(\mathbb{T}_{2\pi R})$ distance from $u \in H^2(\mathbb{T}_{2\pi R}, \mathbb{C}^3)$
to the circular symmetry manifold $\Sigma$. -/
noncomputable def orbitalDist (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) : ℝ :=
  sInf ((fun y ↦ hmNorm (2 * π * R) 2 (u - y)) '' circularOrbitManifold R)

theorem orbitalDist_def (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    orbitalDist R u =
      sInf ((fun y ↦ hmNorm (2 * π * R) 2 (u - y)) '' circularOrbitManifold R) := by
  rfl

/-- The set of $H^2(\mathbb{T}_{2\pi R})$ distances from $u$ to `circularOrbitManifold R` is
bounded below by $0$. -/
theorem bddBelow_orbitalDist_image (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    BddBelow ((fun y ↦ hmNorm (2 * π * R) 2 (u - y)) '' circularOrbitManifold R) :=
  ⟨0, by rintro _ ⟨y, -, rfl⟩; exact hmNorm_nonneg _ _ _⟩

/-- The orbital distance `orbitalDist R u` is nonnegative. -/
theorem orbitalDist_nonneg (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    0 ≤ orbitalDist R u :=
  le_csInf ((circularOrbitManifold_nonempty R).image _)
    (by rintro _ ⟨y, -, rfl⟩; exact hmNorm_nonneg _ _ _)

/-- Upper bound on `orbitalDist R u` by the $H^2$ distance to any element of
`circularOrbitManifold R`. -/
theorem orbitalDist_le_of_mem (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃)
    {y : CircleSobolev 2 E₃} (hy : y ∈ circularOrbitManifold R) :
    orbitalDist R u ≤ hmNorm (2 * π * R) 2 (u - y) :=
  csInf_le (bddBelow_orbitalDist_image R u) ⟨y, hy, rfl⟩

/-- Upper bound on `orbitalDist R u` for any rotation angle $\alpha \in \mathbb{R}$ and
translation vector $\tau \in \mathbb{R}^3$. -/
theorem orbitalDist_le (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃)
    (α : ℝ) (τ : R₃) :
    orbitalDist R u ≤
      hmNorm (2 * π * R) 2
        (u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 τ))) :=
  orbitalDist_le_of_mem R u ⟨α, τ, rfl⟩

/-- Representation of `orbitalDist R u` as an iterated infimum over $\alpha \in \mathbb{R}$ and
$\tau \in \mathbb{R}^3$. -/
theorem orbitalDist_eq_ciInf (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    orbitalDist R u =
      ⨅ (α : ℝ) (τ : R₃),
        hmNorm (2 * π * R) 2
          (u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
            CircleSobolev.single 0 (ofRealE3 τ))) := by
  let F : ℝ → R₃ → ℝ := fun α τ ↦
    hmNorm (2 * π * R) 2
      (u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
        CircleSobolev.single 0 (ofRealE3 τ)))
  refine le_antisymm (le_ciInf fun α ↦ le_ciInf fun τ ↦ orbitalDist_le R u α τ) ?_
  refine le_csInf ((circularOrbitManifold_nonempty R).image _) ?_
  rintro _ ⟨_, ⟨α, τ, rfl⟩, rfl⟩
  have hbdd_τ : BddBelow (Set.range (F α)) :=
    ⟨0, by rintro _ ⟨τ', rfl⟩; exact hmNorm_nonneg _ _ _⟩
  have hbdd_α : BddBelow (Set.range fun α' : ℝ ↦ ⨅ τ' : R₃, F α' τ') :=
    ⟨0, by rintro _ ⟨α', rfl⟩; exact le_ciInf fun τ' ↦ hmNorm_nonneg _ _ _⟩
  exact (ciInf_le hbdd_α α).trans (ciInf_le hbdd_τ τ)

/-- Any element of `circularOrbitManifold R` has zero orbital distance to the manifold. -/
theorem orbitalDist_eq_zero_of_mem (R : ℝ) [Fact (0 < 2 * π * R)] {u : CircleSobolev 2 E₃}
    (hu : u ∈ circularOrbitManifold R) : orbitalDist R u = 0 :=
  le_antisymm (by simpa using orbitalDist_le_of_mem R u hu) (orbitalDist_nonneg R u)

private lemma hmNorm_sub_orbit_sq_decomp (R : ℝ) [Fact (0 < 2 * π * R)]
    (u : CircleSobolev 2 E₃) (α : ℝ) (τ : R₃) :
    hmNorm (2 * π * R) 2
        (u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 τ))) ^ 2 =
      (2 * π * R) * (‖reE3 (u.coeff 0) - τ‖ ^ 2 + ‖imE3 (u.coeff 0)‖ ^ 2) +
        hmNorm (2 * π * R) 2
          (projPm1 u - matMulSobolevC3 (rotZ α) (circularProfile R 2)) ^ 2 +
        hmNorm (2 * π * R) 2 (projHigh 2 u) ^ 2 := by
  let d := u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
    CircleSobolev.single 0 (ofRealE3 τ))
  rw [hmNorm_sq_eq_projZero_add_projPm1_add_projHigh_two (2 * π * R) 2 d]
  have hd0 : hmNorm (2 * π * R) 2 (projZero d) ^ 2 =
      (2 * π * R) * (‖reE3 (u.coeff 0) - τ‖ ^ 2 + ‖imE3 (u.coeff 0)‖ ^ 2) := by
    rw [hmNorm_projZero_sq_aux]
    have hc0 : d.coeff 0 = u.coeff 0 - ofRealE3 τ := by simp [d]
    rw [hc0, norm_sub_ofRealE3_sq]
  have hd1 : projPm1 d = projPm1 u - matMulSobolevC3 (rotZ α) (circularProfile R 2) := by
    have hrot : projPm1 (matMulSobolevC3 (rotZ α) (circularProfile R 2)) =
        matMulSobolevC3 (rotZ α) (circularProfile R 2) := by
      rw [projPm1, ← matMulSobolevC3_projSet, ← projPm1, projPm1_circularProfile_eq]
    dsimp [d]
    rw [map_sub, map_add, hrot, projPm1_single_zero, add_zero]
  have hd2 : projHigh 2 d = projHigh 2 u := by
    have hrot : projHigh 2 (matMulSobolevC3 (rotZ α) (circularProfile R 2)) = 0 := by
      rw [projHigh, ← matMulSobolevC3_projSet, ← projHigh, projHigh_two_circularProfile_eq_zero,
        map_zero]
    dsimp [d]
    rw [map_sub, map_add, hrot, projHigh_two_single_zero, add_zero, sub_zero]
  rw [hd0, hd1, hd2]

/-- Attainment of the infimum in `orbitalDist R u` at a concrete rotation angle $\alpha \in
\mathbb{R}$ and spatial translation $\tau \in \mathbb{R}^3$. -/
theorem exists_orbitalDist_eq (R : ℝ) [hL : Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    ∃ (α : ℝ) (τ : R₃),
      hmNorm (2 * π * R) 2
        (u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 τ))) = orbitalDist R u := by
  let τ₀ : R₃ := reE3 (u.coeff 0)
  let g : ℝ → ℝ := fun α ↦ hmNorm (2 * π * R) 2
    (u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
      CircleSobolev.single 0 (ofRealE3 τ₀)))
  have hg_cont : Continuous g := by
    have hinner : Continuous fun α : ℝ ↦
        u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 τ₀)) :=
      continuous_const.sub
        ((continuous_matMulSobolevC3_rotZ (circularProfile R 2)).add continuous_const)
    dsimp only [g]
    simp_rw [hmNorm_def]
    exact continuous_norm.comp ((sobolevJet (2 * π * R) 2).continuous.comp hinner)
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * π)).Nonempty :=
    Set.nonempty_Icc.mpr (by positivity)
  obtain ⟨α₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont.continuousOn
  refine ⟨α₀, τ₀, le_antisymm ?_ (orbitalDist_le R u α₀ τ₀)⟩
  refine le_csInf ((circularOrbitManifold_nonempty R).image _) ?_
  rintro _ ⟨_, ⟨α, τ, rfl⟩, rfl⟩
  obtain ⟨α₁, hα₁, hrot⟩ := exists_mem_Icc_two_pi_rotZ_eq α
  have hg_le : g α₀ ≤ g α := by
    have heq : g α = g α₁ := by dsimp [g]; rw [hrot]
    calc g α₀ ≤ g α₁ := hmin hα₁
      _ = g α := heq.symm
  have hτ_sq : g α ^ 2 ≤ hmNorm (2 * π * R) 2
      (u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
        CircleSobolev.single 0 (ofRealE3 τ))) ^ 2 := by
    rw [hmNorm_sub_orbit_sq_decomp R u α τ₀, hmNorm_sub_orbit_sq_decomp R u α τ]
    have h0 : ‖reE3 (u.coeff 0) - τ₀‖ ^ 2 = 0 := by simp [τ₀]
    nlinarith [hL.out, sq_nonneg ‖reE3 (u.coeff 0) - τ‖]
  have hτ_le : g α ≤ hmNorm (2 * π * R) 2
      (u - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
        CircleSobolev.single 0 (ofRealE3 τ))) :=
    (pow_le_pow_iff_left₀ (hmNorm_nonneg _ _ _) (hmNorm_nonneg _ _ _) two_ne_zero).mp hτ_sq
  exact hg_le.trans hτ_le

/-- Attainment of the orbital distance by an element of `circularOrbitManifold R`. -/
theorem exists_mem_orbitalDist_eq (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    ∃ y ∈ circularOrbitManifold R, hmNorm (2 * π * R) 2 (u - y) = orbitalDist R u := by
  obtain ⟨α, τ, hατ⟩ := exists_orbitalDist_eq R u
  exact ⟨_, ⟨α, τ, rfl⟩, hατ⟩

end OrbitalDistance

/-! ### 2. Zero-Mode Vector Bridge and Perturbation Decomposition -/

section PerturbationDecomposition

/-- Real zero-mode (spatial mean) vector $\mathrm{Re}(\hat{u}_0) \in \mathbb{R}^3$ of a
periodic Sobolev curve $u \in H^s(\mathbb{T}_L, \mathbb{C}^3)$. -/
noncomputable def zeroModeVec {s : ℝ} (u : CircleSobolev s E₃) : R₃ :=
  reE3 (u.coeff 0)

theorem zeroModeVec_def {s : ℝ} (u : CircleSobolev s E₃) :
    zeroModeVec u = reE3 (u.coeff 0) := by
  rfl

@[simp] theorem zeroModeVec_apply {s : ℝ} (u : CircleSobolev s E₃) (i : Fin 3) :
    zeroModeVec u i = (u.coeff 0 i).re := by
  rfl

/-- Continuous $\mathbb{R}$-linear evaluation map sending $u \in H^s(\mathbb{T}_L, \mathbb{C}^3)$
to its real zero-mode vector `zeroModeVec u`. -/
noncomputable def zeroModeVecCLM (s : ℝ) : CircleSobolev s E₃ →L[ℝ] R₃ :=
  reE3.comp ((CircleSobolev.coeffCLM 0).restrictScalars ℝ)

theorem zeroModeVecCLM_def (s : ℝ) :
    zeroModeVecCLM s = reE3.comp ((CircleSobolev.coeffCLM 0).restrictScalars ℝ) := by
  rfl

@[simp] theorem zeroModeVecCLM_apply (s : ℝ) (u : CircleSobolev s E₃) :
    zeroModeVecCLM s u = zeroModeVec u := by
  simp [zeroModeVecCLM_def, zeroModeVec_def]

@[simp] theorem zeroModeVec_zero {s : ℝ} : zeroModeVec (0 : CircleSobolev s E₃) = 0 := by
  ext i; simp

@[simp] theorem zeroModeVec_add {s : ℝ} (u v : CircleSobolev s E₃) :
    zeroModeVec (u + v) = zeroModeVec u + zeroModeVec v := by
  ext i; simp

@[simp] theorem zeroModeVec_sub {s : ℝ} (u v : CircleSobolev s E₃) :
    zeroModeVec (u - v) = zeroModeVec u - zeroModeVec v := by
  ext i; simp

@[simp] theorem zeroModeVec_neg {s : ℝ} (u : CircleSobolev s E₃) :
    zeroModeVec (-u) = -zeroModeVec u := by
  ext i; simp

@[simp] theorem zeroModeVec_smul_real {s : ℝ} (r : ℝ) (u : CircleSobolev s E₃) :
    zeroModeVec (r • u) = r • zeroModeVec u := by
  ext i; simp [Complex.real_smul]

@[simp] theorem zeroModeVec_inclusion {s t : ℝ} (h : t ≤ s) (u : CircleSobolev s E₃) :
    zeroModeVec (CircleSobolev.inclusion h u) = zeroModeVec u := by
  ext i; simp

@[simp] theorem zeroModeVec_projZero {s : ℝ} (u : CircleSobolev s E₃) :
    zeroModeVec (projZero u) = zeroModeVec u := by
  ext i; simp

@[simp] theorem zeroModeVec_single_zero_ofRealE3 {s : ℝ} (v : R₃) :
    zeroModeVec (CircleSobolev.single (s := s) 0 (ofRealE3 v)) = v := by
  ext i; simp

/-- For a real-valued periodic Sobolev curve $u$, the complex zero-mode coefficient $\hat{u}_0$
equals `ofRealE3 (zeroModeVec u)`. -/
theorem ofRealE3_zeroModeVec_eq_coeff_zero_of_isRealPeriodic {s : ℝ} {u : CircleSobolev s E₃}
    (hu : IsRealPeriodic u) : ofRealE3 (zeroModeVec u) = u.coeff 0 := by
  rw [zeroModeVec_def]
  exact (eq_ofRealE3_iff_conjVec3_eq.mpr
    (by simpa using (isRealPeriodic_iff_conjVec3.mp hu 0).symm)).symm

/-- For a real-valued periodic Sobolev curve $u$, `projZero u` is the constant single-mode curve
generated by `ofRealE3 (zeroModeVec u)`. -/
theorem projZero_eq_single_zero_of_isRealPeriodic {s : ℝ} {u : CircleSobolev s E₃}
    (hu : IsRealPeriodic u) :
    projZero u = CircleSobolev.single 0 (ofRealE3 (zeroModeVec u)) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [ofRealE3_zeroModeVec_eq_coeff_zero_of_isRealPeriodic hu]
  · simp [hn0]

/-- Pointwise evaluation of `projZero u` for a real-valued periodic curve $u \in H^s$ ($s > 1/2$)
is identically `ofRealE3 (zeroModeVec u)`. -/
theorem toContinuousMap_projZero_eq_ofRealE3_zeroModeVec (L : ℝ) [Fact (0 < L)] {s : ℝ}
    (hs : 1 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) (θ : AddCircle L) :
    toContinuousMap L hs (projZero u) θ = ofRealE3 (zeroModeVec u) := by
  rw [projZero_eq_single_zero_of_isRealPeriodic hu, toContinuousMap_single]
  simp

/-- Pointwise Euclidean norm of `projZero u` at any point of $\mathbb{T}_L$ equals
`‖zeroModeVec u‖` for real-valued periodic $u \in H^s$ ($s > 1/2$). -/
theorem norm_toContinuousMap_projZero_eq_norm_zeroModeVec (L : ℝ) [Fact (0 < L)] {s : ℝ}
    (hs : 1 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) (θ : AddCircle L) :
    ‖toContinuousMap L hs (projZero u) θ‖ = ‖zeroModeVec u‖ := by
  rw [toContinuousMap_projZero_eq_ofRealE3_zeroModeVec L hs hu θ, norm_ofRealE3]

/-- The physical $H^m(\mathbb{T}_L)$ norm of `projZero u` equals $\sqrt{L}\,\|\hat{u}_0\|$. -/
theorem hmNorm_projZero_eq (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (u : CircleSobolev (m : ℝ) E₃) :
    hmNorm L m (projZero u) = Real.sqrt L * ‖u.coeff 0‖ := by
  have hsq : hmNorm L m (projZero u) ^ 2 = (Real.sqrt L * ‖u.coeff 0‖) ^ 2 := by
    rw [hmNorm_projZero_sq_aux, mul_pow, Real.sq_sqrt hL.out.le]
  exact (sq_eq_sq₀ (hmNorm_nonneg L m _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- For a real-valued periodic curve $u$, the physical $H^m(\mathbb{T}_L)$ norm of `projZero u`
equals $\sqrt{L}\,\|\mathrm{zeroModeVec}(u)\|$. -/
theorem hmNorm_projZero_eq_of_isRealPeriodic (L : ℝ) [Fact (0 < L)] (m : ℕ)
    {u : CircleSobolev (m : ℝ) E₃} (hu : IsRealPeriodic u) :
    hmNorm L m (projZero u) = Real.sqrt L * ‖zeroModeVec u‖ := by
  rw [hmNorm_projZero_eq, ← ofRealE3_zeroModeVec_eq_coeff_zero_of_isRealPeriodic hu,
    norm_ofRealE3]

/-- Perturbation $\boldsymbol{\varphi}(t) = \mathbf{x}(t) - \mathbf{x}^R(t)$ in
$H^4(\mathbb{T}_{2\pi R}, \mathbb{C}^3)$ around the translating circular vortex filament. -/
noncomputable def perturbation (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    CircleSobolev 4 E₃ :=
  x t - circularEvolution R t

theorem perturbation_def (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    perturbation R x t = x t - circularEvolution R t := by
  rfl

theorem perturbation_zero (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) :
    perturbation R x 0 = x 0 - circularProfile R 4 := by
  rw [perturbation_def, circularEvolution_zero]

@[simp] theorem coeff_perturbation (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) (n : ℤ) :
    (perturbation R x t).coeff n = (x t).coeff n - (circularEvolution R t).coeff n := by
  rfl

/-- Zero-mode component $\mathbf{g}(t) = \mathcal{P}_0 \boldsymbol{\varphi}(t)$ of the filament
perturbation. -/
noncomputable def zeroModePerturb (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    CircleSobolev 4 E₃ :=
  projZero (perturbation R x t)

theorem zeroModePerturb_def (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    zeroModePerturb R x t = projZero (perturbation R x t) := by
  rfl

@[simp] theorem coeff_zeroModePerturb (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) (n : ℤ) :
    (zeroModePerturb R x t).coeff n =
      ({0} : Set ℤ).indicator (perturbation R x t).coeff n := by
  rw [zeroModePerturb_def, coeff_projZero]

/-- First-harmonic component $\boldsymbol{\psi}(t) = \mathcal{P}_{\pm 1}\boldsymbol{\varphi}(t)$
of the filament perturbation. -/
noncomputable def pm1ModePerturb (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    CircleSobolev 4 E₃ :=
  projPm1 (perturbation R x t)

theorem pm1ModePerturb_def (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    pm1ModePerturb R x t = projPm1 (perturbation R x t) := by
  rfl

@[simp] theorem coeff_pm1ModePerturb (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) (n : ℤ) :
    (pm1ModePerturb R x t).coeff n =
      ({-1, 1} : Set ℤ).indicator (perturbation R x t).coeff n := by
  rw [pm1ModePerturb_def, coeff_projPm1]

/-- High-frequency component $\tilde{\boldsymbol{\varphi}}(t) =
\mathcal{P}_{|n|\ge 2}\boldsymbol{\varphi}(t)$ of the filament perturbation. -/
noncomputable def highModePerturb (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    CircleSobolev 4 E₃ :=
  projHigh 2 (perturbation R x t)

theorem highModePerturb_def (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    highModePerturb R x t = projHigh 2 (perturbation R x t) := by
  rfl

@[simp] theorem coeff_highModePerturb (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) (n : ℤ) :
    (highModePerturb R x t).coeff n =
      ({k : ℤ | 2 ≤ k.natAbs} : Set ℤ).indicator (perturbation R x t).coeff n := by
  rw [highModePerturb_def, coeff_projHigh]

/-- Real periodicity of `x t` transfers to `perturbation R x t`. -/
theorem isRealPeriodic_perturbation (R : ℝ) {x : ℝ → CircleSobolev 4 E₃} {t : ℝ}
    (hx : IsRealPeriodic (x t)) : IsRealPeriodic (perturbation R x t) :=
  hx.sub (isRealPeriodic_circularEvolution R t)

/-- Real periodicity of `x t` transfers to `zeroModePerturb R x t`. -/
theorem isRealPeriodic_zeroModePerturb (R : ℝ) {x : ℝ → CircleSobolev 4 E₃} {t : ℝ}
    (hx : IsRealPeriodic (x t)) : IsRealPeriodic (zeroModePerturb R x t) :=
  (isRealPeriodic_perturbation R hx).projZero

/-- Real periodicity of `x t` transfers to `pm1ModePerturb R x t`. -/
theorem isRealPeriodic_pm1ModePerturb (R : ℝ) {x : ℝ → CircleSobolev 4 E₃} {t : ℝ}
    (hx : IsRealPeriodic (x t)) : IsRealPeriodic (pm1ModePerturb R x t) :=
  (isRealPeriodic_perturbation R hx).projPm1

/-- Real periodicity of `x t` transfers to `highModePerturb R x t`. -/
theorem isRealPeriodic_highModePerturb (R : ℝ) {x : ℝ → CircleSobolev 4 E₃} {t : ℝ}
    (hx : IsRealPeriodic (x t)) : IsRealPeriodic (highModePerturb R x t) :=
  (isRealPeriodic_perturbation R hx).projHigh 2

theorem inclusion_zeroModePerturb {s : ℝ} (h : s ≤ 4) (R : ℝ) (x : ℝ → CircleSobolev 4 E₃)
    (t : ℝ) :
    CircleSobolev.inclusion h (zeroModePerturb R x t) =
      projZero (CircleSobolev.inclusion h (perturbation R x t)) := by
  rw [zeroModePerturb_def, projZero, inclusion_projSet]; rfl

theorem inclusion_pm1ModePerturb {s : ℝ} (h : s ≤ 4) (R : ℝ) (x : ℝ → CircleSobolev 4 E₃)
    (t : ℝ) :
    CircleSobolev.inclusion h (pm1ModePerturb R x t) =
      projPm1 (CircleSobolev.inclusion h (perturbation R x t)) := by
  rw [pm1ModePerturb_def, projPm1, inclusion_projSet]; rfl

theorem inclusion_highModePerturb {s : ℝ} (h : s ≤ 4) (R : ℝ) (x : ℝ → CircleSobolev 4 E₃)
    (t : ℝ) :
    CircleSobolev.inclusion h (highModePerturb R x t) =
      projHigh 2 (CircleSobolev.inclusion h (perturbation R x t)) := by
  rw [highModePerturb_def, projHigh, inclusion_projSet]; rfl

/-- Complete Fourier mode decomposition $\boldsymbol{\varphi}(t) = \mathbf{g}(t) +
\boldsymbol{\psi}(t) + \tilde{\boldsymbol{\varphi}}(t)$ of the filament perturbation. -/
theorem perturbation_eq_add_modes (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    perturbation R x t =
      zeroModePerturb R x t + pm1ModePerturb R x t + highModePerturb R x t :=
  (projZero_add_projPm1_add_projHigh_two (perturbation R x t)).symm

private lemma projHigh_two_circularEvolution_eq_zero (R t : ℝ) :
    projHigh 2 (circularEvolution R t) = 0 := by
  rw [circularEvolution_def, map_add, projHigh_two_circularProfile_eq_zero,
    projHigh_two_single_zero, add_zero]

private lemma projPm1_circularEvolution_eq (R t : ℝ) :
    projPm1 (circularEvolution R t) = circularProfile R 4 := by
  rw [circularEvolution_def, map_add, projPm1_circularProfile_eq, projPm1_single_zero, add_zero]

/-- The high-frequency perturbation $\tilde{\boldsymbol{\varphi}}(t)$ coincides with
$\mathcal{P}_{|n|\ge 2}\mathbf{x}(t)$ because $\mathbf{x}^R(t)$ is supported on $|n| \le 1$. -/
theorem highModePerturb_eq_projHigh (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    highModePerturb R x t = projHigh 2 (x t) := by
  rw [highModePerturb_def, perturbation_def, map_sub, projHigh_two_circularEvolution_eq_zero,
    sub_zero]

theorem inclusion_highModePerturb_eq_projHigh {s : ℝ} (h : s ≤ 4) (R : ℝ)
    (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    CircleSobolev.inclusion h (highModePerturb R x t) =
      projHigh 2 (CircleSobolev.inclusion h (x t)) := by
  rw [highModePerturb_eq_projHigh, projHigh, inclusion_projSet]; rfl

/-- Adding the reference circular profile $\mathbf{x}^R_0$ to $\boldsymbol{\psi}(t)$ recovers
the $\pm 1$ projection $\mathcal{P}_{\pm 1}\mathbf{x}(t)$. -/
theorem pm1ModePerturb_add_circularProfile (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    circularProfile R 4 + pm1ModePerturb R x t = projPm1 (x t) := by
  rw [pm1ModePerturb_def, perturbation_def, map_sub, projPm1_circularEvolution_eq, add_sub_cancel]

/-- The increment $\mathbf{g}(t) - \mathbf{g}(0)$ of the zero-mode perturbation equals
$\mathcal{P}_0(\mathbf{x}(t) - \mathbf{x}^R(t) - \mathbf{x}(0))$. -/
theorem zeroModePerturb_sub_zero (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    zeroModePerturb R x t - zeroModePerturb R x 0 =
      projZero (x t - circularEvolution R t - x 0) := by
  rw [zeroModePerturb_def, zeroModePerturb_def, perturbation_zero, perturbation_def]
  simp only [map_sub, projZero_circularProfile_eq_zero, sub_zero]

/-- Real zero-mode vector increment identity $\mathrm{zeroModeVec}(\boldsymbol{\varphi}(t)) -
\mathrm{zeroModeVec}(\boldsymbol{\varphi}(0)) =
\mathrm{zeroModeVec}(\mathbf{x}(t) - \mathbf{x}^R(t) - \mathbf{x}(0))$. -/
theorem zeroModeVec_perturbation_sub_zero (R : ℝ) (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    zeroModeVec (perturbation R x t) - zeroModeVec (perturbation R x 0) =
      zeroModeVec (x t - circularEvolution R t - x 0) := by
  have h := congrArg zeroModeVec (zeroModePerturb_sub_zero R x t)
  simpa [zeroModePerturb_def] using h

/-- Continuity of $t \mapsto \boldsymbol{\varphi}(t)$ in $H^2(\mathbb{T}_{2\pi R})$ on
$[0, \infty)$ along any periodic binormal flow solution. -/
theorem continuousOn_perturbation_h2 (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀) :
    ContinuousOn
      (fun t ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x t))
      (Set.Ici (0 : ℝ)) := by
  have hcirc := isPeriodicBinormalSolution_circularEvolution R (pos_radius_of_fact R)
  refine (hsol.continuousOn_h2.sub hcirc.continuousOn_h2).congr fun t _ ↦ ?_
  rw [perturbation_def, map_sub]; rfl

/-- Nonlinear evolution equation $\boldsymbol{\varphi}_t = \mathbf{x}^R_s \times
\boldsymbol{\varphi}_{ss} + \boldsymbol{\varphi}_s \times \mathbf{x}^R_{ss} +
\boldsymbol{\varphi}_s \times \boldsymbol{\varphi}_{ss}$ in $H^2(\mathbb{T}_{2\pi R})$ for $t > 0$
along any periodic binormal flow solution. -/
theorem hasDerivAt_perturbation_h2 (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x τ))
      (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (circularEvolution R t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (perturbation R x t)) +
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (perturbation R x t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
            (circularEvolution R t)) +
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (perturbation R x t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (perturbation R x t)))
      t := by
  have hcirc := isPeriodicBinormalSolution_circularEvolution R (pos_radius_of_fact R)
  have hsub := (hsol.hasDerivAt_h2 ht).sub (hcirc.hasDerivAt_h2 ht)
  have hx_eq : x t = circularEvolution R t + perturbation R x t := by
    rw [perturbation_def, add_sub_cancel]
  have hrhs :
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)) -
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (circularEvolution R t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
            (circularEvolution R t)) =
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (circularEvolution R t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (perturbation R x t)) +
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (perturbation R x t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
            (circularEvolution R t)) +
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (perturbation R x t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (perturbation R x t)) := by
    rw [hx_eq]
    simp only [map_add, add_apply]
    abel
  rw [hrhs] at hsub
  exact hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by dsimp only; rw [perturbation_def, map_sub]; rfl)

end PerturbationDecomposition

/-! ### 3. Conservation Laws for Periodic Binormal Flow Perturbations -/

section ConservationLaws

/-- Preservation of unit-speed arclength parametrization $|\mathbf{x}_s(s, t)| = 1$ for all
$t \ge 0$ along solutions of the periodic Localized Induction Equation on $\mathbb{T}_{2\pi R}$. -/
theorem solution_arclength_preserved (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) (x t) :=
  hsol.isArclengthPeriodicCurve (2 * π * R) harc ht

/-- Conservation of the fluid impulse $\mathbf{P}[\mathbf{x}(t)] = \mathbf{P}[\mathbf{x}_0]$ for
all $t \ge 0$ along unit-speed solutions of the periodic Localized Induction Equation on
$\mathbb{T}_{2\pi R}$. -/
theorem solution_fluidImpulse_conserved (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (x t)) =
      fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) :=
  hsol.fluidImpulse_eq (2 * π * R) harc ht

/-- Conservation of the relative energy $E[\boldsymbol{\varphi}(t)] = E[\boldsymbol{\varphi}(0)]$
for all $t \ge 0$ along unit-speed solutions of the periodic Localized Induction Equation on
$\mathbb{T}_{2\pi R}$. -/
theorem solution_relativeEnergy_conserved (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    relativeEnergy R
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x t)) =
      relativeEnergy R
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x 0)) := by
  rw [perturbation_def, perturbation_zero, hsol.at_zero]
  exact hsol.relativeEnergy_eq R harc ht

/-- Combined conservation laws (arclength parametrization, fluid impulse, and relative energy)
for unit-speed solutions of the periodic Localized Induction Equation on $\mathbb{T}_{2\pi R}$. -/
theorem conservation_laws (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) (x t) ∧
      fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (x t)) =
        fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) ∧
      relativeEnergy R
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x t)) =
        relativeEnergy R
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x 0)) :=
  ⟨solution_arclength_preserved R hsol harc ht,
    solution_fluidImpulse_conserved R hsol harc ht,
    solution_relativeEnergy_conserved R hsol harc ht⟩

end ConservationLaws

/-! ### 4. Orbital Distance Fourier Mode Decomposition -/

section OrbitalDistModeDecomp

/-- First-harmonic $H^2(\mathbb{T}_{2\pi R})$ orbital distance
$\inf_{\alpha \in \mathbb{R}} \|\mathbf{x}^R_0 + \psi - Q^\alpha_z \mathbf{x}^R_0\|_{H^2}$. -/
noncomputable def pm1OrbitalDistH2 (R : ℝ) [Fact (0 < 2 * π * R)]
    (ψ : CircleSobolev 2 E₃) : ℝ :=
  sInf ((fun α : ℝ ↦ hmNorm (2 * π * R) 2
    (circularProfile R 2 + ψ - matMulSobolevC3 (rotZ α) (circularProfile R 2))) '' Set.univ)

theorem pm1OrbitalDistH2_def (R : ℝ) [Fact (0 < 2 * π * R)] (ψ : CircleSobolev 2 E₃) :
    pm1OrbitalDistH2 R ψ =
      sInf ((fun α : ℝ ↦ hmNorm (2 * π * R) 2
        (circularProfile R 2 + ψ -
          matMulSobolevC3 (rotZ α) (circularProfile R 2))) '' Set.univ) := by
  rfl

/-- Lower boundedness by $0$ of the image set defining `pm1OrbitalDistH2 R ψ`. -/
theorem bddBelow_pm1OrbitalDistH2_image (R : ℝ) [Fact (0 < 2 * π * R)]
    (ψ : CircleSobolev 2 E₃) :
    BddBelow ((fun α : ℝ ↦ hmNorm (2 * π * R) 2
      (circularProfile R 2 + ψ -
        matMulSobolevC3 (rotZ α) (circularProfile R 2))) '' Set.univ) :=
  ⟨0, by rintro _ ⟨α, -, rfl⟩; exact hmNorm_nonneg _ _ _⟩

/-- Nonnegativity of `pm1OrbitalDistH2 R ψ`. -/
theorem pm1OrbitalDistH2_nonneg (R : ℝ) [Fact (0 < 2 * π * R)] (ψ : CircleSobolev 2 E₃) :
    0 ≤ pm1OrbitalDistH2 R ψ :=
  le_csInf (Set.univ_nonempty.image _)
    (by rintro _ ⟨α, -, rfl⟩; exact hmNorm_nonneg _ _ _)

/-- Upper bound on `pm1OrbitalDistH2 R ψ` at any axial rotation angle $\alpha \in \mathbb{R}$. -/
theorem pm1OrbitalDistH2_le (R : ℝ) [Fact (0 < 2 * π * R)] (ψ : CircleSobolev 2 E₃) (α : ℝ) :
    pm1OrbitalDistH2 R ψ ≤
      hmNorm (2 * π * R) 2
        (circularProfile R 2 + ψ - matMulSobolevC3 (rotZ α) (circularProfile R 2)) :=
  csInf_le (bddBelow_pm1OrbitalDistH2_image R ψ) ⟨α, Set.mem_univ α, rfl⟩

/-- Representation of `pm1OrbitalDistH2 R ψ` as a `ciInf` over $\alpha \in \mathbb{R}$. -/
theorem pm1OrbitalDistH2_eq_ciInf (R : ℝ) [Fact (0 < 2 * π * R)] (ψ : CircleSobolev 2 E₃) :
    pm1OrbitalDistH2 R ψ =
      ⨅ α : ℝ, hmNorm (2 * π * R) 2
        (circularProfile R 2 + ψ - matMulSobolevC3 (rotZ α) (circularProfile R 2)) := by
  rw [pm1OrbitalDistH2_def, Set.image_univ]; rfl

/-- Attainment of the infimum in `pm1OrbitalDistH2 R ψ` at some rotation angle
$\alpha \in \mathbb{R}$. -/
theorem exists_pm1OrbitalDistH2_eq (R : ℝ) [Fact (0 < 2 * π * R)] (ψ : CircleSobolev 2 E₃) :
    ∃ α : ℝ,
      hmNorm (2 * π * R) 2
        (circularProfile R 2 + ψ - matMulSobolevC3 (rotZ α) (circularProfile R 2)) =
        pm1OrbitalDistH2 R ψ := by
  let g : ℝ → ℝ := fun α ↦ hmNorm (2 * π * R) 2
    (circularProfile R 2 + ψ - matMulSobolevC3 (rotZ α) (circularProfile R 2))
  have hg_cont : Continuous g := by
    have hinner : Continuous fun α : ℝ ↦
        circularProfile R 2 + ψ - matMulSobolevC3 (rotZ α) (circularProfile R 2) :=
      continuous_const.sub (continuous_matMulSobolevC3_rotZ (circularProfile R 2))
    dsimp only [g]
    simp_rw [hmNorm_def]
    exact continuous_norm.comp ((sobolevJet (2 * π * R) 2).continuous.comp hinner)
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * π)).Nonempty :=
    Set.nonempty_Icc.mpr (by positivity)
  obtain ⟨α₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont.continuousOn
  refine ⟨α₀, le_antisymm ?_ (pm1OrbitalDistH2_le R ψ α₀)⟩
  refine le_csInf (Set.univ_nonempty.image _) ?_
  rintro _ ⟨α, -, rfl⟩
  obtain ⟨α₁, hα₁, hrot⟩ := exists_mem_Icc_two_pi_rotZ_eq α
  have heq : g α = g α₁ := by dsimp [g]; rw [hrot]
  calc hmNorm (2 * π * R) 2
        (circularProfile R 2 + ψ - matMulSobolevC3 (rotZ α₀) (circularProfile R 2))
      = g α₀ := rfl
    _ ≤ g α₁ := hmin hα₁
    _ = g α := heq.symm

/-- Exact Pythagorean decomposition of the squared $H^2(\mathbb{T}_{2\pi R})$ orbital distance
into the $\pm 1$ rotational modulation distance and the $|n| \ge 2$ perturbation norm after
eliminating the zero mode via $\tau = (t/R)\mathbf{e}_3 + \mathbf{g}(t)$. -/
theorem orbitalDist_sq_eq_pm1OrbitalDistH2_sq_add_highMode (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {t : ℝ} (hx : IsRealPeriodic (x t)) :
    orbitalDist R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t)) ^ 2 =
      pm1OrbitalDistH2 R
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (pm1ModePerturb R x t)) ^ 2 +
        hmNorm (2 * π * R) 2
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ^ 2 := by
  let X := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t)
  let Ψ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (pm1ModePerturb R x t)
  let Φ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)
  have hX_real : IsRealPeriodic X := hx.inclusion _
  have him0 : imE3 (X.coeff 0) = 0 := by
    rw [← ofRealE3_zeroModeVec_eq_coeff_zero_of_isRealPeriodic hX_real, imE3_ofRealE3]
  have hinc_circ : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (circularProfile R 4) =
      circularProfile R 2 :=
    CircleSobolev.ext (funext fun n ↦ by simp)
  have hprojPm1 : projPm1 X = circularProfile R 2 + Ψ := by
    have h := congrArg (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4))
      (pm1ModePerturb_add_circularProfile R x t)
    simpa [X, Ψ, map_add, hinc_circ, projPm1, inclusion_projSet] using h.symm
  have hprojHigh : projHigh 2 X = Φ :=
    (inclusion_highModePerturb_eq_projHigh (by norm_num : (2 : ℝ) ≤ 4) R x t).symm
  have hdecomp (α : ℝ) (τ : R₃) :
      hmNorm (2 * π * R) 2
          (X - (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
            CircleSobolev.single 0 (ofRealE3 τ))) ^ 2 =
        (2 * π * R) * ‖reE3 (X.coeff 0) - τ‖ ^ 2 +
          hmNorm (2 * π * R) 2
            (circularProfile R 2 + Ψ - matMulSobolevC3 (rotZ α) (circularProfile R 2)) ^ 2 +
          hmNorm (2 * π * R) 2 Φ ^ 2 := by
    rw [hmNorm_sub_orbit_sq_decomp R X α τ, him0, norm_zero, zero_pow two_ne_zero, add_zero,
      hprojPm1, hprojHigh]
  refine le_antisymm ?_ ?_
  · obtain ⟨α₀, hα₀⟩ := exists_pm1OrbitalDistH2_eq R Ψ
    have hle := orbitalDist_le R X α₀ (reE3 (X.coeff 0))
    have hsq : orbitalDist R X ^ 2 ≤ hmNorm (2 * π * R) 2
        (X - (matMulSobolevC3 (rotZ α₀) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 (reE3 (X.coeff 0))))) ^ 2 :=
      pow_le_pow_left₀ (orbitalDist_nonneg R X) hle 2
    rw [hdecomp α₀ (reE3 (X.coeff 0)), sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_add, hα₀] at hsq
    exact hsq
  · obtain ⟨α₁, τ₁, hα₁τ₁⟩ := exists_orbitalDist_eq R X
    have hpm1_sq : pm1OrbitalDistH2 R Ψ ^ 2 ≤ hmNorm (2 * π * R) 2
        (circularProfile R 2 + Ψ - matMulSobolevC3 (rotZ α₁) (circularProfile R 2)) ^ 2 :=
      pow_le_pow_left₀ (pm1OrbitalDistH2_nonneg R Ψ) (pm1OrbitalDistH2_le R Ψ α₁) 2
    have hnonneg0 : 0 ≤ (2 * π * R) * ‖reE3 (X.coeff 0) - τ₁‖ ^ 2 :=
      mul_nonneg (Fact.out : 0 < 2 * π * R).le (sq_nonneg _)
    calc pm1OrbitalDistH2 R Ψ ^ 2 + hmNorm (2 * π * R) 2 Φ ^ 2
        ≤ (2 * π * R) * ‖reE3 (X.coeff 0) - τ₁‖ ^ 2 +
            hmNorm (2 * π * R) 2
              (circularProfile R 2 + Ψ -
                matMulSobolevC3 (rotZ α₁) (circularProfile R 2)) ^ 2 +
            hmNorm (2 * π * R) 2 Φ ^ 2 := by linarith
      _ = orbitalDist R X ^ 2 := by rw [← hdecomp α₁ τ₁, hα₁τ₁]

/-- Subadditive bound $\mathrm{dist}(\mathbf{x}(t), \Sigma) \le \mathrm{dist}_{\pm 1, H^2} +
\|\tilde{\boldsymbol{\varphi}}(t)\|_{H^2}$ deduced from the orthogonal mode decomposition. -/
theorem orbitalDist_le_pm1OrbitalDistH2_add_highMode (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {t : ℝ} (hx : IsRealPeriodic (x t)) :
    orbitalDist R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t)) ≤
      pm1OrbitalDistH2 R
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (pm1ModePerturb R x t)) +
        hmNorm (2 * π * R) 2
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) := by
  let d := orbitalDist R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t))
  let a := pm1OrbitalDistH2 R
    (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (pm1ModePerturb R x t))
  let b := hmNorm (2 * π * R) 2
    (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t))
  have ha : 0 ≤ a := pm1OrbitalDistH2_nonneg _ _
  have hb : 0 ≤ b := hmNorm_nonneg _ _ _
  have hsq : d ^ 2 ≤ (a + b) ^ 2 := by
    have hid : d ^ 2 = a ^ 2 + b ^ 2 := orbitalDist_sq_eq_pm1OrbitalDistH2_sq_add_highMode R hx
    nlinarith
  exact (pow_le_pow_iff_left₀ (orbitalDist_nonneg _ _) (add_nonneg ha hb) two_ne_zero).mp hsq

end OrbitalDistModeDecomp

/-! ### 5. High-Frequency $|n| \ge 2$ Energy Equivalence and Global Stability -/

section HighModeEstimates

/-- Relative energy bilinear form
$\langle \mathbf{u}, \mathbf{v} \rangle_E =
\frac{1}{2\pi R} \int_{\mathbb{T}} (\mathbf{u}_{ss}\cdot\mathbf{v}_{ss} -
R^{-2} \mathbf{u}_s \cdot \mathbf{v}_s)\,ds$ on $H^2(\mathbb{T}_{2\pi R}, \mathbb{C}^3)$. -/
noncomputable def energyInner (R : ℝ) [Fact (0 < 2 * π * R)]
    (u v : CircleSobolev 2 E₃) : ℝ :=
  (1 / (2 * π * R)) * relativeEnergyBil R u v

theorem energyInner_def (R : ℝ) [Fact (0 < 2 * π * R)] (u v : CircleSobolev 2 E₃) :
    energyInner R u v = (1 / (2 * π * R)) * relativeEnergyBil R u v := by
  rfl

/-- Relative energy seminorm $\|u\|_E = \sqrt{\langle u, u \rangle_E} =
\sqrt{\frac{1}{2\pi R} E_R[u]}$ on $H^2(\mathbb{T}_{2\pi R}, \mathbb{C}^3)$, guarded by
`relativeEnergy_nonneg R u`. -/
noncomputable def energyNorm (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) : ℝ :=
  Real.sqrt (energyInner R u u)

theorem energyNorm_def (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    energyNorm R u = Real.sqrt (energyInner R u u) := by
  rfl

/-- Nonnegativity of `energyNorm R u`. -/
theorem energyNorm_nonneg (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    0 ≤ energyNorm R u :=
  Real.sqrt_nonneg _

/-- Squaring `energyNorm R u` recovers `(1 / (2 * π * R)) * relativeEnergy R u`. -/
theorem energyNorm_sq (R : ℝ) [hL : Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    energyNorm R u ^ 2 = (1 / (2 * π * R)) * relativeEnergy R u := by
  rw [energyNorm_def, energyInner_def, ← relativeEnergy_def]
  exact Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_one hL.out.le) (relativeEnergy_nonneg R u))

/-- Exact Parseval identity for `energyNorm`:
$\|u\|_E^2 = \frac{1}{R^4} \sum_{n \in \mathbb{Z}} n^2(n^2 - 1) \|\hat{u}_n\|^2$. -/
theorem hasSum_energyNorm_sq (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    HasSum
      (fun n : ℤ ↦ (1 / R ^ 4) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ‖u.coeff n‖ ^ 2))
      (energyNorm R u ^ 2) := by
  have hR : 0 < R := pos_radius_of_fact R
  rw [energyNorm_sq]
  refine ((hasSum_relativeEnergy R u).mul_left (1 / (2 * π * R))).congr_fun fun n ↦ ?_
  field_simp [Real.pi_ne_zero, hR.ne']

@[simp] theorem energyNorm_zero (R : ℝ) [Fact (0 < 2 * π * R)] :
    energyNorm R (0 : CircleSobolev 2 E₃) = 0 := by
  rw [energyNorm_def, energyInner_def, ← relativeEnergy_def, relativeEnergy_eq_tsum]
  simp

/-- Projecting onto $|n| \ge 2$ preserves `energyNorm R u` since modes $0$ and $\pm 1$ lie in
the kernel of the relative energy. -/
theorem energyNorm_projHigh_two (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    energyNorm R (projHigh 2 u) = energyNorm R u := by
  rw [energyNorm_def, energyNorm_def, energyInner_def, energyInner_def,
    ← relativeEnergy_def, ← relativeEnergy_def, relativeEnergy_projHigh_two]

private lemma hasSum_hmNorm_two_two_pi_mul (R : ℝ) [Fact (0 < 2 * π * R)]
    (u : CircleSobolev 2 E₃) :
    HasSum
      (fun n : ℤ ↦
        (2 * π / R ^ 3) * ((R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * ‖u.coeff n‖ ^ 2))
      (hmNorm (2 * π * R) 2 u ^ 2) := by
  have hR : 0 < R := pos_radius_of_fact R
  refine (hasSum_hmNorm_sq (2 * π * R) 2 u).congr_fun fun n ↦ ?_
  have hdiv : 2 * π * |(n : ℝ)| / (2 * π * R) = |(n : ℝ)| / R := by
    field_simp [Real.pi_ne_zero, hR.ne']
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one,
    hdiv, div_pow]
  have hn2 : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs (n : ℝ)
  have hn4 : |(n : ℝ)| ^ (2 * 2) = (n : ℝ) ^ 4 := by
    rw [show 2 * 2 = 4 by norm_num, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hn2, ← pow_mul]
  rw [hn2, hn4]
  field_simp [hR.ne']
  ring

private lemma relativeEnergy_le_hmNorm_sq (R : ℝ) [Fact (0 < 2 * π * R)]
    (u : CircleSobolev 2 E₃) :
    relativeEnergy R u ≤ hmNorm (2 * π * R) 2 u ^ 2 := by
  have hR : 0 < R := pos_radius_of_fact R
  have hpt (n : ℤ) :
      (2 * π / R ^ 3) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ‖u.coeff n‖ ^ 2) ≤
        (2 * π / R ^ 3) * ((R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * ‖u.coeff n‖ ^ 2) := by
    have hpoly : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) ≤ R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4 := by
      nlinarith [sq_nonneg (R ^ 2), sq_nonneg R, sq_nonneg (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (sq_nonneg _))
      (by positivity)
  exact hasSum_le hpt (hasSum_relativeEnergy R u) (hasSum_hmNorm_two_two_pi_mul R u)

private lemma hmNorm_sq_le_mul_relativeEnergy_of_projLe1_eq_zero (R : ℝ) [Fact (0 < 2 * π * R)]
    {u : CircleSobolev 2 E₃} (hu : projLe1 u = 0) :
    hmNorm (2 * π * R) 2 u ^ 2 ≤ ((4 / 3) * (R ^ 4 + R ^ 2 + 1)) * relativeEnergy R u := by
  have hR : 0 < R := pos_radius_of_fact R
  let Csq : ℝ := (4 / 3) * (R ^ 4 + R ^ 2 + 1)
  have hpt (n : ℤ) :
      (2 * π / R ^ 3) * ((R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * ‖u.coeff n‖ ^ 2) ≤
        Csq * ((2 * π / R ^ 3) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ‖u.coeff n‖ ^ 2)) := by
    by_cases hn : n.natAbs ≤ 1
    · have hcoeff0 : u.coeff n = 0 := by
        have hc := congrArg (fun v : CircleSobolev 2 E₃ ↦ v.coeff n) hu
        simpa [coeff_projLe1, hn] using hc
      simp [hcoeff0]
    · have hn2_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases (by omega : n ≤ -2 ∨ 2 ≤ n) with hn2 | hp2
        · have hnr : (n : ℝ) ≤ -2 := by exact_mod_cast hn2
          nlinarith
        · have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp2
          nlinarith
      have hn4_ge : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
        have : (4 : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hn2_ge 2
        nlinarith
      have h34 : (3 / 4 : ℝ) * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
        nlinarith [sq_nonneg (n : ℝ)]
      have hupper : R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4 ≤
          (R ^ 4 + R ^ 2 + 1) * (n : ℝ) ^ 4 := by
        nlinarith [sq_nonneg (R ^ 2), sq_nonneg R]
      have hpoly : R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4 ≤
          Csq * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)) := by
        dsimp [Csq]
        nlinarith [sq_nonneg (R ^ 2), sq_nonneg R]
      calc (2 * π / R ^ 3) * ((R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * ‖u.coeff n‖ ^ 2)
          ≤ (2 * π / R ^ 3) * ((Csq * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1))) * ‖u.coeff n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (sq_nonneg _))
              (by positivity)
        _ = Csq * ((2 * π / R ^ 3) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ‖u.coeff n‖ ^ 2)) := by
            ring
  exact hasSum_le hpt (hasSum_hmNorm_two_two_pi_mul R u)
    ((hasSum_relativeEnergy R u).mul_left Csq)

/-- Pointwise upper bound $\|u\|_E \le \frac{1}{\sqrt{2\pi R}} \|u\|_{H^2(\mathbb{T}_{2\pi R})}$
for every $u \in H^2(\mathbb{T}_{2\pi R}, \mathbb{C}^3)$. -/
theorem energyNorm_le_hmNorm (R : ℝ) [hL : Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    energyNorm R u ≤ (1 / Real.sqrt (2 * π * R)) * hmNorm (2 * π * R) 2 u := by
  have hsq : energyNorm R u ^ 2 ≤ ((1 / Real.sqrt (2 * π * R)) * hmNorm (2 * π * R) 2 u) ^ 2 := by
    rw [energyNorm_sq, mul_pow, div_pow, one_pow, Real.sq_sqrt hL.out.le]
    exact mul_le_mul_of_nonneg_left (relativeEnergy_le_hmNorm_sq R u)
      (div_nonneg zero_le_one hL.out.le)
  exact (pow_le_pow_iff_left₀ (energyNorm_nonneg R u)
    (mul_nonneg (by positivity) (hmNorm_nonneg _ _ _)) two_ne_zero).mp hsq

/-- Explicit coercivity bound $\|u\|_{H^2(\mathbb{T}_{2\pi R})} \le
\sqrt{\frac{4}{3}(2\pi R)(R^4 + R^2 + 1)}\,\|u\|_E$ on the high-frequency subspace
$\mathcal{P}_{|n|\le 1} u = 0$. -/
theorem hmNorm_le_mul_energyNorm_of_projLe1_eq_zero (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    {u : CircleSobolev 2 E₃} (hu : projLe1 u = 0) :
    hmNorm (2 * π * R) 2 u ≤
      Real.sqrt ((4 / 3) * (2 * π * R) * (R ^ 4 + R ^ 2 + 1)) * energyNorm R u := by
  have hCsq_nn : 0 ≤ (4 / 3) * (2 * π * R) * (R ^ 4 + R ^ 2 + 1) := by
    have hpoly : 0 ≤ R ^ 4 + R ^ 2 + 1 := by nlinarith [sq_nonneg (R ^ 2), sq_nonneg R]
    exact mul_nonneg (mul_nonneg (by norm_num) hL.out.le) hpoly
  have hsq : hmNorm (2 * π * R) 2 u ^ 2 ≤
      (Real.sqrt ((4 / 3) * (2 * π * R) * (R ^ 4 + R ^ 2 + 1)) * energyNorm R u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCsq_nn, energyNorm_sq]
    have hmul :
        (4 / 3) * (2 * π * R) * (R ^ 4 + R ^ 2 + 1) * ((1 / (2 * π * R)) * relativeEnergy R u) =
          ((4 / 3) * (R ^ 4 + R ^ 2 + 1)) * relativeEnergy R u := by
      have hR : 0 < R := pos_radius_of_fact R
      field_simp [Real.pi_ne_zero, hR.ne']
    rw [hmul]
    exact hmNorm_sq_le_mul_relativeEnergy_of_projLe1_eq_zero R hu
  exact (pow_le_pow_iff_left₀ (hmNorm_nonneg _ _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg R u)) two_ne_zero).mp hsq

/-- Two-sided norm equivalence $\|u\|_E \approx \|u\|_{H^2(\mathbb{T}_{2\pi R})}$ (Lemma 2.2) on
the high-frequency subspace $\mathcal{P}_{|n|\le 1} u = 0$, with constant $C \ge 1$ depending only
on $R$. -/
theorem energyNorm_equiv_hmNorm_of_projLe1_eq_zero (R : ℝ) [hL : Fact (0 < 2 * π * R)] :
    ∃ C ≥ 1, ∀ u : CircleSobolev 2 E₃, projLe1 u = 0 →
      C⁻¹ * hmNorm (2 * π * R) 2 u ≤ energyNorm R u ∧
        energyNorm R u ≤ C * hmNorm (2 * π * R) 2 u := by
  let C₁ : ℝ := 1 / Real.sqrt (2 * π * R)
  let C₂ : ℝ := Real.sqrt ((4 / 3) * (2 * π * R) * (R ^ 4 + R ^ 2 + 1))
  let C : ℝ := max 1 (max C₁ C₂)
  have hC_ge : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge
  have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
  have hC₂_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right 1 _)
  refine ⟨C, hC_ge, fun u hu ↦ ⟨?_, ?_⟩⟩
  · refine (inv_mul_le_iff₀ hC_pos).mpr ?_
    exact (hmNorm_le_mul_energyNorm_of_projLe1_eq_zero R hu).trans
      (mul_le_mul_of_nonneg_right hC₂_le (energyNorm_nonneg R u))
  · exact (energyNorm_le_hmNorm R u).trans
      (mul_le_mul_of_nonneg_right hC₁_le (hmNorm_nonneg _ _ _))

private lemma projLe1_projHigh_two_eq_zero {s : ℝ} (u : CircleSobolev s E₃) :
    projLe1 (projHigh 2 u) = 0 := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  classical
  simp only [coeff_projLe1, coeff_projHigh, Set.indicator_apply, Set.mem_ofPred_eq, coeff_zero,
    Pi.zero_apply]
  by_cases h1 : n.natAbs ≤ 1
  · have h2 : ¬ 2 ≤ n.natAbs := by omega
    simp [h1, h2]
  · simp [h1]

/-- Corollary 2.3: uniform three-way squared equivalence
$\|\tilde{\boldsymbol{\varphi}}(t)\|_{H^2}^2 \approx \|\tilde{\boldsymbol{\varphi}}(0)\|_{H^2}^2
\approx E[\boldsymbol{\varphi}_0]$ for all $t \ge 0$ along unit-speed solutions of the periodic
Localized Induction Equation, with constant $C \ge 1$ depending only on $R$. -/
theorem highModePerturb_hmNorm_equiv (R : ℝ) [Fact (0 < 2 * π * R)] :
    ∃ C ≥ 1, ∀ (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃),
      IsPeriodicBinormalSolution (2 * π * R) x x₀ →
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀ →
      ∀ {t : ℝ}, 0 ≤ t →
        (C⁻¹ * hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x 0)) ^ 2 ≤
          hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ^ 2 ∧
        hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ^ 2 ≤
          C * hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x 0)) ^ 2) ∧
        (C⁻¹ * relativeEnergy R
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4)) ≤
          hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x 0)) ^ 2 ∧
        hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x 0)) ^ 2 ≤
          C * relativeEnergy R
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4))) ∧
        (C⁻¹ * relativeEnergy R
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4)) ≤
          hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ^ 2 ∧
        hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ^ 2 ≤
          C * relativeEnergy R
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4))) := by
  let C : ℝ := (4 / 3) * (R ^ 4 + R ^ 2 + 1)
  have hC_ge : 1 ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (R ^ 2), sq_nonneg R]
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge
  have hC_inv_le : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC_ge
  refine ⟨C, hC_ge, fun x x₀ hsol harc {t} ht ↦ ?_⟩
  let φt := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x t)
  let φ0 := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x 0)
  have hφ0_eq : φ0 =
      CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4) := by
    dsimp [φ0]
    rw [perturbation_zero, hsol.at_zero]
  have hEt : relativeEnergy R (projHigh 2 φt) = relativeEnergy R φ0 := by
    rw [relativeEnergy_projHigh_two, solution_relativeEnergy_conserved R hsol harc ht]
  have hE0 : relativeEnergy R (projHigh 2 φ0) = relativeEnergy R φ0 :=
    relativeEnergy_projHigh_two R φ0
  have hE0_nn : 0 ≤ relativeEnergy R φ0 := relativeEnergy_nonneg R φ0
  have hlo_t : relativeEnergy R φ0 ≤ hmNorm (2 * π * R) 2 (projHigh 2 φt) ^ 2 := by
    rw [← hEt]; exact relativeEnergy_le_hmNorm_sq R (projHigh 2 φt)
  have hup_t : hmNorm (2 * π * R) 2 (projHigh 2 φt) ^ 2 ≤ C * relativeEnergy R φ0 := by
    rw [← hEt]
    exact hmNorm_sq_le_mul_relativeEnergy_of_projLe1_eq_zero R (projLe1_projHigh_two_eq_zero φt)
  have hlo_0 : relativeEnergy R φ0 ≤ hmNorm (2 * π * R) 2 (projHigh 2 φ0) ^ 2 := by
    rw [← hE0]; exact relativeEnergy_le_hmNorm_sq R (projHigh 2 φ0)
  have hup_0 : hmNorm (2 * π * R) 2 (projHigh 2 φ0) ^ 2 ≤ C * relativeEnergy R φ0 := by
    rw [← hE0]
    exact hmNorm_sq_le_mul_relativeEnergy_of_projLe1_eq_zero R (projLe1_projHigh_two_eq_zero φ0)
  rw [inclusion_highModePerturb (by norm_num : (2 : ℝ) ≤ 4) R x t,
    inclusion_highModePerturb (by norm_num : (2 : ℝ) ≤ 4) R x 0, ← hφ0_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, hup_0⟩, ⟨?_, hup_t⟩⟩
  · exact (inv_mul_le_iff₀ hC_pos).mpr (hup_0.trans (mul_le_mul_of_nonneg_left hlo_t hC_pos.le))
  · exact hup_t.trans (mul_le_mul_of_nonneg_left hlo_0 hC_pos.le)
  · exact (mul_le_of_le_one_left hE0_nn hC_inv_le).trans hlo_0
  · exact (mul_le_of_le_one_left hE0_nn hC_inv_le).trans hlo_t

/-- Explicit high-frequency energy bound: for all $t \ge 0$ along unit-speed solutions of the
periodic Localized Induction Equation,
$\|\tilde{\boldsymbol{\varphi}}(t)\|_{H^2}^2 \le \frac{4}{3}(R^4 + R^2 + 1)\,
E[\boldsymbol{\varphi}_0]$. -/
theorem highModePerturb_hmNorm_sq_le_relativeEnergy (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    hmNorm (2 * π * R) 2
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ^ 2 ≤
      ((4 / 3) * (R ^ 4 + R ^ 2 + 1)) *
        relativeEnergy R
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4)) := by
  let φt := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (perturbation R x t)
  rw [inclusion_highModePerturb (by norm_num : (2 : ℝ) ≤ 4) R x t]
  have hcons := solution_relativeEnergy_conserved R hsol harc ht
  rw [perturbation_zero, hsol.at_zero] at hcons
  calc hmNorm (2 * π * R) 2 (projHigh 2 φt) ^ 2
      ≤ ((4 / 3) * (R ^ 4 + R ^ 2 + 1)) * relativeEnergy R (projHigh 2 φt) :=
        hmNorm_sq_le_mul_relativeEnergy_of_projLe1_eq_zero R (projLe1_projHigh_two_eq_zero φt)
    _ = ((4 / 3) * (R ^ 4 + R ^ 2 + 1)) *
          relativeEnergy R
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4)) := by
        rw [relativeEnergy_projHigh_two, hcons]

/-- Global-in-time high-frequency stability estimate: whenever
$\|\mathcal{P}_{|n|\ge 2}\mathbf{x}_0\|_{H^2} \le \delta$ (with $0 \le \delta$), the high-mode
perturbation satisfies $\|\tilde{\boldsymbol{\varphi}}(t)\|_{H^2} \le C \delta$ for all $t \ge 0$,
with $C \ge 1$ depending only on $R$. -/
theorem highModePerturb_hmNorm_le (R : ℝ) [Fact (0 < 2 * π * R)] :
    ∃ C ≥ 1, ∀ (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃) {δ : ℝ},
      IsPeriodicBinormalSolution (2 * π * R) x x₀ →
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀ →
      hmNorm (2 * π * R) 2
          (projHigh 2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀)) ≤ δ →
      ∀ {t : ℝ}, 0 ≤ t →
        hmNorm (2 * π * R) 2
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ≤
          C * δ := by
  obtain ⟨Csq, hCsq_ge, hequiv⟩ := highModePerturb_hmNorm_equiv R
  let C : ℝ := Real.sqrt Csq
  have hC_ge : 1 ≤ C := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCsq_ge
  refine ⟨C, hC_ge, fun x x₀ {δ} hsol harc hδ {t} ht ↦ ?_⟩
  have hup := (hequiv x x₀ hsol harc ht).1.2
  have h0 : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x 0) =
      projHigh 2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀) := by
    rw [inclusion_highModePerturb_eq_projHigh, hsol.at_zero]
  rw [h0] at hup
  have hδ_nn : 0 ≤ δ := (hmNorm_nonneg _ _ _).trans hδ
  have hsq :
      hmNorm (2 * π * R) 2
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ^ 2 ≤
        (C * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hCsq_ge)]
    exact hup.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hmNorm_nonneg _ _ _) hδ 2)
      (zero_le_one.trans hCsq_ge))
  exact (pow_le_pow_iff_left₀ (hmNorm_nonneg _ _ _)
    (mul_nonneg (zero_le_one.trans hC_ge) hδ_nn) two_ne_zero).mp hsq

end HighModeEstimates

end Papers.arxiv_2602_18155

end
