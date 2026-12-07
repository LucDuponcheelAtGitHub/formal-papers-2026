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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2602_18155.Basic

/-!
# Low-Mode ($\pm 1$) Orbital Stability Analysis for Circular Vortex Filaments

Sobolev norm equivalence on the $\pm 1$ Fourier modes, $L^2(\mathbb{T}_{2\pi R})$ first-harmonic
orbital distance, elementary complex phase optimization, orthogonal basis expansion
$\{\mathbf{C}_1, \overline{\mathbf{C}_1}, \mathbf{e}_3\}$ with global arclength and fluid
impulse control without any smallness threshold, $\boldsymbol{\psi}$ norm equivalence, and
global-in-time $\pm 1$ orbital stability for perturbations of circular vortex filaments governed
by the periodic Localized Induction Equation, proved under standard Lean axioms.

## Main declarations

- **High/low Sobolev equivalence and $\pm 1$ orbital distance**:
  `Papers.arxiv_2602_18155.hmNorm_projPm1_eq`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_def`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_nonneg`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_le`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_eq_ciInf`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistH2_eq_const_mul_pm1OrbitalDistL2`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistH2_pm1ModePerturb_eq`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_eq_const_mul_min_circle`.
- **Phase optimization and optimal phase**:
  `Papers.arxiv_2602_18155.norm_sub_exp_mul_sq`,
  `Papers.arxiv_2602_18155.min_norm_sub_exp_mul_sq`,
  `Papers.arxiv_2602_18155.optimalPhase`,
  `Papers.arxiv_2602_18155.optimalPhase_minimizes_pm1OrbitalDistL2`.
- **Radial/angular errors and arclength identity**:
  `Papers.arxiv_2602_18155.epsParallel`,
  `Papers.arxiv_2602_18155.epsPerp`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_sq_eq`,
  `Papers.arxiv_2602_18155.arclength_norm_coeff_one_sq_sub`,
  `Papers.arxiv_2602_18155.epsParallel_le_of_arclength`.
- **Orthogonal mode-1 basis and fluid impulse projection**:
  `Papers.arxiv_2602_18155.mode1Lambda`,
  `Papers.arxiv_2602_18155.mode1Mu`,
  `Papers.arxiv_2602_18155.mode1Nu`,
  `Papers.arxiv_2602_18155.coeff_one_eq_basis_expansion`,
  `Papers.arxiv_2602_18155.norm_coeff_one_sq_eq`,
  `Papers.arxiv_2602_18155.fluidImpulse_projPm1_inner_e3_eq`.
- **Global $\pm 1$ orbital stability without smallness**:
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_sq_eq_basis`,
  `Papers.arxiv_2602_18155.arclength_mode1_basis_eq`,
  `Papers.arxiv_2602_18155.fluidImpulse_e3_sub_ge_of_arclength`,
  `Papers.arxiv_2602_18155.mode1_basis_sq_le_fluidImpulse`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_sq_le_fluidImpulse`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistL2_sq_le`,
  `Papers.arxiv_2602_18155.pm1OrbitalDistH2_sq_le`,
  `Papers.arxiv_2602_18155.l2Norm_pm1ModePerturb_eq`,
  `Papers.arxiv_2602_18155.epsPerp_eq_radius_sq_mul`.

## Source correspondence

- Source manuscript: `v3_arXiv_Manuscript.tex` (`arXiv:2602.18155v3`):
  - Subsection 2.2 (lines 521--823):
    - High/low Sobolev equivalence and $\pm 1$ orbital distance.
    - Phase optimization lemma (Lemma 2.4) and optimal phase.
    - Orthogonal basis $\{\mathbf{C}_1, \overline{\mathbf{C}_1}, \mathbf{e}_3\}$,
      $\boldsymbol{\psi}$ norm identity (Lemma 2.6), and global $\pm 1$ stability
      $\mathrm{dist}_{\pm 1}(t)^2 \le 4 R d_1$ via arclength and fluid impulse conservation
      without any smallness assumption.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_18155

open Complex Matrix Real TauCeti TauCeti.CircleSobolev VortexFilament

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

private lemma pos_radius_of_fact (R : ℝ) [hL : Fact (0 < 2 * π * R)] : 0 < R :=
  pos_of_mul_pos_right hL.out (by positivity)

private lemma l2Norm_nonneg (L : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : CircleSobolev 0 E) : 0 ≤ l2Norm L u :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private lemma coeff_projPm1_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : ℝ} (u : CircleSobolev s E) : (projPm1 u).coeff 1 = u.coeff 1 := by
  simp [coeff_projPm1]

private lemma coeff_projPm1_neg_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : ℝ} (u : CircleSobolev s E) : (projPm1 u).coeff (-1) = u.coeff (-1) := by
  simp [coeff_projPm1]

private lemma coeff_projPm1_eq_zero_of_not_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {s : ℝ} (u : CircleSobolev s E) {n : ℤ}
    (hn : n ∉ ({-1, 1} : Finset ℤ)) : (projPm1 u).coeff n = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  classical
  simp [coeff_projPm1, hn.1, hn.2]

private lemma l2Norm_projPm1_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ℝ) (hL : 0 ≤ L) (v : CircleSobolev 0 E) :
    l2Norm L (projPm1 v) ^ 2 = L * (‖v.coeff (-1)‖ ^ 2 + ‖v.coeff 1‖ ^ 2) := by
  have hsum := (hasSum_norm_sq (projPm1 v)).mul_left L
  rw [← l2Norm_sq hL (projPm1 v)] at hsum
  have hfin : ∀ n : ℤ, n ∉ ({-1, 1} : Finset ℤ) →
      L * (weight (2 * (0 : ℝ)) n * ‖(projPm1 v).coeff n‖ ^ 2) = 0 := fun n hn ↦ by
    simp [coeff_projPm1_eq_zero_of_not_mem v hn]
  rw [← hsum.tsum_eq, tsum_eq_sum hfin, Finset.sum_pair (by norm_num)]
  simp [coeff_projPm1_neg_one, coeff_projPm1_one]
  ring

/-! ### 1. High/Low Sobolev Equivalence and $\pm 1$ Orbital Distance -/

section LowModeDistance

private lemma hmNorm_projPm1_sq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) [hL : Fact (0 < 2 * π * R)] (m : ℕ) (u : CircleSobolev (m : ℝ) E) :
    hmNorm (2 * π * R) m (projPm1 u) ^ 2 =
      (∑ j : Fin (m + 1), (1 / R) ^ (2 * j.1)) *
        l2Norm (2 * π * R) (projPm1 (CircleSobolev.inclusion (Nat.cast_nonneg m) u)) ^ 2 := by
  have hR : 0 < R := pos_radius_of_fact R
  have hsum_hm := hasSum_hmNorm_sq (2 * π * R) m (projPm1 u)
  have hfin_hm : ∀ n : ℤ, n ∉ ({-1, 1} : Finset ℤ) →
      2 * π * R * (∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / (2 * π * R)) ^ (2 * j.1)) *
        ‖(projPm1 u).coeff n‖ ^ 2 = 0 := fun n hn ↦ by
    simp [coeff_projPm1_eq_zero_of_not_mem u hn]
  have hpiR : 2 * π * (1 : ℝ) / (2 * π * R) = 1 / R := by field_simp [Real.pi_ne_zero, hR.ne']
  rw [← hsum_hm.tsum_eq, tsum_eq_sum hfin_hm, Finset.sum_pair (by norm_num),
    coeff_projPm1_neg_one, coeff_projPm1_one, l2Norm_projPm1_sq (2 * π * R) hL.out.le]
  simp only [abs_neg, abs_one, Int.cast_neg, Int.cast_one, hpiR, coeff_inclusion]
  ring

/-- Exact Sobolev norm proportionality on the $\pm 1$ modes:
$\|\mathcal{P}_{\pm 1} u\|_{H^m(\mathbb{T}_{2\pi R})} = \sqrt{\sum_{j=0}^m R^{-2j}} \,
\|\mathcal{P}_{\pm 1} u\|_{L^2(\mathbb{T}_{2\pi R})}$. -/
theorem hmNorm_projPm1_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) [Fact (0 < 2 * π * R)] (m : ℕ) (u : CircleSobolev (m : ℝ) E) :
    hmNorm (2 * π * R) m (projPm1 u) =
      Real.sqrt (∑ j : Fin (m + 1), (1 / R) ^ (2 * j.1)) *
        l2Norm (2 * π * R) (projPm1 (CircleSobolev.inclusion (Nat.cast_nonneg m) u)) := by
  have hR : 0 < R := pos_radius_of_fact R
  have hsum_nn : 0 ≤ ∑ j : Fin (m + 1), (1 / R) ^ (2 * j.1) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hsq : hmNorm (2 * π * R) m (projPm1 u) ^ 2 =
      (Real.sqrt (∑ j : Fin (m + 1), (1 / R) ^ (2 * j.1)) *
        l2Norm (2 * π * R) (projPm1 (CircleSobolev.inclusion (Nat.cast_nonneg m) u))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_nn, hmNorm_projPm1_sq_eq]
  exact (sq_eq_sq₀ (hmNorm_nonneg _ _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _))).mp hsq

/-- First-harmonic $L^2(\mathbb{T}_{2\pi R})$ orbital distance
$\mathrm{dist}_{\pm 1}(u) = \inf_{\sigma \in \mathbb{T}_{2\pi R}}
\|\mathcal{P}_{\pm 1} u - \mathbf{x}^R_0(\cdot + \sigma)\|_{L^2(\mathbb{T}_{2\pi R})}$. -/
noncomputable def pm1OrbitalDistL2 (R : ℝ) (u : CircleSobolev 0 E₃) : ℝ :=
  sInf ((fun σ : AddCircle (2 * π * R) ↦
    l2Norm (2 * π * R) (projPm1 u - CircleSobolev.rotate σ (circularProfile R 0))) '' Set.univ)

theorem pm1OrbitalDistL2_def (R : ℝ) (u : CircleSobolev 0 E₃) :
    pm1OrbitalDistL2 R u =
      sInf ((fun σ : AddCircle (2 * π * R) ↦
        l2Norm (2 * π * R)
          (projPm1 u - CircleSobolev.rotate σ (circularProfile R 0))) '' Set.univ) := by
  rfl

/-- Lower boundedness by $0$ of the image set defining `pm1OrbitalDistL2 R u`. -/
theorem bddBelow_pm1OrbitalDistL2_image (R : ℝ) (u : CircleSobolev 0 E₃) :
    BddBelow ((fun σ : AddCircle (2 * π * R) ↦
      l2Norm (2 * π * R)
        (projPm1 u - CircleSobolev.rotate σ (circularProfile R 0))) '' Set.univ) :=
  ⟨0, by rintro _ ⟨σ, -, rfl⟩; exact l2Norm_nonneg _ _⟩

/-- Nonnegativity of `pm1OrbitalDistL2 R u`. -/
theorem pm1OrbitalDistL2_nonneg (R : ℝ) (u : CircleSobolev 0 E₃) :
    0 ≤ pm1OrbitalDistL2 R u :=
  le_csInf (Set.univ_nonempty.image _) (by rintro _ ⟨σ, -, rfl⟩; exact l2Norm_nonneg _ _)

/-- Upper bound on `pm1OrbitalDistL2 R u` at any phase shift $\sigma \in \mathbb{T}_{2\pi R}$. -/
theorem pm1OrbitalDistL2_le (R : ℝ) (u : CircleSobolev 0 E₃) (σ : AddCircle (2 * π * R)) :
    pm1OrbitalDistL2 R u ≤
      l2Norm (2 * π * R) (projPm1 u - CircleSobolev.rotate σ (circularProfile R 0)) :=
  csInf_le (bddBelow_pm1OrbitalDistL2_image R u) ⟨σ, Set.mem_univ σ, rfl⟩

/-- Representation of `pm1OrbitalDistL2 R u` as a `ciInf` over
$\sigma \in \mathbb{T}_{2\pi R}$. -/
theorem pm1OrbitalDistL2_eq_ciInf (R : ℝ) (u : CircleSobolev 0 E₃) :
    pm1OrbitalDistL2 R u =
      ⨅ σ : AddCircle (2 * π * R),
        l2Norm (2 * π * R) (projPm1 u - CircleSobolev.rotate σ (circularProfile R 0)) := by
  rw [pm1OrbitalDistL2_def, Set.image_univ]; rfl

private lemma projPm1_circularProfile_eq_self (R s : ℝ) :
    projPm1 (circularProfile R s) = circularProfile R s := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [coeff_projPm1_one]
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · simp [coeff_projPm1_neg_one]
    · rw [coeff_projPm1_eq_zero_of_not_mem _ (by simp [hn1, hnm1]), coeff_circularProfile,
        ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hnm1 h).elim)]

private lemma projPm1_rotate_circularProfile (R s : ℝ) (σ : AddCircle (2 * π * R)) :
    projPm1 (CircleSobolev.rotate σ (circularProfile R s)) =
      CircleSobolev.rotate σ (circularProfile R s) := by
  rw [projPm1, ← rotate_projSet, ← projPm1, projPm1_circularProfile_eq_self]

/-- Exact proportionality between the $H^2$ rotational modulation distance `pm1OrbitalDistH2`
and the $L^2$ phase-shift orbital distance `pm1OrbitalDistL2`. -/
theorem pm1OrbitalDistH2_eq_const_mul_pm1OrbitalDistL2 (R : ℝ) [Fact (0 < 2 * π * R)]
    (u : CircleSobolev 2 E₃) :
    pm1OrbitalDistH2 R (projPm1 u - circularProfile R 2) =
      Real.sqrt (∑ j : Fin 3, (1 / R) ^ (2 * j.1)) *
        pm1OrbitalDistL2 R (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) := by
  have hR : 0 < R := pos_radius_of_fact R
  let c : ℝ := Real.sqrt (∑ j : Fin 3, (1 / R) ^ (2 * j.1))
  let u0 : CircleSobolev 0 E₃ := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by
    have h0 := Finset.single_le_sum (f := fun j : Fin 3 ↦ (1 / R) ^ (2 * j.1))
      (fun _ _ ↦ by positivity) (Finset.mem_univ (0 : Fin 3))
    simp only [Fin.val_zero, mul_zero, pow_zero] at h0; linarith)
  have hterm (α : ℝ) :
      hmNorm (2 * π * R) 2
          (circularProfile R 2 + (projPm1 u - circularProfile R 2) -
            matMulSobolevC3 (rotZ α) (circularProfile R 2)) =
        c * l2Norm (2 * π * R)
          (projPm1 u0 - CircleSobolev.rotate ((R * α : ℝ) : AddCircle (2 * π * R))
            (circularProfile R 0)) := by
    let σ : AddCircle (2 * π * R) := ((R * α : ℝ) : AddCircle (2 * π * R))
    have hsub_eq : circularProfile R 2 + (projPm1 u - circularProfile R 2) -
        matMulSobolevC3 (rotZ α) (circularProfile R 2) =
        projPm1 (u - CircleSobolev.rotate σ (circularProfile R 2)) := by
      rw [add_sub_cancel, matMulSobolevC3_rotZ_circularProfile R α 2 hR.ne', map_sub,
        projPm1_rotate_circularProfile]
    rw [hsub_eq, hmNorm_projPm1_eq R 2]
    have hinc : projPm1 (CircleSobolev.inclusion (Nat.cast_nonneg 2)
        (u - CircleSobolev.rotate σ (circularProfile R 2))) =
        projPm1 u0 - CircleSobolev.rotate σ (circularProfile R 0) := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      rcases eq_or_ne n 1 with rfl | hn1
      · simp [u0]
      · rcases eq_or_ne n (-1) with rfl | hnm1
        · simp [u0]
        · have hnot : n ∉ ({-1, 1} : Finset ℤ) := by simp [hn1, hnm1]
          rw [coeff_projPm1_eq_zero_of_not_mem _ hnot, coeff_sub, Pi.sub_apply,
            coeff_projPm1_eq_zero_of_not_mem _ hnot, coeff_rotate, coeff_circularProfile,
            ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hnm1 h).elim), smul_zero, sub_zero]
    rw [hinc]
  refine le_antisymm ?_ ?_
  · refine (div_le_iff₀' hc_pos).mp ?_
    rw [pm1OrbitalDistL2_eq_ciInf]
    refine le_ciInf fun σ ↦ (div_le_iff₀' hc_pos).mpr ?_
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective σ
    have hs : ((R * (s / R) : ℝ) : AddCircle (2 * π * R)) = (s : AddCircle (2 * π * R)) := by
      congr 1; field_simp [hR.ne']
    calc pm1OrbitalDistH2 R (projPm1 u - circularProfile R 2)
        ≤ hmNorm (2 * π * R) 2
            (circularProfile R 2 + (projPm1 u - circularProfile R 2) -
              matMulSobolevC3 (rotZ (s / R)) (circularProfile R 2)) :=
          pm1OrbitalDistH2_le R _ (s / R)
      _ = c * l2Norm (2 * π * R) (projPm1 u0 - CircleSobolev.rotate
            (s : AddCircle (2 * π * R)) (circularProfile R 0)) := by rw [hterm (s / R), hs]
  · rw [pm1OrbitalDistH2_eq_ciInf]
    exact le_ciInf fun α ↦ by
      rw [hterm α]; exact mul_le_mul_of_nonneg_left (pm1OrbitalDistL2_le R u0 _) hc_pos.le

/-- Exact proportionality between the $H^2$ and $L^2$ first-harmonic orbital distances of
`pm1ModePerturb R x t` and `x t`. -/
theorem pm1OrbitalDistH2_pm1ModePerturb_eq (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : ℝ → CircleSobolev 4 E₃) (t : ℝ) :
    pm1OrbitalDistH2 R
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (pm1ModePerturb R x t)) =
      Real.sqrt (∑ j : Fin 3, (1 / R) ^ (2 * j.1)) *
        pm1OrbitalDistL2 R (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (x t)) := by
  have hpm1 : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (pm1ModePerturb R x t) =
      projPm1 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t)) -
        circularProfile R 2 := by
    have hadd := congrArg (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4))
      (pm1ModePerturb_add_circularProfile R x t)
    have hc : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (circularProfile R 4) =
        circularProfile R 2 := CircleSobolev.ext (funext fun n ↦ by simp)
    rw [map_add, hc, projPm1, inclusion_projSet, ← projPm1] at hadd
    exact eq_sub_of_add_eq' hadd
  rw [hpm1, pm1OrbitalDistH2_eq_const_mul_pm1OrbitalDistL2]
  simp

private lemma fourier_one_two_pi_mul_radius (R θ : ℝ) (hR : R ≠ 0) :
    fourier 1 ((R * θ : ℝ) : AddCircle (2 * π * R)) = Complex.exp ((θ : ℂ) * I) := by
  rw [fourier_coe_apply]; congr 1; push_cast; field_simp [Real.pi_ne_zero, hR]

private lemma l2Norm_sub_rotate_circularProfile (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    {u : CircleSobolev 0 E₃} (hu : IsRealPeriodic u) (θ : ℝ) :
    l2Norm (2 * π * R)
        (projPm1 u - CircleSobolev.rotate ((R * θ : ℝ) : AddCircle (2 * π * R))
          (circularProfile R 0)) =
      Real.sqrt (4 * π * R) * ‖u.coeff 1 - Complex.exp ((θ : ℂ) * I) • circularVecC1 R‖ := by
  have hR : 0 < R := pos_radius_of_fact R
  let σ : AddCircle (2 * π * R) := ((R * θ : ℝ) : AddCircle (2 * π * R))
  let v : CircleSobolev 0 E₃ := u - CircleSobolev.rotate σ (circularProfile R 0)
  have hv_eq : projPm1 u - CircleSobolev.rotate σ (circularProfile R 0) = projPm1 v := by
    rw [map_sub, projPm1_rotate_circularProfile]
  have hv_m1 : ‖v.coeff (-1)‖ = ‖v.coeff 1‖ := by
    rw [isRealPeriodic_iff_conjVec3.mp (hu.sub ((isRealPeriodic_circularProfile R 0).rotate σ)) 1,
      norm_conjVec3]
  have hv1 : v.coeff 1 = u.coeff 1 - Complex.exp ((θ : ℂ) * I) • circularVecC1 R := by
    simp [v, σ, fourier_one_two_pi_mul_radius R θ hR.ne']
  have hsq : l2Norm (2 * π * R) (projPm1 v) ^ 2 =
      (Real.sqrt (4 * π * R) *
        ‖u.coeff 1 - Complex.exp ((θ : ℂ) * I) • circularVecC1 R‖) ^ 2 := by
    rw [l2Norm_projPm1_sq (2 * π * R) hL.out.le v, hv_m1, hv1, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 4 * π * R)]
    ring
  rw [hv_eq]
  exact (sq_eq_sq₀ (l2Norm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Fourier-coefficient characterization of the first-harmonic
orbital distance `pm1OrbitalDistL2 R u` for real-valued periodic curves $u \in L^2$. -/
theorem pm1OrbitalDistL2_eq_const_mul_min_circle (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    {u : CircleSobolev 0 E₃} (hu : IsRealPeriodic u) :
    pm1OrbitalDistL2 R u =
      Real.sqrt (4 * π * R) *
        ⨅ θ : ℝ, ‖u.coeff 1 - Complex.exp ((θ : ℂ) * I) • circularVecC1 R‖ := by
  have hR : 0 < R := pos_radius_of_fact R
  let c : ℝ := Real.sqrt (4 * π * R)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let F : ℝ → ℝ := fun θ ↦ ‖u.coeff 1 - Complex.exp ((θ : ℂ) * I) • circularVecC1 R‖
  have hbdd : BddBelow (Set.range F) := ⟨0, by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine (div_le_iff₀' hc_pos).mp (le_ciInf fun θ ↦ (div_le_iff₀' hc_pos).mpr ?_)
    exact (pm1OrbitalDistL2_le R u _).trans_eq (l2Norm_sub_rotate_circularProfile R hu θ)
  · rw [pm1OrbitalDistL2_eq_ciInf]
    refine le_ciInf fun σ ↦ ?_
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective σ
    have hs : ((R * (s / R) : ℝ) : AddCircle (2 * π * R)) = (s : AddCircle (2 * π * R)) := by
      congr 1; field_simp [hR.ne']
    calc c * ⨅ θ : ℝ, F θ
        ≤ c * F (s / R) := mul_le_mul_of_nonneg_left (ciInf_le hbdd (s / R)) hc_pos.le
      _ = l2Norm (2 * π * R) (projPm1 u - CircleSobolev.rotate
            (s : AddCircle (2 * π * R)) (circularProfile R 0)) := by
          rw [← l2Norm_sub_rotate_circularProfile R hu (s / R), hs]

end LowModeDistance

/-! ### 2. Phase Optimization Lemma and Optimal Phase -/

section PhaseOptimization

/-- Exact expansion of $\|a - e^{i\theta} c\|^2$ for arbitrary $a, c \in \mathbb{C}^3$ and
$\theta \in \mathbb{R}$, holding globally including degenerate cases $a = 0$ or $c = 0$. -/
theorem norm_sub_exp_mul_sq (a c : E₃) (θ : ℝ) :
    ‖a - Complex.exp ((θ : ℂ) * I) • c‖ ^ 2 =
      (‖a‖ - ‖c‖) ^ 2 +
        2 * (‖a‖ * ‖c‖ - ‖inner ℂ c a‖ * Real.cos (θ - Complex.arg (inner ℂ c a))) := by
  have hexp_norm : ‖Complex.exp ((θ : ℂ) * I) • c‖ = ‖c‖ := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre_inner : (inner ℂ a (Complex.exp ((θ : ℂ) * I) • c)).re =
      ‖inner ℂ c a‖ * Real.cos (θ - Complex.arg (inner ℂ c a)) := by
    have h1 : inner ℂ a (Complex.exp ((θ : ℂ) * I) • c) =
        Complex.exp ((θ : ℂ) * I) * inner ℂ a c := inner_smul_right _ _ _
    have hconj : inner ℂ a c = starRingEnd ℂ (inner ℂ c a) := (inner_conj_symm a c).symm
    have hexp : Complex.exp ((θ : ℂ) * I) = ⟨Real.cos θ, Real.sin θ⟩ := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      refine Complex.ext ?_ ?_
      · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
    rw [h1, hconj, hexp]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    rw [← Complex.norm_mul_cos_arg (inner ℂ c a), ← Complex.norm_mul_sin_arg (inner ℂ c a),
      Real.cos_sub]
    ring
  rw [@norm_sub_sq ℝ, hexp_norm]
  have hreal_in : inner ℝ a (Complex.exp ((θ : ℂ) * I) • c) =
      (inner ℂ a (Complex.exp ((θ : ℂ) * I) • c)).re := rfl
  rw [hreal_in, hre_inner, RCLike.re_to_real]
  ring

/-- Elementary phase optimization lemma (Lemma 2.4):
for any $a, c \in \mathbb{C}^3$, $\theta_0 = \arg(\langle c, a \rangle)$ minimizes
$\theta \mapsto \|a - e^{i\theta} c\|^2$ over $\mathbb{R}$, with minimum value
$(\|a\| - \|c\|)^2 + 2(\|a\|\|c\| - |\langle c, a \rangle|)$. -/
theorem min_norm_sub_exp_mul_sq (a c : E₃) :
    (‖a - Complex.exp ((Complex.arg (inner ℂ c a) : ℂ) * I) • c‖ ^ 2 =
        (‖a‖ - ‖c‖) ^ 2 + 2 * (‖a‖ * ‖c‖ - ‖inner ℂ c a‖)) ∧
      (∀ θ : ℝ,
        ‖a - Complex.exp ((Complex.arg (inner ℂ c a) : ℂ) * I) • c‖ ^ 2 ≤
          ‖a - Complex.exp ((θ : ℂ) * I) • c‖ ^ 2) ∧
      (⨅ θ : ℝ, ‖a - Complex.exp ((θ : ℂ) * I) • c‖ ^ 2) =
        (‖a‖ - ‖c‖) ^ 2 + 2 * (‖a‖ * ‖c‖ - ‖inner ℂ c a‖) := by
  let θ₀ : ℝ := Complex.arg (inner ℂ c a)
  have hat : ‖a - Complex.exp ((θ₀ : ℂ) * I) • c‖ ^ 2 =
      (‖a‖ - ‖c‖) ^ 2 + 2 * (‖a‖ * ‖c‖ - ‖inner ℂ c a‖) := by
    rw [norm_sub_exp_mul_sq, sub_self, Real.cos_zero, mul_one]
  have hmin (θ : ℝ) : ‖a - Complex.exp ((θ₀ : ℂ) * I) • c‖ ^ 2 ≤
      ‖a - Complex.exp ((θ : ℂ) * I) • c‖ ^ 2 := by
    rw [hat, norm_sub_exp_mul_sq]
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (θ - θ₀)) (norm_nonneg (inner ℂ c a))]
  have hinf : (⨅ θ : ℝ, ‖a - Complex.exp ((θ : ℂ) * I) • c‖ ^ 2) =
      (‖a‖ - ‖c‖) ^ 2 + 2 * (‖a‖ * ‖c‖ - ‖inner ℂ c a‖) := by
    rw [← hat]
    exact le_antisymm (ciInf_le ⟨0, by rintro _ ⟨θ, rfl⟩; positivity⟩ θ₀) (le_ciInf hmin)
  exact ⟨hat, hmin, hinf⟩

/-- Unsquared phase optimization corollary: $\theta_0 = \arg(\langle c, a \rangle)$ minimizes
$\theta \mapsto \|a - e^{i\theta} c\|$ over $\mathbb{R}$, and its squared infimum equals
$(\|a\| - \|c\|)^2 + 2(\|a\|\|c\| - |\langle c, a \rangle|)$. -/
theorem min_norm_sub_exp_mul (a c : E₃) :
    (∀ θ : ℝ,
        ‖a - Complex.exp ((Complex.arg (inner ℂ c a) : ℂ) * I) • c‖ ≤
          ‖a - Complex.exp ((θ : ℂ) * I) • c‖) ∧
      (⨅ θ : ℝ, ‖a - Complex.exp ((θ : ℂ) * I) • c‖) ^ 2 =
        (‖a‖ - ‖c‖) ^ 2 + 2 * (‖a‖ * ‖c‖ - ‖inner ℂ c a‖) := by
  obtain ⟨hat, hmin_sq, _⟩ := min_norm_sub_exp_mul_sq a c
  have hmin (θ : ℝ) :
      ‖a - Complex.exp ((Complex.arg (inner ℂ c a) : ℂ) * I) • c‖ ≤
        ‖a - Complex.exp ((θ : ℂ) * I) • c‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (hmin_sq θ)
  have hinf : (⨅ θ : ℝ, ‖a - Complex.exp ((θ : ℂ) * I) • c‖) =
      ‖a - Complex.exp ((Complex.arg (inner ℂ c a) : ℂ) * I) • c‖ :=
    le_antisymm (ciInf_le ⟨0, by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _⟩ _) (le_ciInf hmin)
  exact ⟨hmin, by rw [hinf, hat]⟩

/-- Optimal spatial phase shift $\sigma(u) = R \arg(\hat{u}_1 \cdot \overline{\mathbf{C}_1})$
minimizing the $\pm 1$ orbital distance. -/
noncomputable def optimalPhase (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) : ℝ :=
  R * Complex.arg (inner ℂ (circularVecC1 R) (u.coeff 1))

theorem optimalPhase_def (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) :
    optimalPhase R u = R * Complex.arg (inner ℂ (circularVecC1 R) (u.coeff 1)) := by
  rfl

@[simp] theorem optimalPhase_inclusion {s t : ℝ} (h : t ≤ s) (R : ℝ) (u : CircleSobolev s E₃) :
    optimalPhase R (CircleSobolev.inclusion h u) = optimalPhase R u := by
  simp [optimalPhase]

/-- Optimality of `optimalPhase R u` (Remark 2.5): the shifted
reference profile $\mathbf{x}^R_0(\cdot + \sigma)$ at $\sigma = \mathrm{optimalPhase}(R, u)$
achieves `pm1OrbitalDistL2 R u` and minimizes the $L^2$ distance over $\mathbb{T}_{2\pi R}$. -/
theorem optimalPhase_minimizes_pm1OrbitalDistL2 (R : ℝ) [Fact (0 < 2 * π * R)]
    {u : CircleSobolev 0 E₃} (hu : IsRealPeriodic u) :
    (l2Norm (2 * π * R)
        (projPm1 u - CircleSobolev.rotate ((optimalPhase R u : ℝ) : AddCircle (2 * π * R))
          (circularProfile R 0)) =
        pm1OrbitalDistL2 R u) ∧
      ∀ σ : AddCircle (2 * π * R),
        l2Norm (2 * π * R)
          (projPm1 u - CircleSobolev.rotate ((optimalPhase R u : ℝ) : AddCircle (2 * π * R))
            (circularProfile R 0)) ≤
          l2Norm (2 * π * R) (projPm1 u - CircleSobolev.rotate σ (circularProfile R 0)) := by
  let θ₀ : ℝ := Complex.arg (inner ℂ (circularVecC1 R) (u.coeff 1))
  have hmin := (min_norm_sub_exp_mul (u.coeff 1) (circularVecC1 R)).1
  have hinf_eq : (⨅ θ : ℝ, ‖u.coeff 1 - Complex.exp ((θ : ℂ) * I) • circularVecC1 R‖) =
      ‖u.coeff 1 - Complex.exp ((θ₀ : ℂ) * I) • circularVecC1 R‖ :=
    le_antisymm (ciInf_le ⟨0, by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _⟩ θ₀) (le_ciInf hmin)
  have heq : l2Norm (2 * π * R) (projPm1 u - CircleSobolev.rotate
        ((optimalPhase R u : ℝ) : AddCircle (2 * π * R)) (circularProfile R 0)) =
      pm1OrbitalDistL2 R u := by
    rw [optimalPhase_def, l2Norm_sub_rotate_circularProfile R hu θ₀,
      pm1OrbitalDistL2_eq_const_mul_min_circle R hu, hinf_eq]
  exact ⟨heq, fun σ ↦ heq.symm ▸ pm1OrbitalDistL2_le R u σ⟩

end PhaseOptimization

/-! ### 3. Radial and Angular Errors and Arclength Identity -/

section RadialAngularErrors

/-- Radial first-harmonic amplitude error $\varepsilon_\parallel(u) =
(\|\hat{u}_1\| - \|\mathbf{C}_1\|)^2$. -/
noncomputable def epsParallel (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) : ℝ :=
  (‖u.coeff 1‖ - ‖circularVecC1 R‖) ^ 2

theorem epsParallel_def (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) :
    epsParallel R u = (‖u.coeff 1‖ - ‖circularVecC1 R‖) ^ 2 := by
  rfl

theorem epsParallel_nonneg (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) : 0 ≤ epsParallel R u :=
  sq_nonneg _

@[simp] theorem epsParallel_inclusion {s t : ℝ} (h : t ≤ s) (R : ℝ) (u : CircleSobolev s E₃) :
    epsParallel R (CircleSobolev.inclusion h u) = epsParallel R u := by
  simp [epsParallel]

/-- Angular first-harmonic alignment error $\varepsilon_\perp(u) =
2(\|\hat{u}_1\|\|\mathbf{C}_1\| - |\langle \mathbf{C}_1, \hat{u}_1 \rangle|)$. -/
noncomputable def epsPerp (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) : ℝ :=
  2 * (‖u.coeff 1‖ * ‖circularVecC1 R‖ - ‖inner ℂ (circularVecC1 R) (u.coeff 1)‖)

theorem epsPerp_def (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) :
    epsPerp R u =
      2 * (‖u.coeff 1‖ * ‖circularVecC1 R‖ - ‖inner ℂ (circularVecC1 R) (u.coeff 1)‖) := by
  rfl

theorem epsPerp_nonneg (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) : 0 ≤ epsPerp R u := by
  rw [epsPerp_def]
  have hcs : ‖inner ℂ (circularVecC1 R) (u.coeff 1)‖ ≤ ‖u.coeff 1‖ * ‖circularVecC1 R‖ := by
    rw [mul_comm]; exact norm_inner_le_norm (circularVecC1 R) (u.coeff 1)
  linarith

@[simp] theorem epsPerp_inclusion {s t : ℝ} (h : t ≤ s) (R : ℝ) (u : CircleSobolev s E₃) :
    epsPerp R (CircleSobolev.inclusion h u) = epsPerp R u := by
  simp [epsPerp]

/-- Exact radial/angular decomposition:
$\mathrm{dist}_{\pm 1}(u)^2 = 4\pi R(\varepsilon_\parallel(u) + \varepsilon_\perp(u))$
for real-valued periodic $u \in L^2(\mathbb{T}_{2\pi R})$. -/
theorem pm1OrbitalDistL2_sq_eq (R : ℝ) [hL : Fact (0 < 2 * π * R)] {u : CircleSobolev 0 E₃}
    (hu : IsRealPeriodic u) :
    pm1OrbitalDistL2 R u ^ 2 = (4 * π * R) * (epsParallel R u + epsPerp R u) := by
  have h4piR : 0 ≤ 4 * π * R := by linarith [hL.out]
  rw [pm1OrbitalDistL2_eq_const_mul_min_circle R hu, mul_pow, Real.sq_sqrt h4piR,
    (min_norm_sub_exp_mul (u.coeff 1) (circularVecC1 R)).2, epsParallel_def, epsPerp_def]

/-- Norm squared of the circular first-mode vector `circularVecC1 R`:
$\|\mathbf{C}_1\|^2 = R^2 / 2$. -/
theorem circularVecC1_norm_sq (R : ℝ) : ‖circularVecC1 R‖ ^ 2 = R ^ 2 / 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [circularVecC1_apply, Fin.isValue, Complex.norm_real, norm_neg, Complex.norm_I,
    one_mul, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs, norm_mul]
  ring

/-- Euclidean norm of `circularVecC1 R` for $R \ge 0$: $\|\mathbf{C}_1\| = R / \sqrt{2}$. -/
theorem norm_circularVecC1 (R : ℝ) (hR : 0 ≤ R) : ‖circularVecC1 R‖ = R / Real.sqrt 2 := by
  have hsq : ‖circularVecC1 R‖ ^ 2 = (R / Real.sqrt 2) ^ 2 := by
    rw [circularVecC1_norm_sq, div_pow, Real.sq_sqrt (by norm_num)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma hasSum_arclength_highMode (R : ℝ) [Fact (0 < 2 * π * R)] {s : ℝ}
    (hs : 3 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) hs u) :
    HasSum (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2)
      (2 * ‖circularVecC1 R‖ ^ 2 - 2 * ‖u.coeff 1‖ ^ 2) := by
  have hR : 0 < R := pos_radius_of_fact R
  have hsum := (hasSum_arclength_coeff (2 * π * R) hs harc).mul_left (R ^ 2)
  rw [mul_one] at hsum
  have hsum' :
      HasSum (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖u.coeff n‖ ^ 2) (2 * ‖circularVecC1 R‖ ^ 2) := by
    rw [show 2 * ‖circularVecC1 R‖ ^ 2 = R ^ 2 by rw [circularVecC1_norm_sq]; ring]
    refine hsum.congr_fun fun n ↦ ?_
    have hdiv : 2 * π * (n : ℝ) / (2 * π * R) = (n : ℝ) / R := by
      field_simp [Real.pi_ne_zero, hR.ne']
    rw [hdiv, div_pow]; field_simp [hR.ne']
  let S : Finset ℤ := {-1, 0, 1}
  have hu_m1 : ‖u.coeff (-1)‖ = ‖u.coeff 1‖ := by
    rw [isRealPeriodic_iff_conjVec3.mp hu 1, norm_conjVec3]
  have hS : (∑ n ∈ S, (n : ℝ) ^ 2 * ‖u.coeff n‖ ^ 2) = 2 * ‖u.coeff 1‖ ^ 2 := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]; simp [hu_m1]; ring
  have hfin_sum : HasSum (fun n : ℤ ↦ if n ∈ S then (n : ℝ) ^ 2 * ‖u.coeff n‖ ^ 2 else 0)
      (2 * ‖u.coeff 1‖ ^ 2) :=
    hS ▸ hasSum_sum_of_ne_finset_zero (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim)
  refine (hsum'.sub hfin_sum).congr_fun fun n ↦ ?_
  classical
  simp only [coeff_projHigh, Set.indicator_apply, Set.mem_ofPred_eq, S, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
  · have hnot : ¬ 2 ≤ n.natAbs := by rcases hn with rfl | rfl | rfl <;> norm_num
    simp [hn, hnot]
  · have hge : 2 ≤ n.natAbs := by omega
    simp [hn, hge]

/-- Arclength identity: for real-valued arclength curves $u \in H^s$
($s > 3/2$), $2\|\hat{u}_1\|^2 - 2\|\mathbf{C}_1\|^2 = -\sum_{|n|\ge 2} n^2 \|\hat{u}_n\|^2$. -/
theorem arclength_norm_coeff_one_sq_sub (R : ℝ) [Fact (0 < 2 * π * R)] {s : ℝ} (hs : 3 / 2 < s)
    {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) hs u) :
    2 * ‖u.coeff 1‖ ^ 2 - 2 * ‖circularVecC1 R‖ ^ 2 =
      -∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
  rw [(hasSum_arclength_highMode R hs hu harc).tsum_eq]; ring

private lemma hasSum_hmNorm_two_eq (R : ℝ) [Fact (0 < 2 * π * R)] (v : CircleSobolev 2 E₃) :
    HasSum
      (fun n : ℤ ↦
        (2 * π / R ^ 3) * ((R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * ‖v.coeff n‖ ^ 2))
      (hmNorm (2 * π * R) 2 v ^ 2) := by
  have hR : 0 < R := pos_radius_of_fact R
  refine (hasSum_hmNorm_sq (2 * π * R) 2 v).congr_fun fun n ↦ ?_
  have hdiv : 2 * π * |(n : ℝ)| / (2 * π * R) = |(n : ℝ)| / R := by
    field_simp [Real.pi_ne_zero, hR.ne']
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one,
    hdiv, div_pow]
  have hn2 : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs (n : ℝ)
  have hn4 : |(n : ℝ)| ^ (2 * 2) = (n : ℝ) ^ 4 := by
    rw [show 2 * 2 = 4 by norm_num, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hn2, ← pow_mul]
  rw [hn2, hn4]; field_simp [hR.ne']; ring

private lemma tsum_sq_mul_coeff_projHigh_le_hmNorm (R : ℝ) [Fact (0 < 2 * π * R)]
    (v : CircleSobolev 2 E₃) :
    ∑' n : ℤ, (n : ℝ) ^ 2 * ‖v.coeff n‖ ^ 2 ≤
      (R / (2 * π)) * hmNorm (2 * π * R) 2 v ^ 2 := by
  have hR : 0 < R := pos_radius_of_fact R
  have hpt (n : ℤ) : (n : ℝ) ^ 2 * ‖v.coeff n‖ ^ 2 ≤
      (R / (2 * π)) * ((2 * π / R ^ 3) *
        ((R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * ‖v.coeff n‖ ^ 2)) := by
    have hpoly : (n : ℝ) ^ 2 ≤ R ^ 2 + (n : ℝ) ^ 2 + (n : ℝ) ^ 4 / R ^ 2 := by
      have h1 : 0 ≤ R ^ 2 := sq_nonneg R
      have h2 : 0 ≤ (n : ℝ) ^ 4 / R ^ 2 := by positivity
      linarith
    have heq : (R / (2 * π)) * ((2 * π / R ^ 3) *
          ((R ^ 4 + R ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * ‖v.coeff n‖ ^ 2)) =
        (R ^ 2 + (n : ℝ) ^ 2 + (n : ℝ) ^ 4 / R ^ 2) * ‖v.coeff n‖ ^ 2 := by
      field_simp [Real.pi_ne_zero, hR.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
  have hsum_hm := (hasSum_hmNorm_two_eq R v).mul_left (R / (2 * π))
  have hsumm : Summable fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖v.coeff n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hsum_hm.summable
  exact hsumm.hasSum.tsum_eq ▸ hasSum_le hpt hsumm.hasSum hsum_hm

private lemma norm_coeff_one_le_circularVecC1_of_arclength (R : ℝ) [Fact (0 < 2 * π * R)]
    {u : CircleSobolev 2 E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) u) :
    ‖u.coeff 1‖ ≤ ‖circularVecC1 R‖ ∧
      ‖circularVecC1 R‖ ^ 2 - ‖u.coeff 1‖ ^ 2 =
        (1 / 2 : ℝ) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
  have hsum := hasSum_arclength_highMode R (by norm_num : (3 / 2 : ℝ) < 2) hu harc
  have htsum_nn : 0 ≤ ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have hdiff : ‖circularVecC1 R‖ ^ 2 - ‖u.coeff 1‖ ^ 2 =
      (1 / 2 : ℝ) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
    linarith [hsum.tsum_eq]
  have hsq : ‖u.coeff 1‖ ^ 2 ≤ ‖circularVecC1 R‖ ^ 2 := by linarith
  exact ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq, hdiff⟩

/-- Mode-1 norm deviation bound from arclength:
$|\|\hat{u}_1\| - \|\mathbf{C}_1\|| \le
\frac{1}{2\sqrt{2}\pi}\|\mathcal{P}_{|n|\ge 2} u\|_{H^2}^2$
for real-valued arclength curves $u \in H^2(\mathbb{T}_{2\pi R})$. -/
theorem abs_norm_coeff_one_sub_le_of_arclength (R : ℝ) [Fact (0 < 2 * π * R)]
    {u : CircleSobolev 2 E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) u) :
    |‖u.coeff 1‖ - ‖circularVecC1 R‖| ≤
      (1 / (2 * Real.sqrt 2 * π)) * hmNorm (2 * π * R) 2 (projHigh 2 u) ^ 2 := by
  have hR : 0 < R := pos_radius_of_fact R
  obtain ⟨hle_c1, hsq_diff⟩ := norm_coeff_one_le_circularVecC1_of_arclength R hu harc
  have hfac : |‖u.coeff 1‖ - ‖circularVecC1 R‖| * (‖circularVecC1 R‖ + ‖u.coeff 1‖) =
      (1 / 2 : ℝ) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hle_c1), ← hsq_diff]; ring
  have hdenom : R / Real.sqrt 2 ≤ ‖circularVecC1 R‖ + ‖u.coeff 1‖ := by
    rw [← norm_circularVecC1 R hR.le]; linarith [norm_nonneg (u.coeff 1)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < R / Real.sqrt 2)
  calc |‖u.coeff 1‖ - ‖circularVecC1 R‖| * (R / Real.sqrt 2)
      ≤ |‖u.coeff 1‖ - ‖circularVecC1 R‖| * (‖circularVecC1 R‖ + ‖u.coeff 1‖) :=
        mul_le_mul_of_nonneg_left hdenom (abs_nonneg _)
    _ = (1 / 2 : ℝ) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := hfac
    _ ≤ (1 / 2 : ℝ) * ((R / (2 * π)) * hmNorm (2 * π * R) 2 (projHigh 2 u) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (tsum_sq_mul_coeff_projHigh_le_hmNorm R (projHigh 2 u)) (by norm_num)
    _ = ((1 / (2 * Real.sqrt 2 * π)) * hmNorm (2 * π * R) 2 (projHigh 2 u) ^ 2) *
          (R / Real.sqrt 2) := by
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [hR.ne', Real.pi_ne_zero]; nlinarith [hs2]

/-- Radial error bound from arclength:
$\varepsilon_\parallel(u) \le \frac{R}{4\pi} \|\mathcal{P}_{|n|\ge 2} u\|_{H^2}^2$
for real-valued arclength curves $u \in H^2(\mathbb{T}_{2\pi R})$. -/
theorem epsParallel_le_of_arclength (R : ℝ) [Fact (0 < 2 * π * R)] {u : CircleSobolev 2 E₃}
    (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) u) :
    epsParallel R u ≤ (R / (4 * π)) * hmNorm (2 * π * R) 2 (projHigh 2 u) ^ 2 := by
  obtain ⟨hle_c1, hsq_diff⟩ := norm_coeff_one_le_circularVecC1_of_arclength R hu harc
  have heps : epsParallel R u ≤ ‖circularVecC1 R‖ ^ 2 - ‖u.coeff 1‖ ^ 2 := by
    rw [epsParallel_def]; nlinarith [norm_nonneg (u.coeff 1), hle_c1]
  calc epsParallel R u
      ≤ (1 / 2 : ℝ) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 :=
        heps.trans_eq hsq_diff
    _ ≤ (1 / 2 : ℝ) * ((R / (2 * π)) * hmNorm (2 * π * R) 2 (projHigh 2 u) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (tsum_sq_mul_coeff_projHigh_le_hmNorm R (projHigh 2 u)) (by norm_num)
    _ = (R / (4 * π)) * hmNorm (2 * π * R) 2 (projHigh 2 u) ^ 2 := by ring

end RadialAngularErrors

/-! ### 4. Orthogonal Basis $\{\mathbf{C}_1, \overline{\mathbf{C}_1}, \mathbf{e}_3\}$
and Fluid Impulse -/

section OrthogonalMode1Basis

/-- Cross product $\mathbf{C}_1 \times \overline{\mathbf{C}_1} = i|\mathbf{C}_1|^2\mathbf{e}_3$. -/
theorem crossC3_circularVecC1_conjVec3 (R : ℝ) :
    crossC3 (circularVecC1 R) (conjVec3 (circularVecC1 R)) =
      (I * ((R ^ 2 / 2 : ℝ) : ℂ)) • e3CBasis 2 := by
  ext i; fin_cases i
  · simp [cross_apply]
  · simp [cross_apply]
  · simp [cross_apply, map_ofNat]; ring

/-- Cross product $\mathbf{C}_1 \times \mathbf{e}_3 = -i \mathbf{C}_1$. -/
theorem crossC3_circularVecC1_e3CBasis_two (R : ℝ) :
    crossC3 (circularVecC1 R) (e3CBasis 2) = (-I) • circularVecC1 R := by
  ext i; fin_cases i
  · simp [cross_apply]
  · simp [cross_apply]; ring_nf; rw [Complex.I_sq]; ring
  · simp [cross_apply]

/-- Cross product $\overline{\mathbf{C}_1} \times \mathbf{e}_3 = i \overline{\mathbf{C}_1}$. -/
theorem crossC3_conjVec3_circularVecC1_e3CBasis_two (R : ℝ) :
    crossC3 (conjVec3 (circularVecC1 R)) (e3CBasis 2) = I • conjVec3 (circularVecC1 R) := by
  ext i; fin_cases i
  · simp [cross_apply]
  · simp [cross_apply, map_ofNat]; ring_nf; rw [Complex.I_sq]; ring
  · simp [cross_apply]

/-- First coordinate $\lambda(u) \in \mathbb{C}$ of $\hat{u}_1$ in the orthogonal basis
$\{\mathbf{C}_1, \overline{\mathbf{C}_1}, \|\mathbf{C}_1\|\mathbf{e}_3\}$. -/
noncomputable def mode1Lambda (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) : ℂ :=
  inner ℂ (circularVecC1 R) (u.coeff 1) / ((R ^ 2 / 2 : ℝ) : ℂ)

theorem mode1Lambda_def (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) :
    mode1Lambda R u = inner ℂ (circularVecC1 R) (u.coeff 1) / ((R ^ 2 / 2 : ℝ) : ℂ) := by
  rfl

@[simp] theorem mode1Lambda_inclusion {s t : ℝ} (h : t ≤ s) (R : ℝ) (u : CircleSobolev s E₃) :
    mode1Lambda R (CircleSobolev.inclusion h u) = mode1Lambda R u := by
  simp [mode1Lambda]

@[simp] theorem mode1Lambda_sub (R : ℝ) {s : ℝ} (u v : CircleSobolev s E₃) :
    mode1Lambda R (u - v) = mode1Lambda R u - mode1Lambda R v := by
  simp [mode1Lambda, inner_sub_right, sub_div]

@[simp] theorem mode1Lambda_circularProfile {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    mode1Lambda R (circularProfile R s) = 1 := by
  rw [mode1Lambda_def, coeff_circularProfile, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    inner_self_eq_norm_sq_to_K, div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (by positivity))]
  norm_cast
  rw [circularVecC1_norm_sq]; rfl

/-- Second coordinate $\mu(u) \in \mathbb{C}$ of $\hat{u}_1$ in the orthogonal basis
$\{\mathbf{C}_1, \overline{\mathbf{C}_1}, \|\mathbf{C}_1\|\mathbf{e}_3\}$. -/
noncomputable def mode1Mu (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) : ℂ :=
  inner ℂ (conjVec3 (circularVecC1 R)) (u.coeff 1) / ((R ^ 2 / 2 : ℝ) : ℂ)

theorem mode1Mu_def (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) :
    mode1Mu R u = inner ℂ (conjVec3 (circularVecC1 R)) (u.coeff 1) / ((R ^ 2 / 2 : ℝ) : ℂ) := by
  rfl

@[simp] theorem mode1Mu_inclusion {s t : ℝ} (h : t ≤ s) (R : ℝ) (u : CircleSobolev s E₃) :
    mode1Mu R (CircleSobolev.inclusion h u) = mode1Mu R u := by
  simp [mode1Mu]

@[simp] theorem mode1Mu_sub (R : ℝ) {s : ℝ} (u v : CircleSobolev s E₃) :
    mode1Mu R (u - v) = mode1Mu R u - mode1Mu R v := by
  simp [mode1Mu, inner_sub_right, sub_div]

@[simp] theorem mode1Mu_circularProfile (R s : ℝ) :
    mode1Mu R (circularProfile R s) = 0 := by
  rw [mode1Mu_def, coeff_circularProfile, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hin : inner ℂ (conjVec3 (circularVecC1 R)) (circularVecC1 R) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [circularVecC1_apply]
    ring_nf; simp [Complex.I_sq]
  rw [hin, zero_div]

/-- Third coordinate $\nu(u) \in \mathbb{C}$ of $\hat{u}_1$ in the orthogonal basis
$\{\mathbf{C}_1, \overline{\mathbf{C}_1}, \|\mathbf{C}_1\|\mathbf{e}_3\}$. -/
noncomputable def mode1Nu (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) : ℂ :=
  inner ℂ (e3CBasis 2) (u.coeff 1) / (‖circularVecC1 R‖ : ℂ)

theorem mode1Nu_def (R : ℝ) {s : ℝ} (u : CircleSobolev s E₃) :
    mode1Nu R u = inner ℂ (e3CBasis 2) (u.coeff 1) / (‖circularVecC1 R‖ : ℂ) := by
  rfl

@[simp] theorem mode1Nu_inclusion {s t : ℝ} (h : t ≤ s) (R : ℝ) (u : CircleSobolev s E₃) :
    mode1Nu R (CircleSobolev.inclusion h u) = mode1Nu R u := by
  simp [mode1Nu]

@[simp] theorem mode1Nu_sub (R : ℝ) {s : ℝ} (u v : CircleSobolev s E₃) :
    mode1Nu R (u - v) = mode1Nu R u - mode1Nu R v := by
  simp [mode1Nu, inner_sub_right, sub_div]

@[simp] theorem mode1Nu_circularProfile (R s : ℝ) :
    mode1Nu R (circularProfile R s) = 0 := by
  rw [mode1Nu_def, coeff_circularProfile, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hin : inner ℂ (e3CBasis 2) (circularVecC1 R) = 0 := by simp [PiLp.inner_apply]
  rw [hin, zero_div]

private lemma mode1Lambda_eq_coord {R : ℝ} (hR : R ≠ 0) {s : ℝ} (u : CircleSobolev s E₃) :
    mode1Lambda R u = (u.coeff 1 0 + I * u.coeff 1 1) / (R : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  rw [mode1Lambda_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp [circularVecC1_apply, map_ofNat]; field_simp [hRc]

private lemma mode1Mu_eq_coord {R : ℝ} (hR : R ≠ 0) {s : ℝ} (u : CircleSobolev s E₃) :
    mode1Mu R u = (u.coeff 1 0 - I * u.coeff 1 1) / (R : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  rw [mode1Mu_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp [circularVecC1_apply, map_ofNat]; field_simp [hRc]; ring

private lemma mode1Nu_eq_coord {s : ℝ} (R : ℝ) (u : CircleSobolev s E₃) :
    mode1Nu R u = u.coeff 1 2 / (‖circularVecC1 R‖ : ℂ) := by
  rw [mode1Nu_def, PiLp.inner_apply, Fin.sum_univ_three]; simp

private lemma norm_circularVecC1_ne_zero {R : ℝ} (hR : R ≠ 0) : ‖circularVecC1 R‖ ≠ 0 := by
  intro h0
  have hsq : R ^ 2 / 2 = 0 := by rw [← circularVecC1_norm_sq R, h0, zero_pow two_ne_zero]
  exact hR (sq_eq_zero_iff.mp (by linarith))

/-- Orthogonal basis expansion:
$\hat{u}_1 = \lambda(u) \mathbf{C}_1 + \mu(u) \overline{\mathbf{C}_1} +
\nu(u) \|\mathbf{C}_1\| \mathbf{e}_3$. -/
theorem coeff_one_eq_basis_expansion {R : ℝ} (hR : R ≠ 0) {s : ℝ} (u : CircleSobolev s E₃) :
    u.coeff 1 =
      mode1Lambda R u • circularVecC1 R +
        mode1Mu R u • conjVec3 (circularVecC1 R) +
        mode1Nu R u • (‖circularVecC1 R‖ • e3CBasis 2) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hnC1c : (‖circularVecC1 R‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_circularVecC1_ne_zero hR)
  ext i; fin_cases i
  · simp [mode1Lambda_eq_coord hR u, mode1Mu_eq_coord hR u, map_ofNat]
    field_simp [hRc]; ring
  · simp [mode1Lambda_eq_coord hR u, mode1Mu_eq_coord hR u, map_ofNat]
    field_simp [hRc]; ring_nf; simp [Complex.I_sq]
  · simp [mode1Nu_eq_coord R u, div_mul_cancel₀ _ hnC1c]

/-- Parseval identity in the orthogonal mode-1 basis:
$\|\hat{u}_1\|^2 = \|\mathbf{C}_1\|^2(|\lambda(u)|^2 + |\mu(u)|^2 + |\nu(u)|^2)$. -/
theorem norm_coeff_one_sq_eq {R : ℝ} (hR : R ≠ 0) {s : ℝ} (u : CircleSobolev s E₃) :
    ‖u.coeff 1‖ ^ 2 =
      ‖circularVecC1 R‖ ^ 2 *
        (‖mode1Lambda R u‖ ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) := by
  rw [mode1Lambda_eq_coord hR u, mode1Mu_eq_coord hR u, mode1Nu_eq_coord R u,
    norm_div, norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (norm_nonneg _), div_pow, div_pow, div_pow, sq_abs,
    circularVecC1_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub]
  field_simp [hR]; ring

/-- Explicit formula for the $\pm 1$ fluid impulse:
$\mathbf{P}[\mathcal{P}_{\pm 1} u] = 2\pi\,\mathrm{Im}(\hat{u}_1 \times \overline{\hat{u}_1})$. -/
theorem fluidImpulse_projPm1_eq_imE3 (R : ℝ) [Fact (0 < 2 * π * R)] {u : CircleSobolev 1 E₃}
    (hu : IsRealPeriodic u) :
    fluidImpulse (2 * π * R) (projPm1 u) =
      (2 * π) • imE3 (crossC3 (u.coeff 1) (conjVec3 (u.coeff 1))) := by
  have hsum := hasSum_fluidImpulseC (2 * π * R) (projPm1 u)
  have hfin : ∀ n : ℤ, n ∉ ({-1, 1} : Finset ℤ) →
      (π * I * n : ℂ) • crossC3 ((projPm1 u).coeff (-n)) ((projPm1 u).coeff n) = 0 :=
    fun n hn ↦ by simp [coeff_projPm1_eq_zero_of_not_mem u hn]
  have hu_m1 : u.coeff (-1) = conjVec3 (u.coeff 1) := isRealPeriodic_iff_conjVec3.mp hu 1
  have hC : fluidImpulseC (2 * π * R) (projPm1 u) =
      (-2 * π * I : ℂ) • crossC3 (u.coeff 1) (conjVec3 (u.coeff 1)) := by
    rw [← hsum.tsum_eq, tsum_eq_sum hfin, Finset.sum_pair (by norm_num), neg_neg,
      coeff_projPm1_neg_one, coeff_projPm1_one, hu_m1,
      crossC3_anticomm (conjVec3 (u.coeff 1)) (u.coeff 1)]
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, smul_neg, neg_smul]
    rw [← neg_add, ← two_smul ℂ]; module
  rw [fluidImpulse_def, hC]; ext i
  simp only [reE3_apply, PiLp.smul_apply, smul_eq_mul, imE3_apply, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
  ring

/-- Third component of the $\pm 1$ fluid impulse in the orthogonal mode-1 basis:
$\mathbf{P}[\mathcal{P}_{\pm 1} u] \cdot \mathbf{e}_3 =
\pi R^2 (|\lambda(u)|^2 - |\mu(u)|^2)$. -/
theorem fluidImpulse_projPm1_inner_e3_eq (R : ℝ) [Fact (0 < 2 * π * R)] {u : CircleSobolev 1 E₃}
    (hu : IsRealPeriodic u) :
    inner ℝ (fluidImpulse (2 * π * R) (projPm1 u)) (e3Basis 2) =
      π * R ^ 2 * (‖mode1Lambda R u‖ ^ 2 - ‖mode1Mu R u‖ ^ 2) := by
  have hR : 0 < R := pos_radius_of_fact R
  have h01 : u.coeff 1 0 = (mode1Lambda R u + mode1Mu R u) * ((R / 2 : ℝ) : ℂ) ∧
      u.coeff 1 1 = (-I * mode1Lambda R u + I * mode1Mu R u) * ((R / 2 : ℝ) : ℂ) := by
    have hbasis := coeff_one_eq_basis_expansion hR.ne' u
    have hc0 := congrArg (fun v : E₃ ↦ v 0) hbasis
    have hc1 := congrArg (fun v : E₃ ↦ v 1) hbasis
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circularVecC1_apply, conjVec3_apply,
      e3CBasis_apply, Fin.isValue, Fin.reduceEq, ite_false, smul_zero, mul_zero, add_zero,
      map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] at hc0 hc1
    exact ⟨by push_cast at hc0 ⊢; linear_combination hc0,
      by push_cast at hc1 ⊢; linear_combination hc1⟩
  have hcross2 : (crossC3 (u.coeff 1) (conjVec3 (u.coeff 1))) 2 =
      I * (((R ^ 2 / 2) * (‖mode1Lambda R u‖ ^ 2 - ‖mode1Mu R u‖ ^ 2) : ℝ) : ℂ) := by
    simp only [crossC3_apply, cross_apply, Fin.isValue, conjVec3_apply, h01.1, h01.2,
      map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal]
    have hll : mode1Lambda R u * starRingEnd ℂ (mode1Lambda R u) =
        (‖mode1Lambda R u‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hmm : mode1Mu R u * starRingEnd ℂ (mode1Mu R u) = (‖mode1Mu R u‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast
    linear_combination (I * (R : ℂ) ^ 2 / 2) * (hll - hmm)
  have him : (imE3 (crossC3 (u.coeff 1) (conjVec3 (u.coeff 1)))) 2 =
      (R ^ 2 / 2) * (‖mode1Lambda R u‖ ^ 2 - ‖mode1Mu R u‖ ^ 2) := by
    rw [imE3_apply, hcross2, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [fluidImpulse_projPm1_eq_imE3 R hu, PiLp.inner_apply, Fin.sum_univ_three]
  simp [e3Basis_apply, him]
  ring

end OrthogonalMode1Basis

/-! ### 5. Global Impulse-Based $\pm 1$ Stability and $\boldsymbol{\psi}$ Norm Identity -/

section GlobalLowModeStability

/-- Exact representation of the squared first-harmonic $L^2(\mathbb{T}_{2\pi R})$ orbital
distance in the orthogonal mode-1 basis:
$\mathrm{dist}_{\pm 1}(u)^2 = 2\pi R^3\big((1 - |\lambda(u)|)^2 + |\mu(u)|^2 + |\nu(u)|^2\big)$.
-/
theorem pm1OrbitalDistL2_sq_eq_basis (R : ℝ) [Fact (0 < 2 * π * R)] {u : CircleSobolev 0 E₃}
    (hu : IsRealPeriodic u) :
    pm1OrbitalDistL2 R u ^ 2 =
      (2 * π * R ^ 3) *
        ((1 - ‖mode1Lambda R u‖) ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) := by
  have hR : 0 < R := pos_radius_of_fact R
  have hin : ‖inner ℂ (circularVecC1 R) (u.coeff 1)‖ = (R ^ 2 / 2) * ‖mode1Lambda R u‖ := by
    have hpos : (0 : ℝ) < R ^ 2 / 2 := by positivity
    rw [mode1Lambda_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    field_simp [hpos.ne']
  rw [pm1OrbitalDistL2_sq_eq R hu, epsParallel_def, epsPerp_def]
  have hsum : (‖u.coeff 1‖ - ‖circularVecC1 R‖) ^ 2 +
      2 * (‖u.coeff 1‖ * ‖circularVecC1 R‖ - ‖inner ℂ (circularVecC1 R) (u.coeff 1)‖) =
      ‖u.coeff 1‖ ^ 2 + ‖circularVecC1 R‖ ^ 2 - 2 * ‖inner ℂ (circularVecC1 R) (u.coeff 1)‖ := by
    ring
  rw [hsum, norm_coeff_one_sq_eq hR.ne' u, circularVecC1_norm_sq, hin]
  ring

/-- Arclength conservation identity in the orthogonal mode-1 basis:
$R^2 = R^2(|\lambda(u)|^2 + |\mu(u)|^2 + |\nu(u)|^2) + \sum_{|n|\ge 2} n^2 \|\hat{u}_n\|^2$. -/
theorem arclength_mode1_basis_eq (R : ℝ) [Fact (0 < 2 * π * R)] {s : ℝ} (hs : 3 / 2 < s)
    {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) hs u) :
    R ^ 2 =
      R ^ 2 * (‖mode1Lambda R u‖ ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) +
        ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
  have hR : 0 < R := pos_radius_of_fact R
  have htsum := (hasSum_arclength_highMode R hs hu harc).tsum_eq
  rw [norm_coeff_one_sq_eq hR.ne' u, circularVecC1_norm_sq] at htsum
  linarith

/-- For any real-valued unit-speed periodic curve $u \in H^s(\mathbb{T}_{2\pi R})$ ($s > 3/2$),
the first-harmonic coordinate satisfies $|\lambda(u)| \le 1$. -/
theorem norm_mode1Lambda_le_one_of_arclength (R : ℝ) [Fact (0 < 2 * π * R)] {s : ℝ}
    (hs : 3 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) hs u) :
    ‖mode1Lambda R u‖ ≤ 1 := by
  have hR : 0 < R := pos_radius_of_fact R
  have harc_eq := arclength_mode1_basis_eq R hs hu harc
  have htsum_nn : 0 ≤ ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have hsq : ‖mode1Lambda R u‖ ^ 2 ≤ 1 ^ 2 := by
    have hmul : R ^ 2 * ‖mode1Lambda R u‖ ^ 2 ≤ R ^ 2 * 1 := by
      nlinarith [sq_pos_of_pos hR, sq_nonneg ‖mode1Mu R u‖, sq_nonneg ‖mode1Nu R u‖]
    nlinarith [sq_pos_of_pos hR]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp hsq

/-- High-frequency fluid impulse bound using $|n| \le n^2 / 2$ for $|n| \ge 2$:
$|\mathbf{P}[\mathcal{P}_{|n|\ge 2} u]| \le \frac{\pi}{2}\sum_{|n|\ge 2} n^2 \|\hat{u}_n\|^2$. -/
theorem norm_fluidImpulse_projHigh_two_le (R : ℝ) [Fact (0 < 2 * π * R)] {s : ℝ}
    (hs : 3 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) hs u) :
    ‖fluidImpulse (2 * π * R)
        (projHigh 2 (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u))‖ ≤
      (π / 2) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
  let v : CircleSobolev 1 E₃ :=
    projHigh 2 (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u)
  let f : ℤ → E₃ := fun n ↦ (π * I * (n : ℂ)) • crossC3 (v.coeff (-n)) (v.coeff n)
  let g : ℤ → ℝ := fun n ↦ (π / 2) * ((n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2)
  have hf : HasSum f (fluidImpulseC (2 * π * R) v) := hasSum_fluidImpulseC (2 * π * R) v
  have hg_sum := (hasSum_arclength_highMode R hs hu harc).mul_left (π / 2)
  have hle (n : ℤ) : ‖f n‖ ≤ g n := by
    by_cases hn : 2 ≤ n.natAbs
    · have hvn : v.coeff n = u.coeff n := by simp [v, hn]
      have hvm : v.coeff (-n) = conjVec3 (u.coeff n) := by
        have hnm : 2 ≤ (-n).natAbs := by simpa using hn
        simp only [v, coeff_projHigh, Set.indicator_apply, Set.mem_ofPred_eq, coeff_inclusion,
          hnm, ↓reduceIte]
        exact isRealPeriodic_iff_conjVec3.mp hu n
      have hpu : (projHigh 2 u).coeff n = u.coeff n := by simp [hn]
      have habs_ge : (2 : ℝ) ≤ |(n : ℝ)| := by
        rcases (by omega : n ≤ -2 ∨ 2 ≤ n) with hn2 | hp2
        · have hnr : (n : ℝ) ≤ -2 := by exact_mod_cast hn2
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp2
          rw [abs_of_nonneg (by linarith)]; linarith
      have hcoeff_norm : ‖(π * I * (n : ℂ))‖ = π * |(n : ℝ)| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_intCast,
          Real.norm_of_nonneg Real.pi_pos.le, mul_one]
      have hcross : ‖crossC3 (v.coeff (-n)) (v.coeff n)‖ ≤ ‖u.coeff n‖ ^ 2 := by
        rw [hvm, hvn]
        calc ‖crossC3 (conjVec3 (u.coeff n)) (u.coeff n)‖
            ≤ ‖conjVec3 (u.coeff n)‖ * ‖u.coeff n‖ := norm_crossC3_le _ _
          _ = ‖u.coeff n‖ ^ 2 := by rw [norm_conjVec3, sq]
      have h2n : π * |(n : ℝ)| ≤ (π / 2) * (n : ℝ) ^ 2 := by
        rw [← sq_abs (n : ℝ)]
        have hstep : |(n : ℝ)| ≤ |(n : ℝ)| ^ 2 / 2 := by
          nlinarith [habs_ge, abs_nonneg (n : ℝ)]
        nlinarith [Real.pi_pos, hstep]
      calc ‖f n‖
          = (π * |(n : ℝ)|) * ‖crossC3 (v.coeff (-n)) (v.coeff n)‖ := by
              dsimp [f]; rw [norm_smul, hcoeff_norm]
        _ ≤ (π * |(n : ℝ)|) * ‖u.coeff n‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hcross (by positivity)
        _ ≤ ((π / 2) * (n : ℝ) ^ 2) * ‖u.coeff n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h2n (sq_nonneg _)
        _ = g n := by dsimp [g]; rw [hpu]; ring
    · have hvn : v.coeff n = 0 := by simp [v, hn]
      have hfn : f n = 0 := by simp [f, hvn]
      rw [hfn, norm_zero]
      dsimp [g]
      positivity
  have hnorm_sum : Summable fun n : ℤ ↦ ‖f n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hg_sum.summable
  calc ‖fluidImpulse (2 * π * R) v‖
      ≤ ‖fluidImpulseC (2 * π * R) v‖ := norm_reE3_le _
    _ = ‖∑' n : ℤ, f n‖ := by rw [hf.tsum_eq]
    _ ≤ ∑' n : ℤ, ‖f n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℤ, g n := hnorm_sum.tsum_le_tsum hle hg_sum.summable
    _ = (π / 2) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
        dsimp [g]; rw [tsum_mul_left]

/-- Global impulse-conservation lower bound: for any real-valued unit-speed periodic curve
$u \in H^s(\mathbb{T}_{2\pi R})$ ($s > 3/2$),
$\pi R^2(2|\mu(u)|^2 + |\nu(u)|^2) + \frac{\pi}{2}\sum_{|n|\ge 2} n^2 \|\hat{u}_n\|^2 \le
\mathbf{e}_3 \cdot (\pi R^2 \mathbf{e}_3 - \mathbf{P}[u])$. -/
theorem fluidImpulse_e3_sub_ge_of_arclength (R : ℝ) [Fact (0 < 2 * π * R)] {s : ℝ}
    (hs : 3 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) hs u) :
    π * R ^ 2 * (2 * ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) +
        (π / 2) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 ≤
      inner ℝ (e3Basis 2)
        ((π * R ^ 2) • e3Basis 2 -
          fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u)) := by
  let u1 : CircleSobolev 1 E₃ := CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u
  have harc_eq := arclength_mode1_basis_eq R hs hu harc
  have hdecomp := fluidImpulse_eq_projPm1_add_projHigh (2 * π * R) u1
  have hpm1 : inner ℝ (fluidImpulse (2 * π * R) (projPm1 u1)) (e3Basis 2) =
      π * R ^ 2 * (‖mode1Lambda R u‖ ^ 2 - ‖mode1Mu R u‖ ^ 2) := by
    rw [fluidImpulse_projPm1_inner_e3_eq R (hu.inclusion _)]
    simp only [mode1Lambda_inclusion, mode1Mu_inclusion]
  have hhi_inner :
      inner ℝ (e3Basis 2) (fluidImpulse (2 * π * R) (projHigh 2 u1)) ≤
        (π / 2) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
    calc inner ℝ (e3Basis 2) (fluidImpulse (2 * π * R) (projHigh 2 u1))
        ≤ ‖e3Basis 2‖ * ‖fluidImpulse (2 * π * R) (projHigh 2 u1)‖ := real_inner_le_norm _ _
      _ = ‖fluidImpulse (2 * π * R) (projHigh 2 u1)‖ := by rw [norm_e3Basis, one_mul]
      _ ≤ (π / 2) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 :=
          norm_fluidImpulse_projHigh_two_le R hs hu harc
  have hin :
      inner ℝ (e3Basis 2) ((π * R ^ 2) • e3Basis 2 - fluidImpulse (2 * π * R) u1) =
        π * R ^ 2 - inner ℝ (fluidImpulse (2 * π * R) (projPm1 u1)) (e3Basis 2) -
          inner ℝ (e3Basis 2) (fluidImpulse (2 * π * R) (projHigh 2 u1)) := by
    rw [hdecomp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_e3Basis,
      one_pow, mul_one, inner_add_right, real_inner_comm (fluidImpulse (2 * π * R) (projPm1 u1))]
    ring
  rw [hin, hpm1]
  nlinarith [Real.pi_pos, harc_eq, hhi_inner]

/-- Global mode-1 basis bound without smallness assumptions: for any real-valued unit-speed
periodic curve $u \in H^s(\mathbb{T}_{2\pi R})$ ($s > 3/2$),
$\frac{R^2}{2}\big((1 - |\lambda(u)|)^2 + |\mu(u)|^2 + |\nu(u)|^2\big) \le
\frac{1}{\pi} |\mathbf{P}[u] - \pi R^2 \mathbf{e}_3|$. -/
theorem mode1_basis_sq_le_fluidImpulse (R : ℝ) [Fact (0 < 2 * π * R)] {s : ℝ}
    (hs : 3 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) hs u) :
    (R ^ 2 / 2) * ((1 - ‖mode1Lambda R u‖) ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) ≤
      (1 / π) *
        ‖fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u) -
          (π * R ^ 2) • e3Basis 2‖ := by
  let u1 : CircleSobolev 1 E₃ := CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u
  have hlam_le : ‖mode1Lambda R u‖ ≤ 1 := norm_mode1Lambda_le_one_of_arclength R hs hu harc
  have hsq_le : (1 - ‖mode1Lambda R u‖) ^ 2 ≤ 1 - ‖mode1Lambda R u‖ ^ 2 := by
    nlinarith [norm_nonneg (mode1Lambda R u)]
  have harc_eq := arclength_mode1_basis_eq R hs hu harc
  have himp_ge := fluidImpulse_e3_sub_ge_of_arclength R hs hu harc
  have hcs :
      inner ℝ (e3Basis 2) ((π * R ^ 2) • e3Basis 2 - fluidImpulse (2 * π * R) u1) ≤
        ‖fluidImpulse (2 * π * R) u1 - (π * R ^ 2) • e3Basis 2‖ := by
    calc inner ℝ (e3Basis 2) ((π * R ^ 2) • e3Basis 2 - fluidImpulse (2 * π * R) u1)
        ≤ ‖e3Basis 2‖ * ‖(π * R ^ 2) • e3Basis 2 - fluidImpulse (2 * π * R) u1‖ :=
          real_inner_le_norm _ _
      _ = ‖fluidImpulse (2 * π * R) u1 - (π * R ^ 2) • e3Basis 2‖ := by
          rw [norm_e3Basis, one_mul, norm_sub_rev]
  have hpi_le :
      π * ((R ^ 2 / 2) * ((1 - ‖mode1Lambda R u‖) ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2)) ≤
        ‖fluidImpulse (2 * π * R) u1 - (π * R ^ 2) • e3Basis 2‖ := by
    have hstep1 :
        π * ((R ^ 2 / 2) * ((1 - ‖mode1Lambda R u‖) ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2)) ≤
          π * ((R ^ 2 / 2) *
            ((1 - ‖mode1Lambda R u‖ ^ 2) + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2)) := by
      gcongr
    have hstep2 :
        π * ((R ^ 2 / 2) *
            ((1 - ‖mode1Lambda R u‖ ^ 2) + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2)) =
          π * R ^ 2 * (‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) +
            (π / 2) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
      linear_combination (π / 2) * harc_eq
    have hstep3 :
        π * R ^ 2 * (‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) +
            (π / 2) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 ≤
          π * R ^ 2 * (2 * ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) +
            (π / 2) * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖(projHigh 2 u).coeff n‖ ^ 2 := by
      have hmu_nn : 0 ≤ π * R ^ 2 * ‖mode1Mu R u‖ ^ 2 := by positivity
      linarith
    exact hstep1.trans (hstep2 ▸ (hstep3.trans (himp_ge.trans hcs)))
  refine le_of_mul_le_mul_left ?_ Real.pi_pos
  calc π * ((R ^ 2 / 2) *
          ((1 - ‖mode1Lambda R u‖) ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2))
      ≤ ‖fluidImpulse (2 * π * R) u1 - (π * R ^ 2) • e3Basis 2‖ := hpi_le
    _ = π * ((1 / π) * ‖fluidImpulse (2 * π * R) u1 - (π * R ^ 2) • e3Basis 2‖) := by
        field_simp [Real.pi_ne_zero]

/-- Global static bound on the squared first-harmonic $L^2(\mathbb{T}_{2\pi R})$ orbital distance:
for any real-valued unit-speed periodic curve $u \in H^s(\mathbb{T}_{2\pi R})$ ($s > 3/2$),
$\mathrm{dist}_{\pm 1}(u)^2 \le 4 R |\mathbf{P}[u] - \pi R^2 \mathbf{e}_3|$. -/
theorem pm1OrbitalDistL2_sq_le_fluidImpulse (R : ℝ) [Fact (0 < 2 * π * R)] {s : ℝ}
    (hs : 3 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve (2 * π * R) hs u) :
    pm1OrbitalDistL2 R (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u) ^ 2 ≤
      (4 * R) *
        ‖fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u) -
          (π * R ^ 2) • e3Basis 2‖ := by
  have hR : 0 < R := pos_radius_of_fact R
  rw [pm1OrbitalDistL2_sq_eq_basis R (hu.inclusion _), mode1Lambda_inclusion, mode1Mu_inclusion,
    mode1Nu_inclusion]
  have hbd := mode1_basis_sq_le_fluidImpulse R hs hu harc
  calc (2 * π * R ^ 3) *
          ((1 - ‖mode1Lambda R u‖) ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2)
      = (4 * π * R) *
          ((R ^ 2 / 2) *
            ((1 - ‖mode1Lambda R u‖) ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2)) := by
          ring
    _ ≤ (4 * π * R) *
          ((1 / π) *
            ‖fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u) -
              (π * R ^ 2) • e3Basis 2‖) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (4 * R) *
          ‖fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ s) u) -
            (π * R ^ 2) • e3Basis 2‖ := by
          field_simp [Real.pi_ne_zero]

/-- Global-in-time $\pm 1$-mode $L^2(\mathbb{T}_{2\pi R})$ orbital stability without any smallness
assumption: for any unit-speed solution $\mathbf{x}$ of the periodic Localized Induction Equation
and all $t \ge 0$, $\mathrm{dist}_{\pm 1}(\mathbf{x}(t))^2 \le 4 R d_1$. -/
theorem pm1OrbitalDistL2_sq_le (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    pm1OrbitalDistL2 R (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (x t)) ^ 2 ≤
      (4 * R) *
        ‖fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
          (π * R ^ 2) • e3Basis 2‖ := by
  have hbd := pm1OrbitalDistL2_sq_le_fluidImpulse R (by norm_num : (3 / 2 : ℝ) < 4)
    (hsol.isRealPeriodic ht) (solution_arclength_preserved R hsol harc ht)
  rwa [solution_fluidImpulse_conserved R hsol harc ht] at hbd

/-- Global-in-time $\pm 1$-mode $H^2(\mathbb{T}_{2\pi R})$ orbital stability without any smallness
assumption: for any unit-speed solution $\mathbf{x}$ of the periodic Localized Induction Equation
and all $t \ge 0$,
$\mathrm{dist}_{\pm 1, H^2}(\boldsymbol{\psi}(t))^2 \le
4 R \big(1 + R^{-2} + R^{-4}\big) d_1$. -/
theorem pm1OrbitalDistH2_sq_le (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    pm1OrbitalDistH2 R
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (pm1ModePerturb R x t)) ^ 2 ≤
      (∑ j : Fin 3, (1 / R) ^ (2 * j.1)) * (4 * R) *
        ‖fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
          (π * R ^ 2) • e3Basis 2‖ := by
  have hR : 0 < R := pos_radius_of_fact R
  have hsum_nn : 0 ≤ ∑ j : Fin 3, (1 / R) ^ (2 * j.1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [pm1OrbitalDistH2_pm1ModePerturb_eq, mul_pow, Real.sq_sqrt hsum_nn, mul_assoc]
  exact mul_le_mul_of_nonneg_left (pm1OrbitalDistL2_sq_le R hsol harc ht) hsum_nn

/-- Exact $L^2(\mathbb{T}_{2\pi R})$ norm of the $\pm 1$ perturbation component (Lemma 2.6):
$\|\boldsymbol{\psi}(t)\|_{L^2(\mathbb{T}_{2\pi R})} =
\sqrt{2\pi R^3}\sqrt{|\lambda(t) - 1|^2 + |\mu(t)|^2 + |\nu(t)|^2}$. -/
theorem l2Norm_pm1ModePerturb_eq (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {t : ℝ} (hx : IsRealPeriodic (x t)) :
    l2Norm (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (pm1ModePerturb R x t)) =
      Real.sqrt (2 * π * R ^ 3) *
        Real.sqrt (‖mode1Lambda R (x t) - 1‖ ^ 2 + ‖mode1Mu R (x t)‖ ^ 2 +
          ‖mode1Nu R (x t)‖ ^ 2) := by
  have hR : 0 < R := pos_radius_of_fact R
  let φ0 := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (perturbation R x t)
  have hψ_eq := inclusion_pm1ModePerturb (by norm_num : (0 : ℝ) ≤ 4) R x t
  have hφ_m1 : ‖φ0.coeff (-1)‖ = ‖φ0.coeff 1‖ := by
    rw [isRealPeriodic_iff_conjVec3.mp ((isRealPeriodic_perturbation R hx).inclusion _) 1,
      norm_conjVec3]
  have hcev : (circularEvolution R t).coeff 1 = circularVecC1 R := by
    simp [coeff_circularEvolution]
  have hlam_ev : mode1Lambda R (circularEvolution R t) = 1 := by
    rw [mode1Lambda_def, hcev, inner_self_eq_norm_sq_to_K,
      div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (by positivity))]
    norm_cast
    rw [circularVecC1_norm_sq]; rfl
  have hmu_ev : mode1Mu R (circularEvolution R t) = 0 := by
    rw [mode1Mu_def, hcev]
    have hin : inner ℂ (conjVec3 (circularVecC1 R)) (circularVecC1 R) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [circularVecC1_apply]
      ring_nf; simp [Complex.I_sq]
    rw [hin, zero_div]
  have hnu_ev : mode1Nu R (circularEvolution R t) = 0 := by
    rw [mode1Nu_def, hcev, show inner ℂ (e3CBasis 2) (circularVecC1 R) = 0 by
      simp [PiLp.inner_apply], zero_div]
  have hcoeff1 : ‖φ0.coeff 1‖ ^ 2 =
      (R ^ 2 / 2) *
        (‖mode1Lambda R (x t) - 1‖ ^ 2 + ‖mode1Mu R (x t)‖ ^ 2 + ‖mode1Nu R (x t)‖ ^ 2) := by
    rw [coeff_inclusion, norm_coeff_one_sq_eq hR.ne' (perturbation R x t), circularVecC1_norm_sq,
      perturbation_def, mode1Lambda_sub, mode1Mu_sub, mode1Nu_sub, hlam_ev, hmu_ev, hnu_ev,
      sub_zero, sub_zero]
  have hsq : l2Norm (2 * π * R) (projPm1 φ0) ^ 2 =
      (Real.sqrt (2 * π * R ^ 3) *
        Real.sqrt (‖mode1Lambda R (x t) - 1‖ ^ 2 + ‖mode1Mu R (x t)‖ ^ 2 +
          ‖mode1Nu R (x t)‖ ^ 2)) ^ 2 := by
    rw [l2Norm_projPm1_sq (2 * π * R) hL.out.le φ0, hφ_m1, hcoeff1, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * π * R ^ 3), Real.sq_sqrt (by positivity)]
    ring
  rw [hψ_eq]
  exact (sq_eq_sq₀ (l2Norm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq

/-- Exact representation of the angular error in the orthogonal mode-1 basis:
$\varepsilon_\perp(u) = R^2\big(\sqrt{|\lambda(u)|^2 + |\mu(u)|^2 + |\nu(u)|^2} -
|\lambda(u)|\big)$. -/
theorem epsPerp_eq_radius_sq_mul {R : ℝ} (hR : R ≠ 0) {s : ℝ} (u : CircleSobolev s E₃) :
    epsPerp R u =
      R ^ 2 *
        (Real.sqrt (‖mode1Lambda R u‖ ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) -
          ‖mode1Lambda R u‖) := by
  have hin : ‖inner ℂ (circularVecC1 R) (u.coeff 1)‖ = (R ^ 2 / 2) * ‖mode1Lambda R u‖ := by
    have hpos : (0 : ℝ) < R ^ 2 / 2 := by positivity
    rw [mode1Lambda_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    field_simp [hpos.ne']
  have hu1 : ‖u.coeff 1‖ =
      ‖circularVecC1 R‖ *
        Real.sqrt (‖mode1Lambda R u‖ ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2) := by
    have hsq : ‖u.coeff 1‖ ^ 2 =
        (‖circularVecC1 R‖ *
          Real.sqrt (‖mode1Lambda R u‖ ^ 2 + ‖mode1Mu R u‖ ^ 2 + ‖mode1Nu R u‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_coeff_one_sq_eq hR u]
    exact (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp hsq
  rw [epsPerp_def, hu1, hin]; ring_nf; rw [circularVecC1_norm_sq]; ring

end GlobalLowModeStability

end Papers.arxiv_2602_18155

end
