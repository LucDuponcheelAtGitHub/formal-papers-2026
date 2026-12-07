module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Bagnasacco, Daniel Burgarth,
   Vittorio Giovannetti, Kazuya Yuasa, "Fer expansion of driven spins: closed-form recursion and
   no-go theorems for termination", arXiv:2610.27979 (v2), https://arxiv.org/abs/2610.27979.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FerExpansion
public import Papers.arxiv_2610_27979.ClosedFormMap

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Rigidity and No-Go Theorems for $\mathfrak{su}(2)$ Fer Termination

This module formalizes the rigidity and no-go theorems showing that the Fer expansion of a
real-analytic $\mathfrak{su}(2)$-driven spin system cannot terminate or enter a solvable
Rabi-precessing regime beyond first order unless the initial drive already belongs to the
pairwise-commuting family $\mathcal{A}$ (Section II.B and Section IV of Bagnasacco, Burgarth,
Giovannetti, and Yuasa, `arXiv:2610.27979v2`).

## Main declarations

* `Papers.arxiv_2610_27979.InFamilyA` and `Papers.arxiv_2610_27979.OperatorInFamilyA`: the
  class $\mathcal{A}$ of drives whose vectors are collinear at all times
  ($\mathbf{h}(s) \times \mathbf{h}(t) = \mathbf{0}$ for $s \neq t$) or whose Hamiltonians
  pairwise commute ($[H(s), H(t)] = 0$), together with their equivalence under any nontrivial
  Hermitian $\mathfrak{su}(2)$ representation (`operatorInFamilyA_su2Comb_iff`) and immediate
  annihilation under the Fer map (`su2FerMap_eq_zero_of_inFamilyA`, `ferDrive_eq_zero_of_inFamilyA`,
  `ferHamiltonian_su2Comb_eq_zero_of_inFamilyA`).
* `Papers.arxiv_2610_27979.inner_ferPrimitive_deriv_eq_zero_of_inFamilyA`,
  `Papers.arxiv_2610_27979.ferBeta_mul_norm_sq_cross3_eq_zero`,
  `Papers.arxiv_2610_27979.cross3_ferPrimitive_eq_zero_of_inFamilyA`, and
  `Papers.arxiv_2610_27979.inFamilyA_of_cross3_ferPrimitive_eq_zero`: the analytic backward-step
  rigidity chain showing that $\mathcal{F}[\mathbf{h}] \in \mathcal{A}$ forces
  $\beta(\|\mathbf{f}(t)\|)\|\mathbf{f}(t) \times \mathbf{h}(t)\|^2 = 0$, hence
  $\mathbf{f}(t) \times \mathbf{h}(t) \equiv \mathbf{0}$, hence $\mathcal{F}[\mathbf{h}] \equiv
  \mathbf{0}$ and $\mathbf{h} \in \mathcal{A}$.
* `Papers.arxiv_2610_27979.su2_rigidity_step`, `Papers.arxiv_2610_27979.su2_rigidity_seq`,
  `Papers.arxiv_2610_27979.su2_rigidity` (Theorem 1), and
  `Papers.arxiv_2610_27979.su2_rigidity_operator`: if the $j$-th Fer drive ($j > 1$) of a
  real-analytic $\mathfrak{su}(2)$ drive lies in $\mathcal{A}$, then that drive vanishes
  identically and the initial drive was already in $\mathcal{A}$.
* `Papers.arxiv_2610_27979.precessingVec`, `Papers.arxiv_2610_27979.InFamilyATilde`,
  `Papers.arxiv_2610_27979.norm_eq_norm_zero_of_inFamilyATilde`, and
  `Papers.arxiv_2610_27979.dysonSeriesLeft_eq_of_inFamilyATilde`: the class
  $\widetilde{\mathcal{A}}$ of drives precessing uniformly about a fixed unit axis
  $\hat{\mathbf{n}}$ with constant angular velocity $\omega$, constancy of their Euclidean norm,
  and exact rotating-frame factorization of the time-ordered propagator.
* `Papers.arxiv_2610_27979.su2_precessing_rigidity` (Theorem 2) and
  `Papers.arxiv_2610_27979.su2_precessing_rigidity_operator`: no real-analytic
  $\mathfrak{su}(2)$ drive reaches $\widetilde{\mathcal{A}}$ at any order $j > 1$ except
  trivially via the zero drive when the initial drive already belongs to $\mathcal{A}$.

## Source correspondence

* Section II.B, Eqs. (2.10), (2.13): `OperatorInFamilyA`, `operatorInFamilyA_iff_commute`,
  `su2FerMap_eq_zero_of_inFamilyA`, `ferDrive_eq_zero_of_inFamilyA`,
  `ferHamiltonian_su2Comb_eq_zero_of_inFamilyA`.
* Section IV.A, Eqs. (4.1)--(4.7) and Theorem 1: `InFamilyA`,
  `inFamilyA_iff_forall`, `operatorInFamilyA_su2Comb_iff`,
  `inner_ferPrimitive_deriv_eq_zero_of_inFamilyA`, `ferBeta_mul_norm_sq_cross3_eq_zero`,
  `cross3_ferPrimitive_eq_zero_of_inFamilyA`, `inFamilyA_of_cross3_ferPrimitive_eq_zero`,
  `su2_rigidity_step`, `su2_rigidity_seq`, `su2_rigidity`, `su2_rigidity_operator`.
* Section IV.B, Eqs. (4.8)--(4.9) and Theorem 2:
  `precessingVec`, `InFamilyATilde`, `norm_eq_norm_zero_of_inFamilyATilde`,
  `dysonSeriesLeft_eq_of_inFamilyATilde`, `su2_precessing_rigidity`,
  `su2_precessing_rigidity_operator`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27979

open Filter MeasureTheory intervalIntegral
open scoped Topology Nat

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### Family $\mathcal{A}$ of Self-Commuting Drives -/

section FamilyA

/-- Family $\mathcal{A}$ of $\mathbb{R}^3$ drive curves whose vectors have vanishing cross product
at all distinct times (`cross3 (h s) (h t) = 0` for `s ≠ t`). -/
def InFamilyA (h : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ s t : ℝ, s ≠ t → cross3 (h s) (h t) = 0

/-- Definitional expansion of `InFamilyA`. -/
theorem inFamilyA_def (h : ℝ → EuclideanSpace ℝ (Fin 3)) :
    InFamilyA h ↔ ∀ s t : ℝ, s ≠ t → cross3 (h s) (h t) = 0 :=
  Iff.rfl

/-- Membership in `InFamilyA` is equivalent to `cross3 (h s) (h t) = 0` for all `s, t : ℝ`. -/
theorem inFamilyA_iff_forall (h : ℝ → EuclideanSpace ℝ (Fin 3)) :
    InFamilyA h ↔ ∀ s t : ℝ, cross3 (h s) (h t) = 0 := by
  refine ⟨fun hA s t ↦ ?_, fun hall s t _ ↦ hall s t⟩
  rcases eq_or_ne s t with rfl | hne
  · exact cross3_self (h s)
  · exact hA s t hne

/-- The identically zero drive belongs to `InFamilyA`. -/
theorem zero_mem_inFamilyA : InFamilyA (fun _ ↦ 0) :=
  fun _ _ _ ↦ cross3_self 0

/-- Operator family $\mathcal{A}$ of time-dependent Hamiltonians `H : ℝ → R` that commute with
themselves at all distinct times (`H s * H t - H t * H s = 0` for `s ≠ t`). -/
def OperatorInFamilyA {R : Type*} [Ring R] (H : ℝ → R) : Prop :=
  ∀ s t : ℝ, s ≠ t → H s * H t - H t * H s = 0

/-- Definitional expansion of `OperatorInFamilyA`. -/
theorem operatorInFamilyA_def {R : Type*} [Ring R] (H : ℝ → R) :
    OperatorInFamilyA H ↔ ∀ s t : ℝ, s ≠ t → H s * H t - H t * H s = 0 :=
  Iff.rfl

/-- Membership in `OperatorInFamilyA` is equivalent to pairwise commutation at all times. -/
theorem operatorInFamilyA_iff_commute {R : Type*} [Ring R] (H : ℝ → R) :
    OperatorInFamilyA H ↔ ∀ s t : ℝ, Commute (H s) (H t) := by
  refine ⟨fun hA s t ↦ ?_, fun hcomm s t _ ↦ sub_eq_zero.mpr (hcomm s t).eq⟩
  rcases eq_or_ne s t with rfl | hne
  · exact Commute.refl (H s)
  · exact sub_eq_zero.mp (hA s t hne)

/-- The identically zero operator path belongs to `OperatorInFamilyA`. -/
theorem zero_mem_operatorInFamilyA {R : Type*} [Ring R] :
    OperatorInFamilyA (fun _ : ℝ ↦ (0 : R)) :=
  fun _ _ _ ↦ by simp

/-- Under any nontrivial Hermitian $\mathfrak{su}(2)$ representation `T`, `t ↦ su2Comb T (h t)`
belongs to `OperatorInFamilyA` if and only if `h` belongs to `InFamilyA`. -/
theorem operatorInFamilyA_su2Comb_iff {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T] (h : ℝ → EuclideanSpace ℝ (Fin 3)) :
    OperatorInFamilyA (fun t ↦ su2Comb T (h t)) ↔ InFamilyA h := by
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨fun hA s t hst ↦ ?_, fun hA s t hst ↦ ?_⟩
  · have hc := hA s t hst
    rw [su2Comb_comm T (h s) (h t)] at hc
    have hcomb : su2Comb T (cross3 (h s) (h t)) = 0 := by
      calc
        su2Comb T (cross3 (h s) (h t))
          = (2 * Complex.I)⁻¹ • ((2 * Complex.I) • su2Comb T (cross3 (h s) (h t))) := by
            rw [smul_smul, inv_mul_cancel₀ h2i, one_smul]
        _ = (2 * Complex.I)⁻¹ • 0 := by rw [hc]
        _ = 0 := smul_zero _
    exact (su2Comb_eq_zero_iff T (cross3 (h s) (h t))).mp hcomb
  · rw [su2Comb_comm T (h s) (h t), hA s t hst, su2Comb_zero, smul_zero]

private lemma cross3_ferPrimitive_of_inFamilyA {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : Continuous h) (hA : InFamilyA h) (t : ℝ) :
    cross3 (ferPrimitive h t) (h t) = 0 := by
  have hall : ∀ s : ℝ, cross3 (h t) (h s) = 0 := fun s ↦ (inFamilyA_iff_forall h).mp hA t s
  have hint :
      cross3 (h t) (ferPrimitive h t) = ∫ s in (0 : ℝ)..t, cross3 (h t) (h s) := by
    rw [ferPrimitive_def]
    exact ((cross3 (h t)).intervalIntegral_comp_comm (μ := volume) (hh.intervalIntegrable 0 t)).symm
  rw [cross3_anticomm, hint]
  simp only [hall, intervalIntegral.integral_zero, neg_zero]

/-- Any continuous drive `h` in `InFamilyA` is mapped to `0` by one step of `su2FerMap`. -/
theorem su2FerMap_eq_zero_of_inFamilyA {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : Continuous h) (hA : InFamilyA h) :
    su2FerMap h = fun _ ↦ 0 :=
  funext fun t ↦ su2FerMap_eq_zero_of_cross3_eq_zero (cross3_ferPrimitive_of_inFamilyA hh hA t)

/-- Any continuous initial drive `h₁` in `InFamilyA` yields `su2FerSeq h₁ (k + 1) = 0` for all
`k : ℕ`. -/
theorem su2FerSeq_eq_zero_of_inFamilyA {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : Continuous h₁) (hA : InFamilyA h₁) (k : ℕ) :
    su2FerSeq h₁ (k + 1) = fun _ ↦ 0 := by
  induction k with
  | zero => exact su2FerMap_eq_zero_of_inFamilyA hh₁ hA
  | succ m ih =>
    rw [su2FerSeq_succ, ih]
    exact su2FerMap_eq_zero_of_inFamilyA continuous_const zero_mem_inFamilyA

/-- Any continuous initial drive `h₁` in `InFamilyA` yields `ferDrive h₁ j = 0` for all `1 < j`. -/
theorem ferDrive_eq_zero_of_inFamilyA {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : Continuous h₁) (hA : InFamilyA h₁) {j : ℕ} (hj : 1 < j) :
    ferDrive h₁ j = fun _ ↦ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  rw [ferDrive_def]
  exact su2FerSeq_eq_zero_of_inFamilyA hh₁ hA k

/-- Any continuous initial drive `h₁` in `InFamilyA` yields vanishing higher-order Banach-algebra
Fer Hamiltonians `TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) k = 0` for `0 < k`. -/
theorem ferHamiltonian_su2Comb_eq_zero_of_inFamilyA
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : Continuous h₁) (hA : InFamilyA h₁)
    {k : ℕ} (hk : 0 < k) :
    TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) k = fun _ ↦ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  ext t
  rw [ferHamiltonian_su2Comb_eq T hh₁ (m + 1) t, su2FerSeq_eq_zero_of_inFamilyA hh₁ hA m]
  exact su2Comb_zero T

/-- One-indexed corollary of `ferHamiltonian_su2Comb_eq_zero_of_inFamilyA` for `1 < j`. -/
theorem ferHamiltonian_ferDrive_eq_zero_of_inFamilyA
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : Continuous h₁) (hA : InFamilyA h₁)
    {j : ℕ} (hj : 1 < j) :
    TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) (j - 1) = fun _ ↦ 0 :=
  ferHamiltonian_su2Comb_eq_zero_of_inFamilyA T hh₁ hA (by omega)

end FamilyA

/-! ### One-Step and Multi-Step Rigidity for Family $\mathcal{A}$ -/

section RigidityFamilyA

/-- If `h` is real-analytic on `ℝ` and `su2FerMap h` belongs to `InFamilyA`, then
`deriv (su2FerMap h) t` is orthogonal to `ferPrimitive h t` at every time `t : ℝ`. -/
theorem inner_ferPrimitive_deriv_eq_zero_of_inFamilyA
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : AnalyticOnNhd ℝ h Set.univ)
    (hA : InFamilyA (su2FerMap h)) (t : ℝ) :
    inner ℝ (ferPrimitive h t) (deriv (su2FerMap h) t) = 0 := by
  set g : ℝ → EuclideanSpace ℝ (Fin 3) := su2FerMap h
  by_cases hg_zero : ∀ s : ℝ, g s = 0
  · have hg_fun : g = fun _ ↦ 0 := funext hg_zero
    rw [hg_fun, deriv_const, inner_zero_right]
  · push Not at hg_zero
    obtain ⟨t₀, ht₀⟩ := hg_zero
    set v₀ : EuclideanSpace ℝ (Fin 3) := g t₀
    have hv₀_norm : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ht₀)
    have hcross : ∀ s : ℝ, cross3 v₀ (g s) = 0 := fun s ↦
      (inFamilyA_iff_forall g).mp hA t₀ s
    let c : ℝ → ℝ := fun s ↦ inner ℝ v₀ (g s) / ‖v₀‖ ^ 2
    have hg_eq : ∀ s : ℝ, g s = c s • v₀ := fun s ↦
      eq_smul_of_cross3_eq_zero ht₀ (hcross s)
    have hg_an : AnalyticOnNhd ℝ g Set.univ := analyticOnNhd_su2FerMap hh
    have hc_an : AnalyticOnNhd ℝ c Set.univ := by
      have hinn := analyticOnNhd_inner (analyticOnNhd_const (v := v₀)) hg_an
      intro s hs
      have hmul := (analyticAt_const (v := (‖v₀‖ ^ 2)⁻¹) (x := s)).mul (hinn s hs)
      refine hmul.congr (Eventually.of_forall fun u ↦ ?_)
      simp [c, div_eq_inv_mul]
    have hc₀ : c t₀ = 1 := by
      change inner ℝ v₀ v₀ / ‖v₀‖ ^ 2 = 1
      rw [real_inner_self_eq_norm_sq, div_self hv₀_norm]
    have hc_ev : ∀ᶠ s in 𝓝 t₀, c s ≠ 0 :=
      hc_an.continuous.continuousAt.eventually_ne (by rw [hc₀]; exact one_ne_zero)
    have hinn_ev : ∀ᶠ s in 𝓝 t₀, inner ℝ (ferPrimitive h s) v₀ = 0 := by
      filter_upwards [hc_ev] with s hcs
      have horth : inner ℝ (ferPrimitive h s) (g s) = 0 := inner_ferPrimitive_su2FerMap h s
      rw [hg_eq s, inner_smul_right] at horth
      exact (mul_eq_zero.mp horth).resolve_left hcs
    have hinn_an : AnalyticOnNhd ℝ (fun s ↦ inner ℝ (ferPrimitive h s) v₀) Set.univ :=
      analyticOnNhd_inner (analyticOnNhd_ferPrimitive hh) analyticOnNhd_const
    have hinn_all : (fun s ↦ inner ℝ (ferPrimitive h s) v₀) = fun _ ↦ 0 :=
      hinn_an.eq_of_eventuallyEq analyticOnNhd_const hinn_ev
    have hd_g : HasDerivAt g (deriv c t • v₀) t := by
      have hc_deriv : HasDerivAt c (deriv c t) t :=
        (hc_an t (Set.mem_univ t)).differentiableAt.hasDerivAt
      simpa only [funext hg_eq] using hc_deriv.smul_const v₀
    rw [hd_g.deriv, inner_smul_right, congrFun hinn_all t, mul_zero]

/-- Necessary condition for `su2FerMap h` to belong to `InFamilyA` for real-analytic `h`:
`ferBeta ‖ferPrimitive h t‖ * ‖cross3 (ferPrimitive h t) (h t)‖ ^ 2 = 0` at every time `t`. -/
theorem ferBeta_mul_norm_sq_cross3_eq_zero
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : AnalyticOnNhd ℝ h Set.univ)
    (hA : InFamilyA (su2FerMap h)) (t : ℝ) :
    ferBeta ‖ferPrimitive h t‖ * ‖cross3 (ferPrimitive h t) (h t)‖ ^ 2 = 0 := by
  have h1 := inner_ferPrimitive_deriv_su2FerMap hh.continuous
    (hh t (Set.mem_univ t)).differentiableAt.hasDerivAt
  have h2 := inner_ferPrimitive_deriv_eq_zero_of_inFamilyA hh hA t
  rw [h2] at h1
  exact neg_eq_zero.mp h1.symm

/-- For real-analytic `h`, if `su2FerMap h` belongs to `InFamilyA`, then `ferPrimitive h t` and
`h t` have vanishing cross product at every time `t : ℝ`. -/
theorem cross3_ferPrimitive_eq_zero_of_inFamilyA
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : AnalyticOnNhd ℝ h Set.univ)
    (hA : InFamilyA (su2FerMap h)) (t : ℝ) :
    cross3 (ferPrimitive h t) (h t) = 0 := by
  have hf₁ : AnalyticOnNhd ℝ (fun s ↦ ferBeta ‖ferPrimitive h s‖) Set.univ :=
    analyticOnNhd_ferBeta_norm (analyticOnNhd_ferPrimitive hh)
  have hf₂ : AnalyticOnNhd ℝ (fun s ↦ ‖cross3 (ferPrimitive h s) (h s)‖ ^ 2) Set.univ := by
    have hc := analyticOnNhd_cross3 (analyticOnNhd_ferPrimitive hh) hh
    have hinn := analyticOnNhd_inner hc hc
    have heq : (fun s ↦ ‖cross3 (ferPrimitive h s) (h s)‖ ^ 2) =
        fun s ↦ inner ℝ (cross3 (ferPrimitive h s) (h s)) (cross3 (ferPrimitive h s) (h s)) := by
      ext s
      rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact hinn
  have hor := hf₁.eq_zero_or_eq_zero_of_mul_eq_zero hf₂
    (fun s _ ↦ ferBeta_mul_norm_sq_cross3_eq_zero hh hA s) isPreconnected_univ
  rcases hor with hbeta0 | hcross0
  · exfalso
    have h0 := hbeta0 0 (Set.mem_univ 0)
    rw [ferPrimitive_zero, norm_zero, ferBeta_zero] at h0
    norm_num at h0
  · have hsq : ‖cross3 (ferPrimitive h t) (h t)‖ ^ 2 = 0 := hcross0 t (Set.mem_univ t)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- If `h` is real-analytic on `ℝ` and `cross3 (ferPrimitive h t) (h t) = 0` for all `t : ℝ`,
then `h` belongs to `InFamilyA`. -/
theorem inFamilyA_of_cross3_ferPrimitive_eq_zero
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : AnalyticOnNhd ℝ h Set.univ)
    (hcross : ∀ t : ℝ, cross3 (ferPrimitive h t) (h t) = 0) :
    InFamilyA h := by
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := ferPrimitive h
  have hf_an : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_ferPrimitive hh
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (h t) t := hasDerivAt_ferPrimitive hh.continuous
  by_cases hf_zero : ∀ t : ℝ, f t = 0
  · have hh_zero : ∀ t : ℝ, h t = 0 := fun t ↦ by
      have hd1 : HasDerivAt f (h t) t := hf_deriv t
      have hd2 : HasDerivAt f 0 t := by
        simpa only [funext hf_zero] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))
      exact hd1.unique hd2
    intro s t _
    rw [hh_zero s, hh_zero t, cross3_self]
  · push Not at hf_zero
    obtain ⟨t₀, ht₀⟩ := hf_zero
    set u₀ : EuclideanSpace ℝ (Fin 3) := f t₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      (hf_an.continuous.continuousAt.eventually_ne ht₀)
    let e : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ ‖f t‖⁻¹ • f t
    have he_deriv : ∀ t ∈ Metric.ball t₀ δ, HasDerivAt e 0 t := fun t ht ↦ by
      have hft : f t ≠ 0 := hδ_ball ht
      have hr : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr hft
      set a : ℝ := inner ℝ (f t) (h t)
      have h_norm : HasDerivAt (fun s ↦ ‖f s‖) (a / ‖f t‖) t := by
        have h1 := ((hf_deriv t).norm_sq).sqrt (pow_ne_zero 2 hr)
        have hfun : (fun s ↦ √(‖f s‖ ^ 2)) = (fun s ↦ ‖f s‖) :=
          funext fun s ↦ Real.sqrt_sq (norm_nonneg (f s))
        rw [hfun, Real.sqrt_sq (norm_nonneg (f t))] at h1
        refine h1.congr_deriv ?_
        have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
        dsimp only [a]
        field_simp [h2, hr]
      have h_inv : HasDerivAt (fun s ↦ ‖f s‖⁻¹) (-(a / ‖f t‖) / ‖f t‖ ^ 2) t :=
        h_norm.inv hr
      have h_smul := h_inv.smul (hf_deriv t)
      refine h_smul.congr_deriv ?_
      have hcol : h t = (a / ‖f t‖ ^ 2) • f t :=
        eq_smul_of_cross3_eq_zero hft (hcross t)
      calc
        ‖f t‖⁻¹ • h t + (-(a / ‖f t‖) / ‖f t‖ ^ 2) • f t
          = ‖f t‖⁻¹ • ((a / ‖f t‖ ^ 2) • f t) + (-(a / ‖f t‖) / ‖f t‖ ^ 2) • f t := by
            rw [hcol]
        _ = (‖f t‖⁻¹ * (a / ‖f t‖ ^ 2) + (-(a / ‖f t‖) / ‖f t‖ ^ 2)) • f t := by
            rw [smul_smul, ← add_smul]
        _ = 0 := by
            have hcoeff : ‖f t‖⁻¹ * (a / ‖f t‖ ^ 2) + (-(a / ‖f t‖) / ‖f t‖ ^ 2) = 0 := by
              simp only [div_eq_mul_inv]
              ring
            rw [hcoeff, zero_smul]
    have he_const : ∀ t ∈ Metric.ball t₀ δ, e t = e t₀ := fun t ht ↦
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ δ).isPreconnected
        (fun s hs ↦ (he_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (he_deriv s hs).deriv) ht (Metric.mem_ball_self hδ_pos)
    have hcross_ev : ∀ᶠ t in 𝓝 t₀, cross3 u₀ (f t) = 0 := by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
      have hft : f t ≠ 0 := hδ_ball ht
      have hr : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr hft
      have het : ‖f t‖⁻¹ • f t = ‖u₀‖⁻¹ • u₀ := he_const t ht
      have hft_eq : f t = (‖f t‖ * ‖u₀‖⁻¹) • u₀ := by
        calc
          f t = ‖f t‖ • (‖f t‖⁻¹ • f t) := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
          _ = ‖f t‖ • (‖u₀‖⁻¹ • u₀) := by rw [het]
          _ = (‖f t‖ * ‖u₀‖⁻¹) • u₀ := smul_smul _ _ _
      rw [hft_eq, map_smul, cross3_self, smul_zero]
    have hcross_an : AnalyticOnNhd ℝ (fun t ↦ cross3 u₀ (f t)) Set.univ :=
      analyticOnNhd_cross3 analyticOnNhd_const hf_an
    have hcross_all : (fun t ↦ cross3 u₀ (f t)) = fun _ ↦ 0 :=
      hcross_an.eq_of_eventuallyEq analyticOnNhd_const hcross_ev
    have hu₀_h : ∀ t : ℝ, cross3 u₀ (h t) = 0 := fun t ↦ by
      have hd1 : HasDerivAt (fun s ↦ cross3 u₀ (f s)) (cross3 u₀ (h t)) t := by
        simpa only [map_zero, zero_apply, zero_add] using
          hasDerivAt_cross3 (hasDerivAt_const t u₀) (hf_deriv t)
      have hd2 : HasDerivAt (fun s ↦ cross3 u₀ (f s)) 0 t := by
        simpa only [hcross_all] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))
      exact hd1.unique hd2
    intro s t _
    rw [eq_smul_of_cross3_eq_zero ht₀ (hu₀_h s), eq_smul_of_cross3_eq_zero ht₀ (hu₀_h t),
      map_smul, map_smul, smul_apply, cross3_self, smul_zero, smul_zero]

/-- One-step rigidity for the closed-form $\mathfrak{su}(2)$ Fer map: if `h` is real-analytic on
`ℝ` and `su2FerMap h` belongs to `InFamilyA`, then `su2FerMap h` vanishes identically and `h`
already belongs to `InFamilyA`. -/
theorem su2_rigidity_step {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    InFamilyA (su2FerMap h) → (su2FerMap h = fun _ ↦ 0) ∧ InFamilyA h := by
  intro hA
  have hcross := cross3_ferPrimitive_eq_zero_of_inFamilyA hh hA
  refine ⟨funext fun t ↦ su2FerMap_eq_zero_of_cross3_eq_zero (hcross t), ?_⟩
  exact inFamilyA_of_cross3_ferPrimitive_eq_zero hh hcross

/-- Multi-step rigidity for the zero-indexed Fer sequence `su2FerSeq`: if `h₁` is real-analytic
on `ℝ` and `su2FerSeq h₁ k` belongs to `InFamilyA` for some `0 < k`, then `su2FerSeq h₁ k`
vanishes identically and `h₁` belongs to `InFamilyA`. -/
theorem su2_rigidity_seq {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ) {k : ℕ} (hk : 0 < k) :
    InFamilyA (su2FerSeq h₁ k) → (su2FerSeq h₁ k = fun _ ↦ 0) ∧ InFamilyA h₁ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero => exact su2_rigidity_step hh₁
  | succ m ih =>
    intro hA
    rw [su2FerSeq_succ] at hA
    obtain ⟨hprev_zero, hprev_A⟩ := su2_rigidity_step (analyticOnNhd_su2FerSeq hh₁ (m + 1)) hA
    obtain ⟨_, h₁_A⟩ := ih hprev_A
    refine ⟨?_, h₁_A⟩
    rw [su2FerSeq_succ, hprev_zero]

/-- **No-go theorem for termination in family $\mathcal{A}$:** if the initial drive `h₁` is
real-analytic on `ℝ` and `ferDrive h₁ j` belongs to `InFamilyA` at some order `1 < j`, then
`ferDrive h₁ j` vanishes identically and `h₁` already belongs to `InFamilyA`. -/
theorem su2_rigidity {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ) {j : ℕ} (hj : 1 < j) :
    InFamilyA (ferDrive h₁ j) → (ferDrive h₁ j = fun _ ↦ 0) ∧ InFamilyA h₁ := by
  rw [ferDrive_def]
  exact su2_rigidity_seq hh₁ (by omega)

/-- Operator-level no-go theorem for termination in family $\mathcal{A}$ in any nontrivial
Hermitian $\mathfrak{su}(2)$ representation `T` inside a complex Banach algebra `R`: if the
`(j - 1)`-th Banach-algebra Fer Hamiltonian (`1 < j`) pairwise commutes at all times, then it
vanishes identically and the original Hamiltonian already commutes with itself at all times. -/
theorem su2_rigidity_operator
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ)
    {j : ℕ} (hj : 1 < j) :
    OperatorInFamilyA (TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) (j - 1)) →
      (TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) (j - 1) = fun _ ↦ 0) ∧
        OperatorInFamilyA (fun t ↦ su2Comb T (h₁ t)) ∧
        InFamilyA h₁ := by
  intro hOp
  have hham_eq :
      TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) (j - 1) =
        fun t ↦ su2Comb T (ferDrive h₁ j t) :=
    funext fun t ↦ ferHamiltonian_ferDrive_eq T hh₁.continuous j t
  rw [hham_eq, operatorInFamilyA_su2Comb_iff] at hOp
  obtain ⟨hdrive_zero, hA₁⟩ := su2_rigidity hh₁ hj hOp
  refine ⟨?_, (operatorInFamilyA_su2Comb_iff T h₁).mpr hA₁, hA₁⟩
  rw [hham_eq, hdrive_zero]
  ext t
  exact su2Comb_zero T

end RigidityFamilyA

/-! ### Precessing Drives $\widetilde{\mathcal{A}}$ and Rotating-Frame Factorization -/

section DysonExpHelper

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private lemma dysonSeriesLeft_eq_exp_mul_exp
    {p : ℝ → R} (hp : Continuous p) (A B : R)
    (hAB : ∀ t : ℝ,
      NormedSpace.exp (t • A) * (A + B) * NormedSpace.exp (t • B) =
        p t * (NormedSpace.exp (t • A) * NormedSpace.exp (t • B)))
    (t : ℝ) :
    TauCeti.dysonSeriesLeft p t = NormedSpace.exp (t • A) * NormedSpace.exp (t • B) := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) * NormedSpace.exp (u • B))
        (p s * (NormedSpace.exp (s • A) * NormedSpace.exp (s • B))) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s
    refine (h1.mul h2).congr_deriv ?_
    rw [← hAB s]
    noncomm_ring
  have heq := TauCeti.eq_dysonSeriesLeft_mul hp hderiv t
  simpa using heq.symm

end DysonExpHelper

section FamilyATilde

/-- Uniform precession of `h₀` about a unit axis `n` with constant angular velocity `ω`:
`cos (ω t) • h₀ + sin (ω t) • (h₀ × n) + ((1 - cos (ω t)) * (n · h₀)) • n`. -/
def precessingVec (h₀ n : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos (ω * t) • h₀ + Real.sin (ω * t) • cross3 h₀ n +
    ((1 - Real.cos (ω * t)) * inner ℝ n h₀) • n

/-- Definitional expansion of `precessingVec`. -/
theorem precessingVec_def (h₀ n : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    precessingVec h₀ n ω t =
      Real.cos (ω * t) • h₀ + Real.sin (ω * t) • cross3 h₀ n +
        ((1 - Real.cos (ω * t)) * inner ℝ n h₀) • n :=
  rfl

/-- At `t = 0`, `precessingVec h₀ n ω 0` equals `h₀`. -/
@[simp]
theorem precessingVec_zero (h₀ n : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) :
    precessingVec h₀ n ω 0 = h₀ := by
  simp [precessingVec_def]

/-- `precessingVec h₀ n ω` is continuous in time `t`. -/
theorem continuous_precessingVec (h₀ n : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) :
    Continuous (precessingVec h₀ n ω) := by
  unfold precessingVec
  fun_prop

/-- Family $\widetilde{\mathcal{A}}$ of Rabi rotating-field drives precessing uniformly about a
fixed unit axis `n` (`‖n‖ = 1`) with constant angular velocity `ω`. -/
def InFamilyATilde (h : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (n : EuclideanSpace ℝ (Fin 3)) (ω : ℝ), ‖n‖ = 1 ∧ ∀ t : ℝ, h t = precessingVec (h 0) n ω t

/-- Definitional expansion of `InFamilyATilde`. -/
theorem inFamilyATilde_def (h : ℝ → EuclideanSpace ℝ (Fin 3)) :
    InFamilyATilde h ↔
      ∃ (n : EuclideanSpace ℝ (Fin 3)) (ω : ℝ),
        ‖n‖ = 1 ∧ ∀ t : ℝ, h t = precessingVec (h 0) n ω t :=
  Iff.rfl

/-- Precession about a unit axis `n` (`‖n‖ = 1`) preserves the Euclidean norm of `h₀`. -/
theorem norm_precessingVec (h₀ : EuclideanSpace ℝ (Fin 3)) {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (ω t : ℝ) :
    ‖precessingVec h₀ n ω t‖ = ‖h₀‖ := by
  set a : ℝ := inner ℝ n h₀
  set p : EuclideanSpace ℝ (Fin 3) := h₀ - a • n
  have hn_sq : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hnp : inner ℝ n p = 0 := by
    simp only [p, inner_sub_right, inner_smul_right, hn_sq, mul_one, sub_self, a]
  have hpn : inner ℝ p n = 0 := by
    rw [real_inner_comm, hnp]
  have hnc : inner ℝ n (cross3 p n) = 0 := inner_cross3_self p n
  have hcn : inner ℝ (cross3 p n) n = 0 := inner_cross3_right_self p n
  have hpc : inner ℝ p (cross3 p n) = 0 := inner_self_cross3 p n
  have hcp : inner ℝ (cross3 p n) p = 0 := inner_cross3_left_self p n
  have hc_norm : ‖cross3 p n‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_cross3, hpn, hn]
    ring
  have hh₀_decomp : h₀ = a • n + p := by
    simp [p]
  have hcross_eq : cross3 h₀ n = cross3 p n := by
    rw [hh₀_decomp, map_add, add_apply, map_smul, smul_apply, cross3_self, smul_zero, zero_add]
  have hvec_decomp :
      precessingVec h₀ n ω t =
        a • n + Real.cos (ω * t) • p + Real.sin (ω * t) • cross3 p n := by
    rw [precessingVec_def, hcross_eq]
    nth_rw 1 [hh₀_decomp]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a]
    ring
  have hsq_lhs : ‖precessingVec h₀ n ω t‖ ^ 2 = a ^ 2 + ‖p‖ ^ 2 := by
    rw [hvec_decomp, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hn_sq, hnp, hpn, hnc, hcn, hpc, hcp, real_inner_self_eq_norm_sq, hc_norm]
    linear_combination ‖p‖ ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
  have hsq_rhs : ‖h₀‖ ^ 2 = a ^ 2 + ‖p‖ ^ 2 := by
    nth_rw 1 [hh₀_decomp]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hn_sq, hnp, hpn, real_inner_self_eq_norm_sq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq_lhs.trans hsq_rhs.symm)

/-- Every drive `h` in `InFamilyATilde` has constant Euclidean norm `‖h t‖ = ‖h 0‖`. -/
theorem norm_eq_norm_zero_of_inFamilyATilde {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hA : InFamilyATilde h) (t : ℝ) :
    ‖h t‖ = ‖h 0‖ := by
  rcases hA with ⟨n, ω, hn, hh⟩
  rw [hh t, norm_precessingVec (h 0) hn ω t]

/-- Operator conjugation realization of `precessingVec` via the Rodrigues formula. -/
theorem su2Comb_precessingVec
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    (h₀ : EuclideanSpace ℝ (Fin 3)) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (ω t : ℝ) :
    su2Comb T (precessingVec h₀ n ω t) =
      NormedSpace.exp (((ω * t / 2) * Complex.I) • su2Comb T n) * su2Comb T h₀ *
        NormedSpace.exp (-(((ω * t / 2) * Complex.I) • su2Comb T n)) := by
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hrodr := exp_smul_I_su2Comb_conj_eq_rodrigues T (ω * t / 2) h₀ n hn_ne
  push_cast at hrodr
  rw [hrodr, hn]
  congr 1
  rw [precessingVec_def, real_inner_comm h₀ n]
  have harg : 2 * (ω * t / 2) * 1 = ω * t := by ring
  rw [harg, div_one, one_pow, div_one]

/-- **Exact rotating-frame propagator factorization for precessing drives:** if `h` belongs to
`InFamilyATilde` with unit axis `n` (`‖n‖ = 1`) and angular velocity `ω`, then the left Dyson
propagator of `(-i) • (h(s) · T)` factors into a rotation about `n` times the static exponential
generated by `(h(0) + (ω / 2) n) · T`. -/
theorem dysonSeriesLeft_eq_of_inFamilyATilde
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} {n : EuclideanSpace ℝ (Fin 3)} {ω : ℝ}
    (hn : ‖n‖ = 1) (hh : ∀ t : ℝ, h t = precessingVec (h 0) n ω t) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • su2Comb T (h s)) t =
      NormedSpace.exp (((ω * t / 2) * Complex.I) • su2Comb T n) *
        NormedSpace.exp ((-Complex.I * t) • su2Comb T (h 0 + (ω / 2) • n)) := by
  let A : R := ((ω / 2 : ℝ) * Complex.I) • su2Comb T n
  let B : R := (-Complex.I) • su2Comb T (h 0 + (ω / 2) • n)
  have htA : ∀ s : ℝ, s • A = ((ω * s / 2) * Complex.I) • su2Comb T n := fun s ↦ by
    dsimp only [A]
    rw [← IsScalarTower.algebraMap_smul ℂ s, smul_smul]
    congr 1
    change (s : ℂ) * (((ω / 2 : ℝ) : ℂ) * Complex.I) = ((ω : ℂ) * (s : ℂ) / 2 * Complex.I)
    push_cast
    ring
  have htB : ∀ s : ℝ, s • B = (-Complex.I * s) • su2Comb T (h 0 + (ω / 2) • n) := fun s ↦ by
    dsimp only [B]
    rw [← IsScalarTower.algebraMap_smul ℂ s, smul_smul]
    congr 1
    change (s : ℂ) * (-Complex.I) = -Complex.I * (s : ℂ)
    ring
  have hAB_sum : A + B = (-Complex.I) • su2Comb T (h 0) := by
    dsimp only [A, B]
    rw [su2Comb_add, su2Comb_smul_complex, smul_add, smul_smul]
    have hcoeff : ((ω / 2 : ℝ) : ℂ) * Complex.I + (-Complex.I) * ((ω / 2 : ℝ) : ℂ) = 0 := by
      ring
    rw [← add_assoc, add_comm (((ω / 2 : ℝ) * Complex.I) • su2Comb T n), add_assoc,
      ← add_smul, hcoeff, zero_smul, add_zero]
  have hh_cont : Continuous h := by
    rw [funext hh]
    exact continuous_precessingVec (h 0) n ω
  have hp_cont : Continuous (fun s : ℝ ↦ (-Complex.I) • su2Comb T (h s)) :=
    ((continuous_su2Comb T).comp hh_cont).const_smul (-Complex.I)
  have hAB : ∀ s : ℝ,
      NormedSpace.exp (s • A) * (A + B) * NormedSpace.exp (s • B) =
        ((-Complex.I) • su2Comb T (h s)) *
          (NormedSpace.exp (s • A) * NormedSpace.exp (s • B)) := fun s ↦ by
    have hconj :
        NormedSpace.exp (s • A) * su2Comb T (h 0) * NormedSpace.exp (-(s • A)) =
          su2Comb T (h s) := by
      rw [htA s, ← su2Comb_precessingVec T (h 0) hn ω s, ← hh s]
    have hexp_inv : NormedSpace.exp (-(s • A)) * NormedSpace.exp (s • A) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl (s • A)).neg_left,
        neg_add_cancel, NormedSpace.exp_zero]
    have hcomm_exp :
        NormedSpace.exp (s • A) * su2Comb T (h 0) = su2Comb T (h s) * NormedSpace.exp (s • A) := by
      calc
        NormedSpace.exp (s • A) * su2Comb T (h 0)
          = NormedSpace.exp (s • A) * su2Comb T (h 0) * 1 := (mul_one _).symm
        _ = NormedSpace.exp (s • A) * su2Comb T (h 0) *
              (NormedSpace.exp (-(s • A)) * NormedSpace.exp (s • A)) := by rw [hexp_inv]
        _ = (NormedSpace.exp (s • A) * su2Comb T (h 0) * NormedSpace.exp (-(s • A))) *
              NormedSpace.exp (s • A) := by simp only [mul_assoc]
        _ = su2Comb T (h s) * NormedSpace.exp (s • A) := by rw [hconj]
    rw [hAB_sum, mul_smul_comm, hcomm_exp, smul_mul_assoc, mul_assoc, smul_mul_assoc]
  rw [dysonSeriesLeft_eq_exp_mul_exp hp_cont A B hAB t, htA t, htB t]

/-- Existential rotating-frame propagator factorization directly from `InFamilyATilde h`. -/
theorem exists_dysonSeriesLeft_eq_of_inFamilyATilde
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hA : InFamilyATilde h) :
    ∃ (n : EuclideanSpace ℝ (Fin 3)) (ω : ℝ), ‖n‖ = 1 ∧ ∀ t : ℝ,
      TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • su2Comb T (h s)) t =
        NormedSpace.exp (((ω * t / 2) * Complex.I) • su2Comb T n) *
          NormedSpace.exp ((-Complex.I * t) • su2Comb T (h 0 + (ω / 2) • n)) := by
  rcases hA with ⟨n, ω, hn, hh⟩
  exact ⟨n, ω, hn, dysonSeriesLeft_eq_of_inFamilyATilde T hn hh⟩

/-- **No-go theorem for termination in the precessing family $\widetilde{\mathcal{A}}$:** if
the initial drive `h₁` is real-analytic on `ℝ` and `ferDrive h₁ j` belongs to `InFamilyATilde`
at some order `1 < j`, then `ferDrive h₁ j` vanishes identically and `h₁` already belongs to
`InFamilyA`. -/
theorem su2_precessing_rigidity {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ) {j : ℕ} (hj : 1 < j) :
    InFamilyATilde (ferDrive h₁ j) → (ferDrive h₁ j = fun _ ↦ 0) ∧ InFamilyA h₁ := by
  intro hAtilde
  have hzero : ferDrive h₁ j = fun _ ↦ 0 := by
    refine funext fun t ↦ ?_
    have hnorm := norm_eq_norm_zero_of_inFamilyATilde hAtilde t
    rw [ferDrive_at_zero h₁ hj, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm
  have hA : InFamilyA (ferDrive h₁ j) := by
    rw [hzero]
    exact zero_mem_inFamilyA
  exact ⟨hzero, (su2_rigidity hh₁ hj hA).2⟩

/-- Operator-level no-go theorem for termination in the precessing family
$\widetilde{\mathcal{A}}$ in any nontrivial Hermitian $\mathfrak{su}(2)$ representation `T` inside
a complex Banach algebra `R`: if `ferDrive h₁ j` (`1 < j`) belongs to `InFamilyATilde`, then the
`(j - 1)`-th Banach-algebra Fer Hamiltonian vanishes identically and the initial Hamiltonian
already commutes with itself at all times. -/
theorem su2_precessing_rigidity_operator
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ)
    {j : ℕ} (hj : 1 < j) :
    InFamilyATilde (ferDrive h₁ j) →
      (TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) (j - 1) = fun _ ↦ 0) ∧
        OperatorInFamilyA (fun t ↦ su2Comb T (h₁ t)) ∧
        InFamilyA h₁ := by
  intro hAtilde
  obtain ⟨hdrive_zero, hA₁⟩ := su2_precessing_rigidity hh₁ hj hAtilde
  have hham_zero : TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) (j - 1) = fun _ ↦ 0 := by
    refine funext fun t ↦ ?_
    rw [ferHamiltonian_ferDrive_eq T hh₁.continuous j t, hdrive_zero]
    dsimp only
    exact su2Comb_zero T
  exact ⟨hham_zero, (operatorInFamilyA_su2Comb_iff T h₁).mpr hA₁, hA₁⟩

/-- Pure operator-conjugation no-go theorem for precessing termination: if the `(j - 1)`-th
Banach-algebra Fer Hamiltonian (`1 < j`) evolves by uniform rotating-frame conjugation about a
unit axis `n`, then it vanishes identically and the original Hamiltonian belongs to
`OperatorInFamilyA`. -/
theorem su2_precessing_rigidity_operator_of_conj
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ)
    {j : ℕ} (hj : 1 < j)
    (hconj : ∃ (n : EuclideanSpace ℝ (Fin 3)) (ω : ℝ), ‖n‖ = 1 ∧ ∀ t : ℝ,
      TauCeti.ferHamiltonian (fun s ↦ su2Comb T (h₁ s)) (j - 1) t =
        NormedSpace.exp (((ω * t / 2) * Complex.I) • su2Comb T n) *
          TauCeti.ferHamiltonian (fun s ↦ su2Comb T (h₁ s)) (j - 1) 0 *
          NormedSpace.exp (-(((ω * t / 2) * Complex.I) • su2Comb T n))) :
    (TauCeti.ferHamiltonian (fun t ↦ su2Comb T (h₁ t)) (j - 1) = fun _ ↦ 0) ∧
      OperatorInFamilyA (fun t ↦ su2Comb T (h₁ t)) ∧
      InFamilyA h₁ := by
  rcases hconj with ⟨n, ω, hn, hEq⟩
  have hAtilde : InFamilyATilde (ferDrive h₁ j) := by
    refine ⟨n, ω, hn, fun t ↦ ?_⟩
    apply su2Comb_injective T
    rw [← ferHamiltonian_ferDrive_eq T hh₁.continuous j t, hEq t,
      ferHamiltonian_ferDrive_eq T hh₁.continuous j 0, su2Comb_precessingVec T _ hn ω t]
  exact su2_precessing_rigidity_operator T hh₁ hj hAtilde

end FamilyATilde

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Constant unit drive along the third coordinate axis `e₂`. -/
def staticZDrive : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ EuclideanSpace.single 2 1

/-- Definitional expansion of `staticZDrive`. -/
theorem staticZDrive_def (t : ℝ) :
    staticZDrive t = EuclideanSpace.single 2 1 :=
  rfl

/-- `staticZDrive` belongs to `InFamilyA`. -/
theorem inFamilyA_staticZDrive : InFamilyA staticZDrive :=
  fun _ _ _ ↦ cross3_self (EuclideanSpace.single 2 1)

/-- For `staticZDrive`, every higher-order Fer drive `ferDrive staticZDrive j` (`1 < j`)
vanishes identically. -/
theorem ferDrive_staticZDrive_eq_zero {j : ℕ} (hj : 1 < j) :
    ferDrive staticZDrive j = fun _ ↦ 0 :=
  ferDrive_eq_zero_of_inFamilyA continuous_const inFamilyA_staticZDrive hj

/-- Non-commuting linear drive `t ↦ e₂ + t • e₀`. -/
def linearXZDrive : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t ↦ EuclideanSpace.single 2 1 + t • EuclideanSpace.single 0 1

/-- Definitional expansion of `linearXZDrive`. -/
theorem linearXZDrive_def (t : ℝ) :
    linearXZDrive t = EuclideanSpace.single 2 1 + t • EuclideanSpace.single 0 1 :=
  rfl

/-- `linearXZDrive` is globally real-analytic on `ℝ`. -/
theorem analyticOnNhd_linearXZDrive : AnalyticOnNhd ℝ linearXZDrive Set.univ :=
  analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)

/-- `su2FerMap linearXZDrive` does not belong to `InFamilyA` (demonstrating non-vacuity of
`su2_rigidity_step`). -/
theorem not_inFamilyA_su2FerMap_linearXZDrive : ¬InFamilyA (su2FerMap linearXZDrive) := by
  intro hA
  have hzero := (su2_rigidity_step analyticOnNhd_linearXZDrive hA).1
  exact su2FerMap_noncomm_ne_zero (congrFun hzero (1 / 2))

/-- `linearXZDrive` does not belong to `InFamilyA`. -/
theorem not_inFamilyA_linearXZDrive : ¬InFamilyA linearXZDrive := by
  intro hA
  exact su2FerMap_noncomm_ne_zero
    (congrFun (su2FerMap_eq_zero_of_inFamilyA analyticOnNhd_linearXZDrive.continuous hA) (1 / 2))

/-- Unit-amplitude Rabi rotating field `t ↦ precessingVec e₀ e₂ 1 t` precessing about `e₂`. -/
def rabiUnitDrive : ℝ → EuclideanSpace ℝ (Fin 3) :=
  precessingVec (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) 1

/-- Definitional expansion of `rabiUnitDrive`. -/
theorem rabiUnitDrive_def (t : ℝ) :
    rabiUnitDrive t = precessingVec (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) 1 t :=
  rfl

/-- `rabiUnitDrive` belongs to `InFamilyATilde`. -/
theorem inFamilyATilde_rabiUnitDrive : InFamilyATilde rabiUnitDrive := by
  refine ⟨EuclideanSpace.single 2 1, 1, ?_, fun t ↦ ?_⟩
  · simp [EuclideanSpace.single]
  · simp [rabiUnitDrive_def]

/-- `rabiUnitDrive` does not belong to `InFamilyA`, separating $\widetilde{\mathcal{A}}$ from
$\mathcal{A}$. -/
theorem not_inFamilyA_rabiUnitDrive : ¬InFamilyA rabiUnitDrive := by
  intro hA
  have hne : (0 : ℝ) ≠ Real.pi / 2 := by linarith [Real.pi_pos]
  have hc := hA 0 (Real.pi / 2) hne
  have hc2 : cross3 (rabiUnitDrive 0) (rabiUnitDrive (Real.pi / 2)) 2 = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  have h0_0 : rabiUnitDrive 0 0 = 1 := by simp [rabiUnitDrive_def, EuclideanSpace.single]
  have h0_1 : rabiUnitDrive 0 1 = 0 := by simp [rabiUnitDrive_def, EuclideanSpace.single]
  have hpi_0 : rabiUnitDrive (Real.pi / 2) 0 = 0 := by
    simp [rabiUnitDrive_def, precessingVec_def, EuclideanSpace.single]
  have hpi_1 : rabiUnitDrive (Real.pi / 2) 1 = -1 := by
    simp [rabiUnitDrive_def, precessingVec_def, EuclideanSpace.single]
  rw [cross3_apply_two, h0_0, h0_1, hpi_0, hpi_1] at hc2
  norm_num at hc2

/-- No real-analytic initial drive `h₁` can produce `rabiUnitDrive` at any order `1 < j`. -/
theorem ferDrive_ne_rabiUnitDrive {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ) {j : ℕ} (hj : 1 < j) :
    ferDrive h₁ j ≠ rabiUnitDrive := by
  intro heq
  have hAtilde : InFamilyATilde (ferDrive h₁ j) := by
    rw [heq]
    exact inFamilyATilde_rabiUnitDrive
  have hzero := (su2_precessing_rigidity hh₁ hj hAtilde).1
  have hval : rabiUnitDrive 0 = 0 := by
    rw [← heq, hzero]
  have h0 : rabiUnitDrive 0 0 = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hval
  simp [rabiUnitDrive_def, EuclideanSpace.single] at h0

end Witnesses

end Papers.arxiv_2610_27979

end
