module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas R. Harvey, "What Neural Network
   Field Theory Can and Cannot Realise on a Computer", arXiv:2608.21523 (v2),
   https://arxiv.org/abs/2608.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21523.CosineNetworkMoments
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Failure of Reflection Positivity at Every Finite Width in One Dimension

This module formalizes Section 4 (`\label{sec:d=1}`) and Appendix B (`\label{app:d1}`) of
Thomas R. Harvey, *What Neural Network Field Theory Can and Cannot Realise on a Computer*
(`arXiv:2608.21523v2`), proving that a width-`N` random cosine network realizing a bounded
completely monotone kernel with finitely many masses violates Osterwalder–Schrader reflection
positivity at every finite width `N ≥ 1`.

## Main declarations

* `Papers.arxiv_2608_21523.expSum_roots_le`: Rolle's theorem zero bound showing that a
  nontrivial real exponential sum of `k` terms cannot vanish at `k` strictly increasing points.
* `Papers.arxiv_2608_21523.deduplicateMasses`: reduction of a finite-mass completely monotone
  kernel to distinct strictly increasing masses with positive weights.
* `Papers.arxiv_2608_21523.minRayleigh_reflectedTwoPointMatrix_eq_zero`: vanishing of the
  minimum Rayleigh quotient `λ_min(A_∞) = 0` once `r' + 1` distinct positive times are included
  (Equation `(4.2)` / `\label{eq:zerofloor}`).
* `Papers.arxiv_2608_21523.cosineNetworkTwoDimOSMatrix` and
  `Papers.arxiv_2608_21523.cosineNetworkTwoDimOSMatrix_decomposition`: the `2 × 2`
  Osterwalder–Schrader Gram matrix on `span {v, ψ}` and its exact `1/N²` termination
  (Equations `(4.3)`, `(B.2)`, `(B.5)`, `(B.6)`).
* `Papers.arxiv_2608_21523.cosineNetwork_coupling_ne_zero` and
  `Papers.arxiv_2608_21523.cosineNetwork_reflectionPositivity_fails_every_width`: nonvanishing
  of the `1/N` off-diagonal coupling and the unconditional `O(1/N²)` defect lower bound at every
  finite width `N ≥ 1` (Theorem 4.1 / `\label{thm:atomic}`).
* `Papers.arxiv_2608_21523.defect_order_one_div_N_of_neg_kernel`: the conditional `O(1/N)`
  defect lower bound when `ker A_∞` contains a direction with `vᵀ D v < 0` (Equation `(B.7)`).
* `Papers.arxiv_2608_21523.cauchyMeasure` and
  `Papers.arxiv_2608_21523.cauchyCosineNetwork_reflectionPositivity_fails`: instantiation to
  the one-dimensional massive free scalar field with Cauchy weight distribution.

## Source correspondence

* Section 4 (`\label{sec:d=1}`), Equations `(4.2)`–`(4.4)`, Theorem 4.1 (`\label{thm:atomic}`),
  and the Cauchy free-field realization.
* Appendix B (`\label{app:d1}`), Equations `(B.2)` and `(B.4)`–`(B.7)`, and Steps 1–4.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Matrix
open scoped ENNReal BigOperators

namespace Papers.arxiv_2608_21523

private theorem cmKernel_eq {r : ℕ} (α m : Fin r → ℝ) (t : ℝ) :
    completelyMonotoneFiniteMassKernel α m t = ∑ q : Fin r, α q * Real.exp (-m q * |t|) := rfl

private theorem rayleighQuotient_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    rayleighQuotient A v = (∑ i, ∑ j, v i * A i j * v j) / (∑ i, v i ^ 2) := rfl

private theorem minRayleigh_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    minRayleigh A =
      if n = 0 then 0 else sInf {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ rayleighQuotient A v = r} := rfl

private theorem cosineNetworkMeasure_eq (N : ℕ) (ρ : Measure ℝ) :
    cosineNetworkMeasure N ρ = Measure.pi fun _ : Fin N => ρ.prod uniformTwoPiMeasure := rfl

private theorem cosineNetworkFeature_eq (K0 : ℝ) (wb : ℝ × ℝ) (x : ℝ) :
    cosineNetworkFeature K0 wb x = Real.sqrt (2 * K0) * Real.cos (wb.1 * x + wb.2) := rfl

private theorem cosineNetworkField_eq (N : ℕ) (K0 : ℝ) (θ : Fin N → ℝ × ℝ) (x : ℝ) :
    cosineNetworkField N K0 θ x =
      (Real.sqrt (N : ℝ))⁻¹ * ∑ i : Fin N, cosineNetworkFeature K0 (θ i) x := rfl

section ExpSumZeroBound

/-- A nontrivial real exponential sum `∑ p : Fin k, c p * exp (-z * t p)` with strictly
increasing exponents `t` cannot vanish at `k` strictly increasing points `z`. -/
theorem expSum_roots_le :
    ∀ (k : ℕ) {t : Fin k → ℝ}, StrictMono t →
      ∀ {c : Fin k → ℝ}, (∃ p, c p ≠ 0) →
        ∀ {z : Fin k → ℝ}, StrictMono z →
          ¬ (∀ q : Fin k, ∑ p : Fin k, c p * Real.exp (-z q * t p) = 0)
  | 0, _, _, _, ⟨p, _⟩, _, _, _ => Fin.elim0 p
  | 1, t, _, c, ⟨p₀, hp₀⟩, z, _, hroot => by
    have h0 := hroot 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
    rw [Subsingleton.elim p₀ 0] at hp₀
    exact mul_ne_zero hp₀ (Real.exp_ne_zero _) h0
  | m + 2, t, ht, c, ⟨p₀, hp₀⟩, z, hz, hroot => by
    let t' : Fin (m + 1) → ℝ := fun j => t j.succ - t 0
    let c' : Fin (m + 1) → ℝ := fun j => -(t j.succ - t 0) * c j.succ
    have ht' : StrictMono t' := fun a b hab =>
      sub_lt_sub_right (ht (Fin.succ_lt_succ_iff.mpr hab)) (t 0)
    have hc' : ∃ j : Fin (m + 1), c' j ≠ 0 := by
      by_contra hall; push Not at hall
      have hc_succ : ∀ j : Fin (m + 1), c j.succ = 0 := fun j => by
        have hpos : 0 < t j.succ - t 0 := sub_pos.mpr (ht (Fin.succ_pos j))
        rcases mul_eq_zero.mp (hall j) with h1 | h2
        · linarith
        · exact h2
      have h0 := hroot 0
      rw [Fin.sum_univ_succ] at h0
      simp only [hc_succ, zero_mul, Finset.sum_const_zero, add_zero] at h0
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right (Real.exp_ne_zero _)
      exact hp₀ (Fin.cases (motive := fun i => c i = 0) hc0 hc_succ p₀)
    let g : ℝ → ℝ := fun x => c 0 + ∑ j : Fin (m + 1), c j.succ * Real.exp (-x * t' j)
    have hg_eq : ∀ x : ℝ,
        g x = Real.exp (x * t 0) * ∑ p : Fin (m + 2), c p * Real.exp (-x * t p) := fun x => by
      rw [Fin.sum_univ_succ, mul_add, mul_left_comm (Real.exp (x * t 0)) (c 0), ← Real.exp_add]
      have he0 : x * t 0 + -x * t 0 = 0 := by ring
      rw [he0, Real.exp_zero, mul_one]
      dsimp only [g]; congr 1
      have hmul : Real.exp (x * t 0) * ∑ i : Fin (m + 1), c i.succ * Real.exp (-x * t i.succ) =
          ∑ i : Fin (m + 1), Real.exp (x * t 0) * (c i.succ * Real.exp (-x * t i.succ)) :=
        Finset.mul_sum Finset.univ
          (fun i : Fin (m + 1) => (c i.succ * Real.exp (-x * t i.succ) : ℝ))
          (Real.exp (x * t 0))
      rw [hmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [t']
      have hexp : -x * (t j.succ - t 0) = x * t 0 + -x * t j.succ := by ring
      rw [hexp, Real.exp_add]; ring
    have hg_root : ∀ q : Fin (m + 2), g (z q) = 0 := fun q => by rw [hg_eq, hroot q, mul_zero]
    have hg_deriv : ∀ x : ℝ,
        HasDerivAt g (∑ j : Fin (m + 1), c' j * Real.exp (-x * t' j)) x := fun x => by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
          HasDerivAt (fun y : ℝ => c j.succ * Real.exp (-y * t' j))
            (c' j * Real.exp (-x * t' j)) x := fun j _ => by
        have hd1 : HasDerivAt (fun y : ℝ => -y * t' j) (-t' j) x := by
          simpa using ((hasDerivAt_id x).neg.mul_const (t' j))
        convert (hd1.exp).const_mul (c j.succ) using 1
        dsimp only [c']; ring
      simpa [g] using (HasDerivAt.sum hterm).const_add (c 0)
    have hrolle : ∀ q : Fin (m + 1), ∃ w ∈ Set.Ioo (z q.castSucc) (z q.succ),
        ∑ j : Fin (m + 1), c' j * Real.exp (-w * t' j) = 0 := fun q =>
      exists_hasDerivAt_eq_zero (hz (Fin.castSucc_lt_succ (i := q)))
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (by rw [hg_root, hg_root]) (fun x _ => hg_deriv x)
    let z' : Fin (m + 1) → ℝ := fun q => Classical.choose (hrolle q)
    have hz'_spec : ∀ q : Fin (m + 1), z' q ∈ Set.Ioo (z q.castSucc) (z q.succ) ∧
        ∑ j : Fin (m + 1), c' j * Real.exp (-z' q * t' j) = 0 :=
      fun q => Classical.choose_spec (hrolle q)
    have hz' : StrictMono z' := fun a b hab =>
      lt_of_lt_of_le (hz'_spec a).1.2 (le_trans (hz.monotone hab) (hz'_spec b).1.1.le)
    exact expSum_roots_le (m + 1) ht' hc' hz' (fun q => (hz'_spec q).2)

end ExpSumZeroBound

section MassDeduplicationAndNullDirection

/-- If a finite-mass kernel `∑ q, α q * exp (-m q * |t|)` with positive weights `α q > 0` is
bounded above on `ℝ`, then all decay rates satisfy `0 ≤ m q`. -/
theorem nonneg_of_bddAbove_completelyMonotoneFiniteMassKernel {r : ℕ} {α m : Fin r → ℝ}
    (hα : ∀ q, 0 < α q)
    (hbdd : BddAbove (Set.range (completelyMonotoneFiniteMassKernel α m))) :
    ∀ q : Fin r, 0 ≤ m q := by
  obtain ⟨B₀, hB₀⟩ := hbdd
  let B : ℝ := max B₀ 0
  have hB : ∀ t : ℝ, completelyMonotoneFiniteMassKernel α m t ≤ B := fun t =>
    le_trans (hB₀ ⟨t, rfl⟩) (le_max_left _ _)
  intro q₀; by_contra hlt; push Not at hlt
  let a : ℝ := -m q₀
  have ha : 0 < a := neg_pos.mpr hlt
  let t : ℝ := max 0 ((B / α q₀ + 1) / a)
  have ht0 : 0 ≤ t := le_max_left _ _
  have hterm_le : α q₀ * Real.exp (a * t) ≤ completelyMonotoneFiniteMassKernel α m t := by
    rw [cmKernel_eq, abs_of_nonneg ht0]
    have hq0 : α q₀ * Real.exp (a * t) = α q₀ * Real.exp (-m q₀ * t) := rfl
    exact Finset.single_le_sum (f := fun q => α q * Real.exp (-m q * t))
      (fun q _ => mul_nonneg (hα q).le (Real.exp_nonneg _)) (Finset.mem_univ q₀)
  have hexp : B / α q₀ + 2 ≤ Real.exp (a * t) := by
    have h2 : B / α q₀ + 1 ≤ t * a := (div_le_iff₀ ha).mp (le_max_right _ _)
    linarith [Real.add_one_le_exp (a * t), show t * a = a * t by ring]
  have hmul : B + 2 * α q₀ ≤ α q₀ * Real.exp (a * t) := by
    have h := mul_le_mul_of_nonneg_left hexp (hα q₀).le
    have heq : B + 2 * α q₀ = α q₀ * (B / α q₀ + 2) := by field_simp [(hα q₀).ne']
    linarith
  linarith [hB t, hα q₀]

/-- Deduplicating repeated decay rates in a bounded finite-mass completely monotone kernel
produces `r'` strictly increasing distinct masses with strictly positive weights. -/
theorem deduplicateMasses {r : ℕ} {α m : Fin r → ℝ}
    (hα : ∀ q, 0 < α q) (hm_pos : ∃ q, 0 < m q) (hm_nonneg : ∀ q, 0 ≤ m q) :
    ∃ (r' : ℕ) (α' m' : Fin r' → ℝ),
      1 ≤ r' ∧ r' ≤ r ∧ (∀ q', 0 < α' q') ∧ StrictMono m' ∧
      (∀ q', 0 ≤ m' q') ∧ (∃ q', 0 < m' q') ∧
      completelyMonotoneFiniteMassKernel α' m' = completelyMonotoneFiniteMassKernel α m := by
  let S : Finset ℝ := Finset.univ.image m
  let r' : ℕ := S.card
  have hr'_pos : 1 ≤ r' := by
    obtain ⟨q₀, _⟩ := hm_pos
    exact Finset.one_le_card.mpr ⟨m q₀, Finset.mem_image_of_mem m (Finset.mem_univ q₀)⟩
  have hr'_le : r' ≤ r := by
    simpa [r', S] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := m))
  let e : Fin r' ≃o S := S.orderIsoOfFin rfl
  let m' : Fin r' → ℝ := fun q' => (e q').1
  let α' : Fin r' → ℝ := fun q' =>
    ∑ q ∈ Finset.univ.filter (fun q : Fin r => m q = m' q'), α q
  refine ⟨r', α', m', hr'_pos, hr'_le, ?_, fun a b hab => e.strictMono hab, ?_, ?_, ?_⟩
  · intro q'
    obtain ⟨q₀, _, hq₀⟩ := Finset.mem_image.mp (e q').2
    exact Finset.sum_pos (fun q _ => hα q) ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
  · intro q'
    obtain ⟨q₀, _, hq₀⟩ := Finset.mem_image.mp (e q').2
    dsimp only [m']; rw [← hq₀]; exact hm_nonneg q₀
  · obtain ⟨q₀, hq₀⟩ := hm_pos
    refine ⟨e.symm ⟨m q₀, Finset.mem_image_of_mem m (Finset.mem_univ q₀)⟩, ?_⟩
    simp [m', hq₀]
  · ext t
    simp only [cmKernel_eq, α']
    have hinner : ∀ q' : Fin r',
        (∑ q ∈ Finset.univ.filter (fun q : Fin r => m q = m' q'), α q) *
          Real.exp (-m' q' * |t|) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin r => m q = m' q'),
          α q * Real.exp (-m q * |t|) := fun q' => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.mp hq).2]
    simp_rw [hinner]
    have hbij : ∑ q' : Fin r',
        ∑ q ∈ Finset.univ.filter (fun q : Fin r => m q = m' q'),
          α q * Real.exp (-m q * |t|) =
        ∑ x ∈ S,
          ∑ q ∈ Finset.univ.filter (fun q : Fin r => m q = x),
            α q * Real.exp (-m q * |t|) :=
      Finset.sum_bij (fun q' _ => (e q').1) (fun q' _ => (e q').2)
        (fun _ _ _ _ hab => e.injective (Subtype.ext hab))
        (fun x hx => ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    rw [hbij]
    exact Finset.sum_fiberwise_of_maps_to
      (fun q _ => Finset.mem_image_of_mem m (Finset.mem_univ q)) _

/-- The reflected two-point matrix `H_{p, p'} = K(t_p + t_{p'})` on positive times `t`. -/
def reflectedTwoPointMatrix {k : ℕ} (K : ℝ → ℝ) (t : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun p p' => K (t p + t p')

/-- Entry evaluation of `reflectedTwoPointMatrix`. -/
@[simp, grind =]
theorem reflectedTwoPointMatrix_apply {k : ℕ} (K : ℝ → ℝ) (t : Fin k → ℝ) (p p' : Fin k) :
    reflectedTwoPointMatrix K t p p' = K (t p + t p') := rfl

/-- Given `r'` masses `m'` and `r' + 1` times `t`, there exists a nonzero coefficient vector `c`
satisfying the mass-by-mass kernel condition `∑ p, c p * exp (-m' q' * t p) = 0`. -/
theorem exists_kernel_condition_vec {r' : ℕ} (m' : Fin r' → ℝ) (t : Fin (r' + 1) → ℝ) :
    ∃ c : Fin (r' + 1) → ℝ, c ≠ 0 ∧
      ∀ q' : Fin r', ∑ p : Fin (r' + 1), c p * Real.exp (-m' q' * t p) = 0 := by
  let L : (Fin (r' + 1) → ℝ) →ₗ[ℝ] (Fin r' → ℝ) :=
    { toFun := fun c q' => ∑ p : Fin (r' + 1), c p * Real.exp (-m' q' * t p)
      map_add' := fun c₁ c₂ => by ext q'; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext q'; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker L
    have hle := Submodule.finrank_le (LinearMap.range L)
    simp only [Module.finrank_pi, Fintype.card_fin] at hdim hle; omega
  have hne_bot : LinearMap.ker L ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c, hker, hc⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  exact ⟨c, hc, fun q' => congrFun (LinearMap.mem_ker.mp hker) q'⟩

/-- Any vector `c` satisfying the kernel condition lies in the kernel of the reflected
two-point matrix `H_{p, p'} = K(t_p + t_{p'})` on positive times `t_p > 0`. -/
theorem reflectedTwoPointMatrix_mulVec_eq_zero {r r' : ℕ}
    {α m : Fin r → ℝ} {α' m' : Fin r' → ℝ} {t : Fin (r' + 1) → ℝ} {c : Fin (r' + 1) → ℝ}
    (ht : ∀ p, 0 < t p)
    (hKeq : completelyMonotoneFiniteMassKernel α' m' = completelyMonotoneFiniteMassKernel α m)
    (hker : ∀ q' : Fin r', ∑ p : Fin (r' + 1), c p * Real.exp (-m' q' * t p) = 0) :
    reflectedTwoPointMatrix (completelyMonotoneFiniteMassKernel α m) t *ᵥ c = 0 := by
  ext p
  rw [mulVec, dotProduct, Pi.zero_apply]
  have hterm : ∀ p' : Fin (r' + 1),
      reflectedTwoPointMatrix (completelyMonotoneFiniteMassKernel α m) t p p' * c p' =
      ∑ q' : Fin r',
        α' q' * Real.exp (-m' q' * t p) * (c p' * Real.exp (-m' q' * t p')) := fun p' => by
    rw [reflectedTwoPointMatrix_apply, ← hKeq, cmKernel_eq,
      abs_of_pos (add_pos (ht p) (ht p')), Finset.sum_mul]
    refine Finset.sum_congr rfl fun q' _ => ?_
    have hexp : -m' q' * (t p + t p') = -m' q' * t p + -m' q' * t p' := by ring
    rw [hexp, Real.exp_add]; ring
  have hsum1 : ∑ p' : Fin (r' + 1),
      reflectedTwoPointMatrix (completelyMonotoneFiniteMassKernel α m) t p p' * c p' =
      ∑ p' : Fin (r' + 1), ∑ q' : Fin r',
        α' q' * Real.exp (-m' q' * t p) * (c p' * Real.exp (-m' q' * t p')) :=
    Finset.sum_congr rfl fun p' _ => hterm p'
  rw [hsum1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun q' _ => ?_
  have hmul : ∑ p' : Fin (r' + 1),
      α' q' * Real.exp (-m' q' * t p) * (c p' * Real.exp (-m' q' * t p')) =
      (α' q' * Real.exp (-m' q' * t p)) *
        ∑ p' : Fin (r' + 1), c p' * Real.exp (-m' q' * t p') :=
    (Finset.mul_sum Finset.univ (fun p' : Fin (r' + 1) => (c p' * Real.exp (-m' q' * t p') : ℝ))
      (α' q' * Real.exp (-m' q' * t p))).symm
  rw [hmul, hker q', mul_zero]

/-- Once `r' + 1` distinct positive times are included, the reflected two-point matrix has
minimum Rayleigh quotient `λ_min(H) = 0`. -/
theorem minRayleigh_reflectedTwoPointMatrix_eq_zero {r r' : ℕ}
    {α m : Fin r → ℝ} {α' m' : Fin r' → ℝ} {t : Fin (r' + 1) → ℝ} {c : Fin (r' + 1) → ℝ}
    (hα' : ∀ q', 0 < α' q') (ht : ∀ p, 0 < t p) (hc : c ≠ 0)
    (hKeq : completelyMonotoneFiniteMassKernel α' m' = completelyMonotoneFiniteMassKernel α m)
    (hker : ∀ q' : Fin r', ∑ p : Fin (r' + 1), c p * Real.exp (-m' q' * t p) = 0) :
    minRayleigh (reflectedTwoPointMatrix (completelyMonotoneFiniteMassKernel α m) t) = 0 := by
  let H := reflectedTwoPointMatrix (completelyMonotoneFiniteMassKernel α m) t
  have hnonneg : ∀ w : Fin (r' + 1) → ℝ, 0 ≤ ∑ p, ∑ p', w p * H p p' * w p' := fun w => by
    have h1 : ∀ p p' : Fin (r' + 1), w p * H p p' * w p' = ∑ q' : Fin r',
        α' q' * ((w p * Real.exp (-m' q' * t p)) * (w p' * Real.exp (-m' q' * t p'))) := by
      intro p p'; dsimp only [H]
      rw [reflectedTwoPointMatrix_apply, ← hKeq, cmKernel_eq,
        abs_of_pos (add_pos (ht p) (ht p')), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      have hexp : -m' q' * (t p + t p') = -m' q' * t p + -m' q' * t p' := by ring
      rw [hexp, Real.exp_add]; ring
    simp_rw [h1]
    have hcomm1 : ∀ p : Fin (r' + 1),
        (∑ p' : Fin (r' + 1), ∑ q' : Fin r',
          α' q' * ((w p * Real.exp (-m' q' * t p)) * (w p' * Real.exp (-m' q' * t p')))) =
        ∑ q' : Fin r', ∑ p' : Fin (r' + 1),
          α' q' * ((w p * Real.exp (-m' q' * t p)) * (w p' * Real.exp (-m' q' * t p'))) :=
      fun _ => Finset.sum_comm
    simp_rw [hcomm1]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun q' _ => ?_
    have hfactor : ∑ p : Fin (r' + 1), ∑ p' : Fin (r' + 1),
        α' q' * ((w p * Real.exp (-m' q' * t p)) * (w p' * Real.exp (-m' q' * t p'))) =
        α' q' * ((∑ p : Fin (r' + 1), w p * Real.exp (-m' q' * t p)) *
          (∑ p' : Fin (r' + 1), w p' * Real.exp (-m' q' * t p'))) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    rw [hfactor]
    exact mul_nonneg (hα' q').le (mul_self_nonneg _)
  have hc_zero : rayleighQuotient H c = 0 := by
    rw [rayleighQuotient_eq]
    have hmul : H *ᵥ c = 0 := reflectedTwoPointMatrix_mulVec_eq_zero ht hKeq hker
    have h1 : ∀ p, ∑ p', c p * H p p' * c p' = c p * (H *ᵥ c) p := fun p => by
      rw [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => by ring
    simp_rw [h1, hmul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div]
  have hbdd : BddBelow {r : ℝ | ∃ w : Fin (r' + 1) → ℝ, w ≠ 0 ∧ rayleighQuotient H w = r} :=
    ⟨0, by
      rintro _ ⟨w, _, rfl⟩
      exact div_nonneg (hnonneg w) (Finset.sum_nonneg fun p _ => sq_nonneg _)⟩
  rw [minRayleigh_eq, ite_eq_right (Nat.succ_ne_zero r')]
  exact le_antisymm (csInf_le hbdd ⟨c, hc, hc_zero⟩)
    (le_csInf ⟨0, c, hc, hc_zero⟩ fun _ ⟨w, _, hr⟩ => by
      rw [← hr]; exact div_nonneg (hnonneg w) (Finset.sum_nonneg fun p _ => sq_nonneg _))

end MassDeduplicationAndNullDirection

section TwoDimOSRestriction

/-- The `2 × 2` Osterwalder–Schrader Gram matrix of the width-`N` cosine network restricted to
`span {v, ψ}`, where `v = ∑ p, c p f_N(t_p)` and `ψ = f_N(t_0)² f_N(T)`. -/
def cosineNetworkTwoDimOSMatrix (N : ℕ) (K0 : ℝ) (ρ : Measure ℝ)
    {m : ℕ} (c : Fin (m + 1) → ℝ) (t : Fin (m + 1) → ℝ) (T : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let v : (Fin N → ℝ × ℝ) → ℝ := fun θ =>
    ∑ p : Fin (m + 1), c p * cosineNetworkField N K0 θ (t p)
  let vRefl : (Fin N → ℝ × ℝ) → ℝ := fun θ =>
    ∑ p : Fin (m + 1), c p * cosineNetworkField N K0 θ (-t p)
  let psi : (Fin N → ℝ × ℝ) → ℝ := fun θ =>
    cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T
  let psiRefl : (Fin N → ℝ × ℝ) → ℝ := fun θ =>
    cosineNetworkField N K0 θ (-t 0) ^ 2 * cosineNetworkField N K0 θ (-T)
  Matrix.of ![![∫ θ, vRefl θ * v θ ∂(cosineNetworkMeasure N ρ),
                ∫ θ, vRefl θ * psi θ ∂(cosineNetworkMeasure N ρ)],
              ![∫ θ, psiRefl θ * v θ ∂(cosineNetworkMeasure N ρ),
                ∫ θ, psiRefl θ * psi θ ∂(cosineNetworkMeasure N ρ)]]

/-- Unfolding lemma for `cosineNetworkTwoDimOSMatrix`. -/
theorem cosineNetworkTwoDimOSMatrix_def (N : ℕ) (K0 : ℝ) (ρ : Measure ℝ)
    {m : ℕ} (c : Fin (m + 1) → ℝ) (t : Fin (m + 1) → ℝ) (T : ℝ) :
    cosineNetworkTwoDimOSMatrix N K0 ρ c t T =
      let v : (Fin N → ℝ × ℝ) → ℝ := fun θ =>
        ∑ p : Fin (m + 1), c p * cosineNetworkField N K0 θ (t p)
      let vRefl : (Fin N → ℝ × ℝ) → ℝ := fun θ =>
        ∑ p : Fin (m + 1), c p * cosineNetworkField N K0 θ (-t p)
      let psi : (Fin N → ℝ × ℝ) → ℝ := fun θ =>
        cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T
      let psiRefl : (Fin N → ℝ × ℝ) → ℝ := fun θ =>
        cosineNetworkField N K0 θ (-t 0) ^ 2 * cosineNetworkField N K0 θ (-T)
      Matrix.of ![![∫ θ, vRefl θ * v θ ∂(cosineNetworkMeasure N ρ),
                    ∫ θ, vRefl θ * psi θ ∂(cosineNetworkMeasure N ρ)],
                  ![∫ θ, psiRefl θ * v θ ∂(cosineNetworkMeasure N ρ),
                    ∫ θ, psiRefl θ * psi θ ∂(cosineNetworkMeasure N ρ)]] := rfl

private theorem continuous_finset_prod_apply {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : α => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem integrable_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : α => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_cosineNetworkField_prod {N : ℕ} (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (K0 : ℝ) {k : ℕ} (x : Fin k → ℝ) :
    Integrable (fun θ : Fin N → ℝ × ℝ => ∏ a : Fin k, cosineNetworkField N K0 θ (x a))
      (cosineNetworkMeasure N ρ) := by
  let B : ℝ := (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ) * Real.sqrt (2 * K0))
  have hB : 0 ≤ B := by positivity
  have hcont : Continuous (fun θ : Fin N → ℝ × ℝ =>
      ∏ a : Fin k, cosineNetworkField N K0 θ (x a)) :=
    continuous_finset_prod_apply Finset.univ _ fun a _ => by
      simp only [cosineNetworkField_eq, cosineNetworkFeature_eq]; fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable (B ^ k) (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  have hb : ∀ a : Fin k, |cosineNetworkField N K0 θ (x a)| ≤ B := fun a => by
    rw [cosineNetworkField_eq, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ i : Fin N, cosineNetworkFeature K0 (θ i) (x a)|
        ≤ ∑ i : Fin N, |cosineNetworkFeature K0 (θ i) (x a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, Real.sqrt (2 * K0) :=
          Finset.sum_le_sum fun i _ => abs_cosineNetworkFeature_le K0 (θ i) (x a)
      _ = (N : ℝ) * Real.sqrt (2 * K0) := by simp
  calc ∏ a : Fin k, |cosineNetworkField N K0 θ (x a)|
      ≤ ∏ _a : Fin k, B :=
        finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => abs_nonneg _) (fun a _ => hb a)
    _ = B ^ k := by simp

private theorem integrable_cosineNetworkField_four {N : ℕ} (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (K0 x₁ x₂ x₃ x₄ : ℝ) :
    Integrable (fun θ : Fin N → ℝ × ℝ =>
      cosineNetworkField N K0 θ x₁ * cosineNetworkField N K0 θ x₂ *
        cosineNetworkField N K0 θ x₃ * cosineNetworkField N K0 θ x₄)
      (cosineNetworkMeasure N ρ) :=
  (integrable_cosineNetworkField_prod (N := N) ρ K0 ![x₁, x₂, x₃, x₄]).congr
    (ae_of_all _ fun θ => by simp [Fin.prod_univ_four, mul_assoc])

/-- Exact termination at `1/N²` for any six-point correlator of the cosine network. -/
private theorem cosineNetwork_sixPoint_poly (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (K0 : ℝ) (x : Fin 6 → ℝ) :
    ∃ A₁ A₂ A₃ : ℝ, ∀ {N : ℕ}, 1 ≤ N →
      ∫ θ, (∏ a : Fin 6, cosineNetworkField N K0 θ (x a)) ∂(cosineNetworkMeasure N ρ) =
        A₃ + (N : ℝ)⁻¹ * (A₂ - 3 * A₃) + ((N : ℝ) ^ 2)⁻¹ * (A₁ - A₂ + 2 * A₃) := by
  let μ₀ := ρ.prod uniformTwoPiMeasure
  have : IsProbabilityMeasure μ₀ := inferInstance
  let M_sub : Finset (Fin 6) → ℝ := fun S =>
    ∫ wb, ∏ a ∈ S, cosineNetworkFeature K0 wb (x a) ∂μ₀
  have hM_sub_one : ∀ a : Fin 6, M_sub {a} = 0 := fun a => by
    simp only [M_sub, Finset.prod_singleton]; exact singleFeature_mean_eq_zero ρ K0 (x a)
  let W : ∀ k : ℕ, (Fin 6 → Fin k) → ℝ := fun k tup₀ =>
    ∏ j : Fin k, M_sub (Finset.univ.filter (fun a : Fin 6 => tup₀ a = j))
  let C : ℕ → ℝ := fun k =>
    ∑ tup₀ ∈ Finset.univ.filter (fun tup₀ : Fin 6 → Fin k => Function.Surjective tup₀), W k tup₀
  refine ⟨C 1, C 2 / 2, C 3 / 6, ?_⟩
  intro N hN
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hexp : ∀ θ : Fin N → ℝ × ℝ,
      (∏ a : Fin 6, cosineNetworkField N K0 θ (x a)) =
        ((N : ℝ) ^ 3)⁻¹ * ∑ tup : Fin 6 → Fin N,
          ∏ a : Fin 6, cosineNetworkFeature K0 (θ (tup a)) (x a) := fun θ => by
    simp only [cosineNetworkField_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : ((Real.sqrt (N : ℝ))⁻¹) ^ 6 = ((N : ℝ) ^ 3)⁻¹ := by
      have hs : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc ((Real.sqrt (N : ℝ))⁻¹) ^ 6 = ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) ^ 3)⁻¹ := by ring
        _ = ((N : ℝ) ^ 3)⁻¹ := by rw [hs]
    rw [hpow, Fintype.prod_sum]
  have hint_tup : ∀ tup : Fin 6 → Fin N, Integrable (fun θ : Fin N → ℝ × ℝ =>
      ∏ a : Fin 6, cosineNetworkFeature K0 (θ (tup a)) (x a)) (cosineNetworkMeasure N ρ) :=
    fun tup => Integrable.of_bound
      (continuous_finset_prod_apply Finset.univ _ fun a _ => by
        simp only [cosineNetworkFeature_eq]; fun_prop).aestronglyMeasurable
      (Real.sqrt (2 * K0) ^ 6) (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        calc ∏ a : Fin 6, |cosineNetworkFeature K0 (θ (tup a)) (x a)|
            ≤ ∏ _a : Fin 6, Real.sqrt (2 * K0) := finset_prod_le_prod_nonneg Finset.univ _ _
                (fun _ _ => abs_nonneg _)
                (fun a _ => abs_cosineNetworkFeature_le K0 (θ (tup a)) (x a))
          _ = Real.sqrt (2 * K0) ^ 6 := by simp)
  have htup_int : ∀ tup : Fin 6 → Fin N,
      ∫ θ, (∏ a : Fin 6, cosineNetworkFeature K0 (θ (tup a)) (x a))
          ∂(cosineNetworkMeasure N ρ) =
        ∏ i : Fin N, M_sub (Finset.univ.filter (fun a : Fin 6 => tup a = i)) := fun tup => by
    let fac : Fin N → (ℝ × ℝ) → ℝ := fun i wb =>
      ∏ a ∈ Finset.univ.filter (fun a : Fin 6 => tup a = i), cosineNetworkFeature K0 wb (x a)
    have hprod_eq : (fun θ : Fin N → ℝ × ℝ =>
        ∏ a : Fin 6, cosineNetworkFeature K0 (θ (tup a)) (x a)) =
        fun θ => ∏ i : Fin N, fac i (θ i) := by
      ext θ; dsimp only [fac]
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin N))) (g := tup) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    rw [hprod_eq, cosineNetworkMeasure_eq]
    exact MeasureTheory.integral_fintype_prod_eq_prod fac
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun tup _ => hint_tup tup]
  simp_rw [htup_int]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset (Fin N))))
    (g := fun tup : Fin 6 → Fin N => Finset.univ.image tup) (fun _ _ => Finset.mem_univ _)]
  have hS_val : ∀ S : Finset (Fin N),
      (∑ tup ∈ Finset.univ.filter (fun tup : Fin 6 → Fin N => Finset.univ.image tup = S),
        ∏ i : Fin N, M_sub (Finset.univ.filter (fun a : Fin 6 => tup a = i))) =
      if S.card = 1 then C 1 else if S.card = 2 then C 2 else if S.card = 3 then C 3 else 0 := by
    intro S
    by_cases hS0 : S.card = 0
    · obtain rfl := Finset.card_eq_zero.mp hS0
      simp only [Finset.card_empty, zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat]
      refine Finset.sum_eq_zero fun tup htup => ?_
      have hemp_univ : (Finset.univ : Finset (Fin 6)) ≠ ∅ := Finset.univ_nonempty.ne_empty
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.image_eq_empty, hemp_univ,
        and_false] at htup
    by_cases hS4 : 4 ≤ S.card
    · simp only [show S.card ≠ 1 by omega, show S.card ≠ 2 by omega,
        show S.card ≠ 3 by omega, ↓reduceIte]
      refine Finset.sum_eq_zero fun tup htup => ?_
      have himg : Finset.univ.image tup = S := (Finset.mem_filter.mp htup).2
      have hsum_card : ∑ i ∈ S, (Finset.univ.filter (fun a : Fin 6 => tup a = i)).card = 6 := by
        rw [← Finset.card_biUnion (fun i _ j _ hij =>
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => hij (h1.symm.trans h2))]
        have hunion : S.biUnion (fun i => Finset.univ.filter (fun a : Fin 6 => tup a = i)) =
            Finset.univ := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨tup a, himg ▸ Finset.mem_image_of_mem tup (Finset.mem_univ a), rfl⟩
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      have hex_one : ∃ i ∈ S, (Finset.univ.filter (fun a : Fin 6 => tup a = i)).card = 1 := by
        by_contra hall2; push Not at hall2
        have hge2 : ∀ i ∈ S, 2 ≤ (Finset.univ.filter (fun a : Fin 6 => tup a = i)).card := by
          intro i hi
          have hne0 : (Finset.univ.filter (fun a : Fin 6 => tup a = i)).card ≠ 0 := by
            rw [Finset.card_ne_zero]; rw [← himg] at hi
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
          have hne1 := hall2 i hi; omega
        have hle := Finset.sum_le_sum hge2
        simp only [Finset.sum_const, smul_eq_mul] at hle; omega
      obtain ⟨i₀, _, hi₀_card⟩ := hex_one
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hi₀_card
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [ha₀, hM_sub_one a₀]
    · have h123 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
      let k : ℕ := S.card
      let e : Fin k ≃o S := S.orderIsoOfFin rfl
      have hbij_tup :
          (∑ tup ∈ Finset.univ.filter (fun tup : Fin 6 → Fin N => Finset.univ.image tup = S),
            ∏ i : Fin N, M_sub (Finset.univ.filter (fun a : Fin 6 => tup a = i))) = C k := by
        dsimp only [C, W]
        refine Finset.sum_bij (fun tup htup => fun a : Fin 6 => e.symm ⟨tup a,
          (Finset.mem_filter.mp htup).2 ▸ Finset.mem_image_of_mem tup (Finset.mem_univ a)⟩)
          ?_ ?_ ?_ ?_
        · intro tup htup
          have himg : Finset.univ.image tup = S := (Finset.mem_filter.mp htup).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun j => ?_⟩
          have hej : (e j).1 ∈ Finset.univ.image tup := by rw [himg]; exact (e j).2
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hej
          exact ⟨a, by rw [e.symm_apply_eq]; exact Subtype.ext ha⟩
        · intro tup₁ _ tup₂ _ h; ext a
          have ha := congrArg (fun f => (e (f a)).1) h
          dsimp only at ha; simp only [OrderIso.apply_symm_apply] at ha
          exact congrArg Fin.val ha
        · intro tup₀ htup₀
          have hsurj : Function.Surjective tup₀ := (Finset.mem_filter.mp htup₀).2
          let tup : Fin 6 → Fin N := fun a => (e (tup₀ a)).1
          have himg : Finset.univ.image tup = S := by
            ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, tup]
            refine ⟨by rintro ⟨a, rfl⟩; exact (e (tup₀ a)).2, fun hi => ?_⟩
            obtain ⟨a, ha⟩ := hsurj (e.symm ⟨i, hi⟩)
            exact ⟨a, by rw [ha]; simp⟩
          exact ⟨tup, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg⟩, by ext a; simp [tup]⟩
        · intro tup htup
          have himg : Finset.univ.image tup = S := (Finset.mem_filter.mp htup).2
          rw [← Finset.prod_subset (Finset.subset_univ S)]
          · symm
            refine Finset.prod_bij (fun j _ => (e j).1) (fun j _ => (e j).2)
              (fun _ _ _ _ hab => e.injective (Subtype.ext hab))
              (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun j _ => ?_)
            congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [e.symm_apply_eq, Subtype.ext_iff]
          · intro i _ hiS
            have hemp : Finset.univ.filter (fun a : Fin 6 => tup a = i) = ∅ := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              rintro rfl; exact hiS (himg ▸ Finset.mem_image_of_mem tup (Finset.mem_univ a))
            rw [hemp]; simp [M_sub]
      rcases h123 with h1 | h2 | h3
      · simp [h1, hbij_tup, k]
      · simp [h2, hbij_tup, k]
      · simp [h3, hbij_tup, k]
  simp_rw [hS_val]
  have hsum_S : ∑ S : Finset (Fin N),
      (if S.card = 1 then C 1 else if S.card = 2 then C 2 else if S.card = 3 then C 3 else 0) =
      (N.choose 1 : ℝ) * C 1 + (N.choose 2 : ℝ) * C 2 + (N.choose 3 : ℝ) * C 3 := by
    have hsplit : ∀ S : Finset (Fin N),
        (if S.card = 1 then C 1 else if S.card = 2 then C 2 else if S.card = 3 then C 3 else 0) =
        (if S.card = 1 then C 1 else 0) + (if S.card = 2 then C 2 else 0) +
          (if S.card = 3 then C 3 else 0) := fun S => by split_ifs <;> simp_all
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hcnt : ∀ k : ℕ, (∑ S : Finset (Fin N), if S.card = k then C k else 0) =
        (N.choose k : ℝ) * C k := fun k => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
      have hcard :
          (Finset.univ.filter (fun S : Finset (Fin N) => S.card = k)).card = N.choose k := by
        rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard
    rw [hcnt 1, hcnt 2, hcnt 3]
  rw [hsum_S]
  have hc1 : (N.choose 1 : ℝ) = (N : ℝ) := by simp
  have hc2 : (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hsub : ((N * (N - 1) / 2 : ℕ) : ℝ) * 2 = ((N * (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd
    rw [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one] at hsub; linarith
  have hc3 : (N.choose 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
    have h3 : N.choose 3 * 6 = N * (N - 1) * (N - 2) := by
      have := Nat.descFactorial_eq_factorial_mul_choose N 3
      simp [Nat.descFactorial_succ, Nat.factorial] at this; linarith
    have h3r : (N.choose 3 : ℝ) * 6 = ((N * (N - 1) * (N - 2) : ℕ) : ℝ) := by exact_mod_cast h3
    by_cases hN2 : 2 ≤ N
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_sub hN2,
        Nat.cast_one, Nat.cast_two] at h3r; linarith
    · obtain rfl : N = 1 := by omega
      norm_num at h3r ⊢; linarith
  rw [hc1, hc2, hc3]; field_simp [hNne]; ring

/-- On `span {v, ψ}`, the `2 × 2` Osterwalder–Schrader Gram matrix terminates at `1/N²`, has
vanishing `(0, 0)` and `E_{00}, E_{01}, E_{10}` entries, and has off-diagonal `1/N` coupling
`D_{01} = (K₀ / 2) ∑ q', α'_{q'} exp(-m'_{q'} (T - 2 t₀)) ∑ p, c_p exp(m'_{q'} t_p)`. -/
theorem cosineNetworkTwoDimOSMatrix_decomposition
    {r r' : ℕ} {α m : Fin r → ℝ} {α' m' : Fin r' → ℝ}
    {t : Fin (r' + 1) → ℝ} {c : Fin (r' + 1) → ℝ} {T K0 : ℝ}
    (hK0_nonneg : 0 ≤ K0) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hK : ∀ u : ℝ, K0 * ∫ w, Real.cos (w * u) ∂ρ = completelyMonotoneFiniteMassKernel α m u)
    (hKeq : completelyMonotoneFiniteMassKernel α' m' = completelyMonotoneFiniteMassKernel α m)
    (hker : ∀ q' : Fin r', ∑ p : Fin (r' + 1), c p * Real.exp (-m' q' * t p) = 0)
    (ht0 : 0 < t 0) (ht_mono : StrictMono t) (hT : t (Fin.last r') + 2 * t 0 < T) :
    ∃ A_inf D E : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ N : ℕ, 1 ≤ N →
        cosineNetworkTwoDimOSMatrix N K0 ρ c t T =
          A_inf + (N : ℝ)⁻¹ • D + ((N : ℝ) ^ 2)⁻¹ • E) ∧
      A_inf 0 0 = 0 ∧ A_inf 0 1 = 0 ∧ A_inf 1 0 = 0 ∧
      D 0 0 = 0 ∧ E 0 0 = 0 ∧ E 0 1 = 0 ∧ E 1 0 = 0 ∧
      D 0 1 = (K0 / 2) * ∑ q' : Fin r',
        α' q' * Real.exp (-m' q' * (T - 2 * t 0)) *
          (∑ p : Fin (r' + 1), c p * Real.exp (m' q' * t p)) ∧
      D 1 0 = D 0 1 := by
  let K : ℝ → ℝ := completelyMonotoneFiniteMassKernel α m
  have hK_even : ∀ u : ℝ, K (-u) = K u := fun u => by
    simp [K, cmKernel_eq, abs_neg]
  have hK0_eq : K0 = K 0 := by simpa [K] using hK 0
  have ht_pos : ∀ p : Fin (r' + 1), 0 < t p := fun p =>
    lt_of_lt_of_le ht0 (ht_mono.monotone (Fin.zero_le p))
  have hker_K : ∀ s : ℝ, 0 < s → ∑ p : Fin (r' + 1), c p * K (t p + s) = 0 := fun s hs => by
    have hterm : ∀ p : Fin (r' + 1), c p * K (t p + s) =
        ∑ q' : Fin r', α' q' * Real.exp (-m' q' * s) * (c p * Real.exp (-m' q' * t p)) :=
      fun p => by
        dsimp only [K]; rw [← hKeq, cmKernel_eq,
          abs_of_pos (add_pos (ht_pos p) hs), Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        have hexp : -m' q' * (t p + s) = -m' q' * s + -m' q' * t p := by ring
        rw [hexp, Real.exp_add]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [← Finset.mul_sum, hker q', mul_zero]
  let d01 : ℝ := (K0 / 2) * ∑ q' : Fin r',
    α' q' * Real.exp (-m' q' * (T - 2 * t 0)) *
      (∑ p : Fin (r' + 1), c p * Real.exp (m' q' * t p))
  obtain ⟨A₁, A₂, A₃, h6pt⟩ := cosineNetwork_sixPoint_poly ρ K0 ![-t 0, -t 0, -T, t 0, t 0, T]
  let A_inf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, A₃]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, d01], ![d01, A₂ - 3 * A₃]]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, A₁ - A₂ + 2 * A₃]]
  refine ⟨A_inf, D, E, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro N hN
  have h00 : cosineNetworkTwoDimOSMatrix N K0 ρ c t T 0 0 = 0 := by
    rw [cosineNetworkTwoDimOSMatrix_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    have hint2 : ∀ p p' : Fin (r' + 1), Integrable (fun θ : Fin N → ℝ × ℝ =>
        (c p * cosineNetworkField N K0 θ (-t p)) * (c p' * cosineNetworkField N K0 θ (t p')))
        (cosineNetworkMeasure N ρ) := fun p p' =>
      ((integrable_cosineNetworkField_prod (N := N) ρ K0 ![-t p, t p']).const_mul
        (c p * c p')).congr (ae_of_all _ fun θ => by
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    have hexp : ∀ θ : Fin N → ℝ × ℝ,
        (∑ p : Fin (r' + 1), c p * cosineNetworkField N K0 θ (-t p)) *
          (∑ p' : Fin (r' + 1), c p' * cosineNetworkField N K0 θ (t p')) =
        ∑ p : Fin (r' + 1), ∑ p' : Fin (r' + 1),
          (c p * cosineNetworkField N K0 θ (-t p)) *
            (c p' * cosineNetworkField N K0 θ (t p')) := fun θ => Finset.sum_mul_sum _ _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun p _ =>
      integrable_finset_sum_apply _ Finset.univ _ fun p' _ => hint2 p p']
    simp_rw [integral_finsetSum Finset.univ fun p' _ => hint2 _ p']
    have hpair : ∀ p p' : Fin (r' + 1),
        ∫ θ, (c p * cosineNetworkField N K0 θ (-t p)) *
            (c p' * cosineNetworkField N K0 θ (t p')) ∂(cosineNetworkMeasure N ρ) =
          c p * (c p' * K (t p + t p')) := fun p p' => by
      have hmul : (fun θ : Fin N → ℝ × ℝ =>
          (c p * cosineNetworkField N K0 θ (-t p)) * (c p' * cosineNetworkField N K0 θ (t p'))) =
          fun θ => (c p * c p') *
            (cosineNetworkField N K0 θ (-t p) * cosineNetworkField N K0 θ (t p')) := by ext θ; ring
      rw [hmul, integral_const_mul, cosineNetwork_twoPointFn_eq ρ hN hK0_nonneg, hK]
      have harg : -t p - t p' = -(t p + t p') := by ring
      rw [harg]; change c p * c p' * K (-(t p + t p')) = c p * (c p' * K (t p + t p'))
      rw [hK_even]; ring
    simp_rw [hpair]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hinner : ∑ p' : Fin (r' + 1), c p * (c p' * K (t p + t p')) =
        c p * ∑ p' : Fin (r' + 1), c p' * K (t p' + t p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ => by rw [add_comm (t p) (t p')]
    rw [hinner, hker_K (t p) (ht_pos p), mul_zero]
  have h01 : cosineNetworkTwoDimOSMatrix N K0 ρ c t T 0 1 = (N : ℝ)⁻¹ * d01 := by
    rw [cosineNetworkTwoDimOSMatrix_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hint4 : ∀ p : Fin (r' + 1), Integrable (fun θ : Fin N → ℝ × ℝ =>
        (c p * cosineNetworkField N K0 θ (-t p)) *
          (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T))
        (cosineNetworkMeasure N ρ) := fun p =>
      ((integrable_cosineNetworkField_four (N := N) ρ K0 (-t p) (t 0) (t 0) T).const_mul
        (c p)).congr (ae_of_all _ fun θ => by ring)
    have hexp : ∀ θ : Fin N → ℝ × ℝ,
        (∑ p : Fin (r' + 1), c p * cosineNetworkField N K0 θ (-t p)) *
          (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T) =
        ∑ p : Fin (r' + 1), (c p * cosineNetworkField N K0 θ (-t p)) *
          (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T) := fun θ =>
      Finset.sum_mul _ _ _
    simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun p _ => hint4 p]
    have hp_val : ∀ p : Fin (r' + 1),
        ∫ θ, (c p * cosineNetworkField N K0 θ (-t p)) *
            (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T)
            ∂(cosineNetworkMeasure N ρ) =
          c p * (2 * K (t p + t 0) * K (T - t 0) + K (t p + T) * K 0) +
            (N : ℝ)⁻¹ * (c p * ((K0 / 2) * K (T - t p - 2 * t 0) -
              2 * K (t p + t 0) * K (T - t 0))) := fun p => by
      have hmul : (fun θ : Fin N → ℝ × ℝ =>
          (c p * cosineNetworkField N K0 θ (-t p)) *
            (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T)) =
          fun θ => c p * (cosineNetworkField N K0 θ (-t p) * cosineNetworkField N K0 θ (t 0) *
            cosineNetworkField N K0 θ (t 0) * cosineNetworkField N K0 θ T) := by ext θ; ring
      rw [hmul, integral_const_mul, cosineNetwork_fourPoint_eq ρ hN hK0_nonneg]; simp_rw [hK]
      have hconn := cosineNetwork_connectedFourPoint_special K hK_even K0 (t p) (t 0) T
      dsimp only at hconn
      have hG : K (-t p - t 0) * K (t 0 - T) + K (-t p - t 0) * K (t 0 - T) +
          K (-t p - T) * K (t 0 - t 0) =
          2 * K (t p + t 0) * K (T - t 0) + K (t p + T) * K 0 := by
        have a1 : -t p - t 0 = -(t p + t 0) := by ring
        have a2 : t 0 - T = -(T - t 0) := by ring
        have a3 : -t p - T = -(t p + T) := by ring
        have a4 : t 0 - t 0 = 0 := by ring
        rw [a1, a2, a3, a4, hK_even, hK_even, hK_even]; ring
      rw [hconn, hG, ← hK0_eq]; ring
    simp_rw [hp_val, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hG_sum : ∑ p : Fin (r' + 1),
        c p * (2 * K (t p + t 0) * K (T - t 0) + K (t p + T) * K 0) = 0 := by
      have hsplit : ∀ p : Fin (r' + 1),
          c p * (2 * K (t p + t 0) * K (T - t 0) + K (t p + T) * K 0) =
          (2 * K (T - t 0)) * (c p * K (t p + t 0)) + K 0 * (c p * K (t p + T)) := fun p => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hker_K (t 0) ht0, hker_K T (by linarith [ht_pos (Fin.last r')]),
        mul_zero, mul_zero, add_zero]
    have hD_sum : ∑ p : Fin (r' + 1),
        c p * ((K0 / 2) * K (T - t p - 2 * t 0) - 2 * K (t p + t 0) * K (T - t 0)) = d01 := by
      have hsplit : ∀ p : Fin (r' + 1),
          c p * ((K0 / 2) * K (T - t p - 2 * t 0) - 2 * K (t p + t 0) * K (T - t 0)) =
          (K0 / 2) * (c p * K (T - t p - 2 * t 0)) -
            (2 * K (T - t 0)) * (c p * K (t p + t 0)) := fun p => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hker_K (t 0) ht0,
        mul_zero, sub_zero]
      congr 1
      have hterm : ∀ p : Fin (r' + 1), c p * K (T - t p - 2 * t 0) =
          ∑ q' : Fin r', α' q' * Real.exp (-m' q' * (T - 2 * t 0)) *
            (c p * Real.exp (m' q' * t p)) := fun p => by
        have hpos_arg : 0 < T - t p - 2 * t 0 := by
          linarith [ht_mono.monotone (Fin.le_last p)]
        dsimp only [K]; rw [← hKeq, cmKernel_eq,
          abs_of_pos hpos_arg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        have hexp : -m' q' * (T - t p - 2 * t 0) = -m' q' * (T - 2 * t 0) + m' q' * t p := by ring
        rw [hexp, Real.exp_add]; ring
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => by rw [← Finset.mul_sum]
    rw [hG_sum, hD_sum, zero_add]
  have h10 : cosineNetworkTwoDimOSMatrix N K0 ρ c t T 1 0 = (N : ℝ)⁻¹ * d01 := by
    rw [← h01, cosineNetworkTwoDimOSMatrix_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hint_lhs : ∀ p : Fin (r' + 1), Integrable (fun θ : Fin N → ℝ × ℝ =>
        (cosineNetworkField N K0 θ (-t 0) ^ 2 * cosineNetworkField N K0 θ (-T)) *
          (c p * cosineNetworkField N K0 θ (t p))) (cosineNetworkMeasure N ρ) := fun p =>
      ((integrable_cosineNetworkField_four (N := N) ρ K0 (-t 0) (-t 0) (-T) (t p)).const_mul
        (c p)).congr (ae_of_all _ fun θ => by ring)
    have hint_rhs : ∀ p : Fin (r' + 1), Integrable (fun θ : Fin N → ℝ × ℝ =>
        (c p * cosineNetworkField N K0 θ (-t p)) *
          (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T))
        (cosineNetworkMeasure N ρ) := fun p =>
      ((integrable_cosineNetworkField_four (N := N) ρ K0 (-t p) (t 0) (t 0) T).const_mul
        (c p)).congr (ae_of_all _ fun θ => by ring)
    have hexp_l : ∀ θ : Fin N → ℝ × ℝ,
        (cosineNetworkField N K0 θ (-t 0) ^ 2 * cosineNetworkField N K0 θ (-T)) *
          (∑ p : Fin (r' + 1), c p * cosineNetworkField N K0 θ (t p)) =
        ∑ p : Fin (r' + 1),
          (cosineNetworkField N K0 θ (-t 0) ^ 2 * cosineNetworkField N K0 θ (-T)) *
            (c p * cosineNetworkField N K0 θ (t p)) := fun θ => Finset.mul_sum _ _ _
    have hexp_r : ∀ θ : Fin N → ℝ × ℝ,
        (∑ p : Fin (r' + 1), c p * cosineNetworkField N K0 θ (-t p)) *
          (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T) =
        ∑ p : Fin (r' + 1), (c p * cosineNetworkField N K0 θ (-t p)) *
          (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T) := fun θ =>
      Finset.sum_mul _ _ _
    simp_rw [hexp_l, hexp_r]
    rw [integral_finsetSum Finset.univ fun p _ => hint_lhs p,
      integral_finsetSum Finset.univ fun p _ => hint_rhs p]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hl : (fun θ : Fin N → ℝ × ℝ =>
        (cosineNetworkField N K0 θ (-t 0) ^ 2 * cosineNetworkField N K0 θ (-T)) *
          (c p * cosineNetworkField N K0 θ (t p))) = fun θ => c p *
        (cosineNetworkField N K0 θ (-t 0) * cosineNetworkField N K0 θ (-t 0) *
          cosineNetworkField N K0 θ (-T) * cosineNetworkField N K0 θ (t p)) := by ext θ; ring
    have hr : (fun θ : Fin N → ℝ × ℝ =>
        (c p * cosineNetworkField N K0 θ (-t p)) *
          (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T)) = fun θ => c p *
        (cosineNetworkField N K0 θ (-t p) * cosineNetworkField N K0 θ (t 0) *
          cosineNetworkField N K0 θ (t 0) * cosineNetworkField N K0 θ T) := by ext θ; ring
    rw [hl, hr, integral_const_mul, integral_const_mul,
      cosineNetwork_fourPoint_eq ρ hN hK0_nonneg, cosineNetwork_fourPoint_eq ρ hN hK0_nonneg]
    simp_rw [hK]; congr 1
    change K (-t 0 - -t 0) * K (-T - t p) + K (-t 0 - -T) * K (-t 0 - t p) +
        K (-t 0 - t p) * K (-t 0 - -T) +
      (N : ℝ)⁻¹ * ((K0 / 2) * (K (-t 0 + -t 0 - -T - t p) +
        K (-t 0 - -t 0 + -T - t p) + K (-t 0 - -t 0 - -T + t p)) -
        (K (-t 0 - -t 0) * K (-T - t p) + K (-t 0 - -T) * K (-t 0 - t p) +
          K (-t 0 - t p) * K (-t 0 - -T))) =
      K (-t p - t 0) * K (t 0 - T) + K (-t p - t 0) * K (t 0 - T) +
        K (-t p - T) * K (t 0 - t 0) +
      (N : ℝ)⁻¹ * ((K0 / 2) * (K (-t p + t 0 - t 0 - T) +
        K (-t p - t 0 + t 0 - T) + K (-t p - t 0 - t 0 + T)) -
        (K (-t p - t 0) * K (t 0 - T) + K (-t p - t 0) * K (t 0 - T) +
          K (-t p - T) * K (t 0 - t 0)))
    have e1 : K (-t 0 - -t 0) = K (t 0 - t 0) := by congr 1; ring
    have e2 : K (-T - t p) = K (-t p - T) := by congr 1; ring
    have e3 : K (-t 0 - -T) = K (t 0 - T) := by
      have : -t 0 - -T = -(t 0 - T) := by ring
      rw [this, hK_even]
    have e4 : K (-t 0 - t p) = K (-t p - t 0) := by congr 1; ring
    have e5 : K (-t 0 + -t 0 - -T - t p) = K (-t p - t 0 - t 0 + T) := by congr 1; ring
    have e6 : K (-t 0 - -t 0 + -T - t p) = K (-t p + t 0 - t 0 - T) := by congr 1; ring
    have e7 : K (-t 0 - -t 0 - -T + t p) = K (-t p - t 0 + t 0 - T) := by
      have : -t 0 - -t 0 - -T + t p = -(-t p - t 0 + t 0 - T) := by ring
      rw [this, hK_even]
    rw [e1, e2, e3, e4, e5, e6, e7]; ring
  have h11 : cosineNetworkTwoDimOSMatrix N K0 ρ c t T 1 1 =
      A₃ + (N : ℝ)⁻¹ * (A₂ - 3 * A₃) + ((N : ℝ) ^ 2)⁻¹ * (A₁ - A₂ + 2 * A₃) := by
    rw [cosineNetworkTwoDimOSMatrix_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]
    have hprod : (fun θ : Fin N → ℝ × ℝ =>
        (cosineNetworkField N K0 θ (-t 0) ^ 2 * cosineNetworkField N K0 θ (-T)) *
          (cosineNetworkField N K0 θ (t 0) ^ 2 * cosineNetworkField N K0 θ T)) =
        fun θ => ∏ a : Fin 6, cosineNetworkField N K0 θ
          ((![-t 0, -t 0, -T, t 0, t 0, T] : Fin 6 → ℝ) a) := by
      ext θ; simp [Fin.prod_univ_six]; ring
    rw [hprod]; exact h6pt hN
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_inf, D, E, h00, h01, h10, h11]

end TwoDimOSRestriction

section CouplingAndTheorem41

/-- **Non-vanishing `1/N` off-diagonal coupling (`\label{eq:appcoupling}`):** There exists
`T > t (Fin.last r') + 2 * t 0` for which the `1/N` off-diagonal coupling `D_{01}` is nonzero. -/
theorem cosineNetwork_coupling_ne_zero {r' : ℕ}
    {α' m' : Fin r' → ℝ} {t : Fin (r' + 1) → ℝ} {c : Fin (r' + 1) → ℝ} {K0 : ℝ}
    (hK0 : 0 < K0) (hα' : ∀ q', 0 < α' q') (hm'_mono : StrictMono m')
    (hm'_nonneg : ∀ q', 0 ≤ m' q') (hm'_pos : ∃ q', 0 < m' q')
    (ht_mono : StrictMono t) (hc : c ≠ 0)
    (hker : ∀ q' : Fin r', ∑ p : Fin (r' + 1), c p * Real.exp (-m' q' * t p) = 0) :
    ∃ T : ℝ, t (Fin.last r') + 2 * t 0 < T ∧
      (K0 / 2) * ∑ q' : Fin r',
        α' q' * Real.exp (-m' q' * (T - 2 * t 0)) *
          (∑ p : Fin (r' + 1), c p * Real.exp (m' q' * t p)) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hc
  have hghat_ne : ∀ μ : ℝ, 0 < μ → ∑ p : Fin (r' + 1), c p * Real.exp (μ * t p) ≠ 0 := by
    intro μ hμ hzero
    let z : Fin (r' + 1) → ℝ := Fin.cases (-μ) m'
    have hz : StrictMono z := by
      intro a b hab
      rcases a with ⟨_ | i, hi⟩ <;> rcases b with ⟨_ | j, hj⟩
      · exact (lt_irrefl 0 hab).elim
      · have h0 : (⟨0, hi⟩ : Fin (r' + 1)) = 0 := rfl
        have hs : (⟨j + 1, hj⟩ : Fin (r' + 1)) =
            (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin r').succ := rfl
        rw [h0, hs]; simp only [z, Fin.cases_zero, Fin.cases_succ]
        linarith [hm'_nonneg ⟨j, Nat.lt_of_succ_lt_succ hj⟩]
      · exact (Nat.not_lt_zero _ hab).elim
      · have his : (⟨i + 1, hi⟩ : Fin (r' + 1)) =
            (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin r').succ := rfl
        have hjs : (⟨j + 1, hj⟩ : Fin (r' + 1)) =
            (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin r').succ := rfl
        rw [his, hjs]; simp only [z, Fin.cases_succ]
        exact hm'_mono (Nat.lt_of_succ_lt_succ hab)
    refine expSum_roots_le (r' + 1) ht_mono ⟨p₀, hp₀⟩ hz fun q => ?_
    refine Fin.cases ?_ (fun q' => ?_) q
    · simp only [z, Fin.cases_zero, neg_neg]; exact hzero
    · simp only [z, Fin.cases_succ]; exact hker q'
  let β : Fin r' → ℝ := fun q' => α' q' * (∑ p : Fin (r' + 1), c p * Real.exp (m' q' * t p))
  have hβ_ne : ∃ q' : Fin r', β q' ≠ 0 := by
    obtain ⟨q'₀, hq'₀⟩ := hm'_pos
    exact ⟨q'₀, mul_ne_zero (hα' q'₀).ne' (hghat_ne (m' q'₀) hq'₀)⟩
  let T_cand : Fin r' → ℝ := fun j => t (Fin.last r') + 2 * t 0 + (j.val : ℝ) + 1
  let z_T : Fin r' → ℝ := fun j => T_cand j - 2 * t 0
  have hz_T : StrictMono z_T := fun a b hab => by
    dsimp only [z_T, T_cand]; have hlt : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab; linarith
  have hnot_all := expSum_roots_le r' hm'_mono hβ_ne hz_T
  push Not at hnot_all
  obtain ⟨j₀, hj₀⟩ := hnot_all
  refine ⟨T_cand j₀, ?_, mul_ne_zero (by linarith) ?_⟩
  · dsimp only [T_cand]; linarith [show (0 : ℝ) ≤ (j₀.val : ℝ) from Nat.cast_nonneg _]
  · convert hj₀ using 1
    refine Finset.sum_congr rfl fun q' _ => ?_
    dsimp only [β, z_T, T_cand]; ring_nf

/-- **Negative `2 × 2` determinant:** Any symmetric `2 × 2` matrix with `A 0 0 = 0` and
`A 0 1 = A 1 0 = d / N` has strictly negative determinant `-(d / N)² < 0` for `d ≠ 0`, `N ≥ 1`. -/
theorem cosineNetworkTwoDimOSMatrix_det {A : Matrix (Fin 2) (Fin 2) ℝ}
    {d : ℝ} {N : ℕ} (hN : 1 ≤ N) (hd : d ≠ 0)
    (h00 : A 0 0 = 0) (h01 : A 0 1 = d / (N : ℝ)) (h10 : A 1 0 = d / (N : ℝ)) :
    A.det = -((d / (N : ℝ)) ^ 2) ∧ A.det < 0 := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hdet : A.det = -((d / (N : ℝ)) ^ 2) := by rw [Matrix.det_fin_two, h00, h01, h10]; ring
  exact ⟨hdet, by rw [hdet]; linarith [sq_pos_of_ne_zero (div_ne_zero hd hNne)]⟩

/-- **Explicit negative direction:** On `w = ![-(A 1 1 + 1), 2 * (d / N)]`, the `2 × 2`
quadratic form evaluates to `wᵀ A w = -(2 * d / N)² < 0`. -/
theorem cosineNetworkTwoDimOSMatrix_indefinite {A : Matrix (Fin 2) (Fin 2) ℝ}
    {d : ℝ} {N : ℕ} (hN : 1 ≤ N) (hd : d ≠ 0)
    (h00 : A 0 0 = 0) (h01 : A 0 1 = d / (N : ℝ)) (h10 : A 1 0 = d / (N : ℝ)) :
    let w : Fin 2 → ℝ := ![-(A 1 1 + 1), 2 * (d / (N : ℝ))]
    w ≠ 0 ∧ ∑ i : Fin 2, ∑ j : Fin 2, w i * A i j * w j = -((2 * d / (N : ℝ)) ^ 2) ∧
      ∑ i : Fin 2, ∑ j : Fin 2, w i * A i j * w j < 0 := by
  dsimp only
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hw_ne : (![-(A 1 1 + 1), 2 * (d / (N : ℝ))] : Fin 2 → ℝ) ≠ 0 := fun h => by
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_one, Pi.zero_apply] at h1
    exact mul_ne_zero two_ne_zero (div_ne_zero hd hNne) h1
  have hquad : ∑ i : Fin 2, ∑ j : Fin 2,
      (![-(A 1 1 + 1), 2 * (d / (N : ℝ))] : Fin 2 → ℝ) i * A i j *
        (![-(A 1 1 + 1), 2 * (d / (N : ℝ))] : Fin 2 → ℝ) j = -((2 * d / (N : ℝ)) ^ 2) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10]; ring
  exact ⟨hw_ne, hquad, by
    rw [hquad]; linarith [sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hd) hNne)]⟩

/-- For any bounded completely monotone finite-mass kernel `K(t) = ∑_q α_q exp(-m_q |t|)`
realized by a width-`N` cosine network, Osterwalder–Schrader reflection positivity fails at
every finite width `N ≥ 1`, with defect bounded below by `c₀ / N²` for an `N`-independent
constant `c₀ > 0`. -/
theorem cosineNetwork_reflectionPositivity_fails_every_width
    {r : ℕ} {α m : Fin r → ℝ}
    (hα : ∀ q, 0 < α q) (hm_pos : ∃ q, 0 < m q)
    (hbdd : BddAbove (Set.range (completelyMonotoneFiniteMassKernel α m)))
    (K0 : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hK : ∀ u : ℝ, K0 * ∫ w, Real.cos (w * u) ∂ρ = completelyMonotoneFiniteMassKernel α m u) :
    ∃ (m_dim : ℕ) (c t : Fin (m_dim + 1) → ℝ) (T c₀ : ℝ),
      0 < t 0 ∧ StrictMono t ∧ t (Fin.last m_dim) + 2 * t 0 < T ∧ 0 < c₀ ∧
      ∀ N : ℕ, 1 ≤ N →
        c₀ / (N : ℝ) ^ 2 ≤ reflectionPositivityDefect (cosineNetworkTwoDimOSMatrix N K0 ρ c t T) ∧
        0 < reflectionPositivityDefect (cosineNetworkTwoDimOSMatrix N K0 ρ c t T) := by
  have hm_nonneg := nonneg_of_bddAbove_completelyMonotoneFiniteMassKernel hα hbdd
  obtain ⟨r', α', m', _, _, hα', hm'_mono, hm'_nonneg, hm'_pos, hKeq⟩ :=
    deduplicateMasses hα hm_pos hm_nonneg
  have hK0_pos : 0 < K0 := by
    have h0 := hK 0
    simp only [mul_zero, Real.cos_zero, integral_const, probReal_univ, one_smul, mul_one] at h0
    rw [h0, ← hKeq, cmKernel_eq]
    obtain ⟨q'₀, _⟩ := hm'_pos
    exact Finset.sum_pos (fun q' _ => mul_pos (hα' q') (Real.exp_pos _)) ⟨q'₀, Finset.mem_univ _⟩
  let t : Fin (r' + 1) → ℝ := fun p => (p.val : ℝ) + 1
  have ht0 : 0 < t 0 := by simp [t]
  have ht_mono : StrictMono t := fun a b hab => by
    dsimp only [t]; have hlt : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab; linarith
  obtain ⟨c, hc_ne, hker⟩ := exists_kernel_condition_vec m' t
  obtain ⟨T, hT, hd_ne⟩ :=
    cosineNetwork_coupling_ne_zero hK0_pos hα' hm'_mono hm'_nonneg hm'_pos ht_mono hc_ne hker
  obtain ⟨A_inf, D, E, hdecomp, hA00, hA01, hA10, hD00, hE00, hE01, hE10, hD01, hD10⟩ :=
    cosineNetworkTwoDimOSMatrix_decomposition hK0_pos.le ρ hK hKeq hker ht0 ht_mono hT
  let d : ℝ := D 0 1
  have hd : d ≠ 0 := by dsimp only [d]; rw [hD01]; exact hd_ne
  let M1 : ℝ := |A_inf 1 1| + |D 1 1| + |E 1 1|
  let M_norm : ℝ := (M1 + 1) ^ 2 + (2 * |d|) ^ 2
  have hM_norm_pos : 0 < M_norm := by
    have h1 : 0 ≤ M1 := by positivity
    have h2 : 0 < (M1 + 1) ^ 2 := by positivity
    linarith [sq_nonneg (2 * |d|)]
  let c₀ : ℝ := (4 * d ^ 2) / M_norm
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hd)) hM_norm_pos
  refine ⟨r', c, t, T, c₀, ht0, ht_mono, hT, hc₀_pos, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hinv_le1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNge1
  have hinv2_le1 : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hNge1)
  let A := cosineNetworkTwoDimOSMatrix N K0 ρ c t T
  have hA_eq := hdecomp N hN
  have h00 : A 0 0 = 0 := by dsimp only [A]; rw [hA_eq]; simp [hA00, hD00, hE00]
  have h01 : A 0 1 = d / (N : ℝ) := by
    dsimp only [A]; rw [hA_eq]; simp [hA01, hE01, div_eq_inv_mul, d]
  have h10 : A 1 0 = d / (N : ℝ) := by
    dsimp only [A]; rw [hA_eq]; simp [hA10, hE10, hD10, div_eq_inv_mul, d]
  have hA11_abs : |A 1 1| ≤ M1 := by
    have h11 : A 1 1 = A_inf 1 1 + (N : ℝ)⁻¹ * D 1 1 + ((N : ℝ) ^ 2)⁻¹ * E 1 1 := by
      dsimp only [A]; rw [hA_eq]; simp
    rw [h11]
    calc |A_inf 1 1 + (N : ℝ)⁻¹ * D 1 1 + ((N : ℝ) ^ 2)⁻¹ * E 1 1|
        ≤ |A_inf 1 1 + (N : ℝ)⁻¹ * D 1 1| + |((N : ℝ) ^ 2)⁻¹ * E 1 1| := abs_add_le _ _
      _ ≤ |A_inf 1 1| + |(N : ℝ)⁻¹ * D 1 1| + |((N : ℝ) ^ 2)⁻¹ * E 1 1| := by
          linarith [abs_add_le (A_inf 1 1) ((N : ℝ)⁻¹ * D 1 1)]
      _ = |A_inf 1 1| + (N : ℝ)⁻¹ * |D 1 1| + ((N : ℝ) ^ 2)⁻¹ * |E 1 1| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hNpos),
            abs_of_pos (inv_pos.mpr (sq_pos_of_pos hNpos))]
      _ ≤ |A_inf 1 1| + 1 * |D 1 1| + 1 * |E 1 1| := by gcongr
      _ = M1 := by dsimp only [M1]; ring
  let w : Fin 2 → ℝ := ![-(A 1 1 + 1), 2 * (d / (N : ℝ))]
  obtain ⟨hw_ne, hquad, hquad_neg⟩ := cosineNetworkTwoDimOSMatrix_indefinite hN hd h00 h01 h10
  have hnorm_pos : 0 < ∑ i : Fin 2, w i ^ 2 := by
    rw [Fin.sum_univ_two]
    have hw1_ne : w 1 ≠ 0 := by
      simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact mul_ne_zero two_ne_zero (div_ne_zero hd hNpos.ne')
    linarith [sq_nonneg (w 0), sq_pos_of_ne_zero hw1_ne]
  have hnorm_le : ∑ i : Fin 2, w i ^ 2 ≤ M_norm := by
    rw [Fin.sum_univ_two]
    have hw0_sq : w 0 ^ 2 ≤ (M1 + 1) ^ 2 := by
      simp only [w, Matrix.cons_val_zero, neg_sq]
      have habs0 : |A 1 1 + 1| ≤ M1 + 1 := by
        linarith [abs_add_le (A 1 1) 1, show |(1 : ℝ)| = 1 by norm_num]
      nlinarith [sq_abs (A 1 1 + 1), abs_nonneg (A 1 1 + 1)]
    have hw1_sq : w 1 ^ 2 ≤ (2 * |d|) ^ 2 := by
      simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero]
      have habs1 : |2 * (d / (N : ℝ))| ≤ 2 * |d| := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNpos]
        exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg d) hNge1) (by norm_num)
      nlinarith [sq_abs (2 * (d / (N : ℝ))), abs_nonneg (2 * (d / (N : ℝ)))]
    exact add_le_add hw0_sq hw1_sq
  have hray : c₀ / (N : ℝ) ^ 2 ≤ -rayleighQuotient A w := by
    rw [rayleighQuotient_eq, hquad, neg_div, neg_neg,
      show (2 * d / (N : ℝ)) ^ 2 = (4 * d ^ 2) / (N : ℝ) ^ 2 by ring]
    dsimp only [c₀]
    rw [div_div, div_div, mul_comm M_norm ((N : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (sq_pos_of_pos hNpos) hnorm_pos)
      (mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg _))
  have hle_def : c₀ / (N : ℝ) ^ 2 ≤ reflectionPositivityDefect A :=
    le_trans hray (neg_rayleighQuotient_le_reflectionPositivityDefect A hw_ne hquad_neg)
  exact ⟨hle_def, lt_of_lt_of_le (div_pos hc₀_pos (sq_pos_of_pos hNpos)) hle_def⟩

/-- If `A(N) = A_∞ + N⁻¹ D + N⁻² E` and `ker A_∞` contains a nonzero vector `v` with
`vᵀ D v < 0`, then `vᵀ A(N) v < 0` for every `N > max(0, vᵀ E v / |vᵀ D v|)` with an `O(1/N)`
lower bound on the reflection-positivity defect. -/
theorem defect_order_one_div_N_of_neg_kernel {n : ℕ}
    (A_inf D E : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ} (hv : v ≠ 0)
    (hker : A_inf *ᵥ v = 0)
    (hqD : ∑ i : Fin n, ∑ j : Fin n, v i * D i j * v j < 0) :
    let qD : ℝ := ∑ i : Fin n, ∑ j : Fin n, v i * D i j * v j
    let qE : ℝ := ∑ i : Fin n, ∑ j : Fin n, v i * E i j * v j
    (∀ N : ℕ, max 0 (qE / |qD|) < (N : ℝ) →
      ∑ i : Fin n, ∑ j : Fin n,
        v i * (A_inf + (N : ℝ)⁻¹ • D + ((N : ℝ) ^ 2)⁻¹ • E) i j * v j < 0) ∧
    (∀ N₀ : ℕ, max 0 (qE / |qD|) < (N₀ : ℝ) →
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, N₀ ≤ N →
        c₁ / (N : ℝ) ≤ reflectionPositivityDefect
          (A_inf + (N : ℝ)⁻¹ • D + ((N : ℝ) ^ 2)⁻¹ • E)) := by
  dsimp only
  set qD : ℝ := ∑ i : Fin n, ∑ j : Fin n, v i * D i j * v j
  set qE : ℝ := ∑ i : Fin n, ∑ j : Fin n, v i * E i j * v j
  have habs_qD : |qD| = -qD := abs_of_neg hqD
  have habs_pos : 0 < |qD| := abs_pos.mpr hqD.ne
  have hker_quad : ∑ i : Fin n, ∑ j : Fin n, v i * A_inf i j * v j = 0 := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, v i * A_inf i j * v j = v i * (A_inf *ᵥ v) i := fun i => by
      rw [mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1, hker, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hexp_quad : ∀ N : ℕ,
      ∑ i : Fin n, ∑ j : Fin n,
        v i * (A_inf + (N : ℝ)⁻¹ • D + ((N : ℝ) ^ 2)⁻¹ • E) i j * v j =
      (N : ℝ)⁻¹ * qD + ((N : ℝ) ^ 2)⁻¹ * qE := fun N => by
    have hterm : ∀ i j : Fin n,
        v i * (A_inf + (N : ℝ)⁻¹ • D + ((N : ℝ) ^ 2)⁻¹ • E) i j * v j =
        v i * A_inf i j * v j + (N : ℝ)⁻¹ * (v i * D i j * v j) +
          ((N : ℝ) ^ 2)⁻¹ * (v i * E i j * v j) := fun i j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hker_quad, zero_add]
  have hneg_all : ∀ N : ℕ, max 0 (qE / |qD|) < (N : ℝ) →
      ∑ i : Fin n, ∑ j : Fin n,
        v i * (A_inf + (N : ℝ)⁻¹ • D + ((N : ℝ) ^ 2)⁻¹ • E) i j * v j < 0 := fun N hN => by
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hlt' : qE < (N : ℝ) * |qD| :=
      (div_lt_iff₀ habs_pos).mp (lt_of_le_of_lt (le_max_right _ _) hN)
    rw [hexp_quad N, show (N : ℝ)⁻¹ * qD + ((N : ℝ) ^ 2)⁻¹ * qE =
      (qE - (N : ℝ) * |qD|) / (N : ℝ) ^ 2 by rw [habs_qD]; field_simp [hNpos.ne']; ring]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt') (sq_pos_of_pos hNpos)
  refine ⟨hneg_all, fun N₀ hN₀ => ?_⟩
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀
  have hlt₀' : qE < (N₀ : ℝ) * |qD| :=
    (div_lt_iff₀ habs_pos).mp (lt_of_le_of_lt (le_max_right _ _) hN₀)
  have hnorm_pos : 0 < ∑ i : Fin n, v i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let c_num : ℝ := min |qD| (|qD| - qE / (N₀ : ℝ))
  have hc_num_pos : 0 < c_num :=
    lt_min habs_pos (by rw [sub_pos, div_lt_iff₀ hN₀_pos]; linarith)
  let c₁ : ℝ := c_num / (∑ i : Fin n, v i ^ 2)
  refine ⟨c₁, div_pos hc_num_pos hnorm_pos, fun N hN => ?_⟩
  have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hN₀_pos hN_ge
  let A_N := A_inf + (N : ℝ)⁻¹ • D + ((N : ℝ) ^ 2)⁻¹ • E
  have hcoef_ge : c_num ≤ |qD| - qE / (N : ℝ) := by
    by_cases hqE_sign : 0 ≤ qE
    · exact le_trans (min_le_right _ _)
        (by linarith [div_le_div_of_nonneg_left hqE_sign hN₀_pos hN_ge])
    · exact le_trans (min_le_left _ _)
        (by linarith [div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hqE_sign) hNpos.le])
  have hray : c₁ / (N : ℝ) ≤ -rayleighQuotient A_N v := by
    rw [rayleighQuotient_eq, hexp_quad N, (neg_div _ _).symm,
      show -((N : ℝ)⁻¹ * qD + ((N : ℝ) ^ 2)⁻¹ * qE) = (|qD| - qE / (N : ℝ)) * (N : ℝ)⁻¹ by
        rw [habs_qD]; field_simp [hNpos.ne']; ring]
    dsimp only [c₁]
    have hrhs : ((|qD| - qE / (N : ℝ)) * (N : ℝ)⁻¹) / ∑ i, v i ^ 2 =
        (|qD| - qE / (N : ℝ)) / ((∑ i, v i ^ 2) * (N : ℝ)) := by
      field_simp [hNpos.ne', hnorm_pos.ne']
    rw [div_div, hrhs]
    exact div_le_div_of_nonneg_right hcoef_ge (by positivity)
  exact le_trans hray (neg_rayleighQuotient_le_reflectionPositivityDefect A_N hv
    (hneg_all N (lt_of_lt_of_le hN₀ hN_ge)))

end CouplingAndTheorem41

section CauchyFreeFieldRealization

/-- The Cauchy weight distribution `ρ(w) = m / (π (w² + m²))` on `ℝ` for mass `m > 0`. -/
def cauchyMeasure (m : ℝ) : Measure ℝ :=
  volume.withDensity (fun w : ℝ => ((m / (Real.pi * (w ^ 2 + m ^ 2))).toNNReal : ℝ≥0∞))

/-- For `m > 0`, `cauchyMeasure m` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_cauchyMeasure {m : ℝ} (hm : 0 < m) :
    IsProbabilityMeasure (cauchyMeasure m) where
  measure_univ := by
    rw [cauchyMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun w : ℝ => m / (Real.pi * (w ^ 2 + m ^ 2))) volume := by
      refine ((integrable_inv_one_add_sq.comp_mul_left' (show m⁻¹ ≠ 0 by positivity)).const_mul
        (1 / (Real.pi * m))).congr (ae_of_all _ fun w => ?_)
      dsimp only; have hmne : m ≠ 0 := hm.ne'; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hmne, hpi]; ring
    change ∫⁻ (a : ℝ), ENNReal.ofReal (m / (Real.pi * (a ^ 2 + m ^ 2))) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
    have hval := cauchyWeight_integral_cos hm 0
    simp only [mul_zero, Real.cos_zero, mul_one, abs_zero, Real.exp_zero] at hval
    rw [hval, ENNReal.ofReal_one]

/-- The Cauchy-weighted cosine network reproduces `K(t) = exp(-m |t|)` at every width `N ≥ 1`. -/
theorem cauchyCosineNetwork_twoPointFn_eq {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    ∫ θ, cosineNetworkField N 1 θ x * cosineNetworkField N 1 θ y
        ∂(cosineNetworkMeasure N (cauchyMeasure m)) =
      Real.exp (-m * |x - y|) := by
  have hprob : IsProbabilityMeasure (cauchyMeasure m) := isProbabilityMeasure_cauchyMeasure hm
  rw [@cosineNetwork_twoPointFn_eq (cauchyMeasure m) hprob N hN 1 zero_le_one x y,
    one_mul, cauchyMeasure, integral_withDensity_eq_integral_smul
      (Measurable.real_toNNReal (by fun_prop))]
  simp_rw [NNReal.smul_def, smul_eq_mul]
  have hfun : (fun w : ℝ => (m / (Real.pi * (w ^ 2 + m ^ 2))).toNNReal.toReal *
      Real.cos (w * (x - y))) =
      fun w : ℝ => (m / (Real.pi * (w ^ 2 + m ^ 2))) * Real.cos (w * (x - y)) :=
    funext fun _ => by rw [Real.coe_toNNReal _ (by positivity)]
  rw [hfun]; exact cauchyWeight_integral_cos hm (x - y)

/-- **Cauchy free-field instantiation:** The width-`N` cosine network with Cauchy weight
distribution `ρ(w) = m / (π (w² + m²))` (`m > 0`) reproduces the free scalar two-point function
`K(t) = exp(-m |t|)` identically at every width `N ≥ 1`, yet fails reflection positivity at
every finite width `N ≥ 1` with defect `≥ c₀ / N²`. -/
theorem cauchyCosineNetwork_reflectionPositivity_fails {m : ℝ} (hm : 0 < m) :
    ∃ (m_dim : ℕ) (c t : Fin (m_dim + 1) → ℝ) (T c₀ : ℝ),
      0 < t 0 ∧ StrictMono t ∧ t (Fin.last m_dim) + 2 * t 0 < T ∧ 0 < c₀ ∧
      ∀ N : ℕ, 1 ≤ N →
        (∀ x y : ℝ,
          ∫ θ, cosineNetworkField N 1 θ x * cosineNetworkField N 1 θ y
              ∂(cosineNetworkMeasure N (cauchyMeasure m)) = Real.exp (-m * |x - y|)) ∧
        c₀ / (N : ℝ) ^ 2 ≤
          reflectionPositivityDefect (cosineNetworkTwoDimOSMatrix N 1 (cauchyMeasure m) c t T) ∧
        0 < reflectionPositivityDefect
          (cosineNetworkTwoDimOSMatrix N 1 (cauchyMeasure m) c t T) := by
  have hprob : IsProbabilityMeasure (cauchyMeasure m) := isProbabilityMeasure_cauchyMeasure hm
  have hK : ∀ u : ℝ, 1 * ∫ w, Real.cos (w * u) ∂(cauchyMeasure m) =
      completelyMonotoneFiniteMassKernel (![1] : Fin 1 → ℝ) (![m] : Fin 1 → ℝ) u := fun u => by
    rw [one_mul]
    have h2pt := cauchyCosineNetwork_twoPointFn_eq hm le_rfl u 0
    rw [@cosineNetwork_twoPointFn_eq (cauchyMeasure m) hprob 1 le_rfl 1 zero_le_one u 0,
      one_mul] at h2pt
    simpa [cmKernel_eq] using h2pt
  have hbdd : BddAbove (Set.range
      (completelyMonotoneFiniteMassKernel (![1] : Fin 1 → ℝ) (![m] : Fin 1 → ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, rfl⟩
    simp only [cmKernel_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, one_mul]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (abs_nonneg u))
  obtain ⟨m_dim, c, t, T, c₀, ht0, ht_mono, hT, hc₀_pos, hfail⟩ :=
    @cosineNetwork_reflectionPositivity_fails_every_width 1 (![1] : Fin 1 → ℝ) (![m] : Fin 1 → ℝ)
      (fun q => by fin_cases q; exact zero_lt_one) ⟨0, hm⟩ hbdd 1 (cauchyMeasure m) hprob hK
  exact ⟨m_dim, c, t, T, c₀, ht0, ht_mono, hT, hc₀_pos, fun N hN =>
    ⟨fun x y => cauchyCosineNetwork_twoPointFn_eq hm hN x y, hfail N hN⟩⟩

end CauchyFreeFieldRealization

end Papers.arxiv_2608_21523
